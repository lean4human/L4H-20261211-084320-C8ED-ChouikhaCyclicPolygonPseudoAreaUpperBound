import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (v : Fin n → ℝ × ℝ),
    let next (i : Fin n) : Fin n :=
      ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let euclideanDistance (p q : ℝ × ℝ) : ℝ :=
      Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)
    let det (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1
    let edgeDet (i j : Fin n) : ℝ :=
      det ((v (next i)).1 - (v i).1, (v (next i)).2 - (v i).2)
          ((v j).1 - (v i).1, (v j).2 - (v i).2)
    let convexBoundary : Prop :=
      Function.Injective v ∧
        ((∀ i j : Fin n, j ≠ i → j ≠ next i → 0 < edgeDet i j) ∨
         (∀ i j : Fin n, j ≠ i → j ≠ next i → edgeDet i j < 0))
    let cyclic : Prop :=
      ∃ (center : ℝ × ℝ) (radius : ℝ),
        0 < radius ∧ ∀ i : Fin n, euclideanDistance (v i) center = radius
    let side (i : Fin n) : ℝ := euclideanDistance (v i) (v (next i))
    let perimeter : ℝ := Finset.univ.sum (fun i : Fin n => side i)
    let area : ℝ := |Finset.univ.sum (fun i : Fin n => det (v i) (v (next i)))| / 2
    let pseudoArea : ℝ :=
      (perimeter^2 / 4) * Real.sqrt
        (Finset.univ.prod (fun i : Fin n => 1 - 2 * side i / perimeter))
    let ratio : ℝ := area / pseudoArea
    convexBoundary → cyclic → (ratio ≤ 1 ∧ (ratio = 1 ↔ (n = 3 ∨ n = 4)))
