import GyreHelped.Engine.Statement.Hides
/-! # One-to-one maps of tapes and covers built in a triangle

The map of Hides moves the program's tape by a fixed amount, and then, reading the program's tape, the covers of the first take
by an amount and the check's tape and covers by a one-to-one map. Such a map is one-to-one: the program's tape before is the
program's tape after less the fixed amount, and the rest follows. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial

variable {M : ℕ}

/-- The check's tape and covers of a state. -/
def checkPart (x : Tapes M) : (Fin M → ℕ → Fq) × (Fin M → ℕ → Fq) := (x.2.1, fun j p => x.2.2 j 1 p)

/-- The state with the program's tape `τ`, the check's tape and covers `y`, and the covers `cv` of the other takes. -/
def assemble (τ : Fin M → ℕ → Fq) (y : (Fin M → ℕ → Fq) × (Fin M → ℕ → Fq)) (cv : Fin M → ℕ → ℕ → Fq) : Tapes M :=
  (τ, y.1, fun j k p => if k = 1 then y.2 j p else cv j k p)

/-- The map in a triangle: the program's tape moves by `L`; the covers of the first take by `G τ` and the check's tape and covers
by `A τ`, both reading the program's tape `τ` before the move. -/
def tri (L : Fin M → ℕ → Fq) (G : (Fin M → ℕ → Fq) → Fin M → ℕ → Fq)
    (A : (Fin M → ℕ → Fq) → ((Fin M → ℕ → Fq) × (Fin M → ℕ → Fq)) ≃ ((Fin M → ℕ → Fq) × (Fin M → ℕ → Fq))) :
    Tapes M ≃ Tapes M where
  toFun x := assemble (x.1 + L) (A x.1 (checkPart x)) fun j k p => if k = 0 then x.2.2 j 0 p + G x.1 j p else x.2.2 j k p
  invFun x := assemble (x.1 - L) ((A (x.1 - L)).symm (checkPart x))
    fun j k p => if k = 0 then x.2.2 j 0 p - G (x.1 - L) j p else x.2.2 j k p
  left_inv x := by
    obtain ⟨τ, τ', cv⟩ := x
    simp only [assemble, checkPart, add_sub_cancel_right, Prod.mk.injEq, true_and]
    have e : (fun j p => (if (1 : ℕ) = 1 then (A τ (τ', fun j p => cv j 1 p)).2 j p else 0)) =
        (A τ (τ', fun j p => cv j 1 p)).2 := by funext j p; simp
    refine ⟨?_, ?_⟩
    · show ((A τ).symm ((A τ) (τ', fun j p => cv j 1 p))).1 = τ'
      rw [Equiv.symm_apply_apply]
    · funext j k p
      by_cases hk : k = 1
      · subst hk; simp
      · by_cases h0 : k = 0
        · subst h0; simp
        · simp [hk, h0]
  right_inv x := by
    obtain ⟨τ, τ', cv⟩ := x
    simp only [assemble, checkPart, sub_add_cancel, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · show ((A (τ - L)) ((A (τ - L)).symm (τ', fun j p => cv j 1 p))).1 = τ'
      rw [Equiv.apply_symm_apply]
    · funext j k p
      by_cases hk : k = 1
      · subst hk; simp
      · by_cases h0 : k = 0
        · subst h0; simp
        · simp [hk, h0]

variable (L : Fin M → ℕ → Fq) (G : (Fin M → ℕ → Fq) → Fin M → ℕ → Fq)
    (A : (Fin M → ℕ → Fq) → ((Fin M → ℕ → Fq) × (Fin M → ℕ → Fq)) ≃ ((Fin M → ℕ → Fq) × (Fin M → ℕ → Fq))) (x : Tapes M)

theorem tri_fst : (tri L G A x).1 = x.1 + L := rfl
theorem tri_tape : (tri L G A x).2.1 = (A x.1 (checkPart x)).1 := rfl
theorem tri_cover0 (j : Fin M) (p : ℕ) : (tri L G A x).2.2 j 0 p = x.2.2 j 0 p + G x.1 j p := rfl
theorem tri_cover1 (j : Fin M) (p : ℕ) : (tri L G A x).2.2 j 1 p = (A x.1 (checkPart x)).2 j p := rfl
theorem tri_cover (j : Fin M) {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) (p : ℕ) : (tri L G A x).2.2 j k p = x.2.2 j k p := by
  show (if k = 1 then _ else if k = 0 then _ else _) = _
  rw [if_neg h1, if_neg h0]

end GyreHelped.Engine.Hide
