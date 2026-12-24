import Seed.Proof.Dealing.Basic
import Seed.Proof.Hankel
/-! # Binding: a dealer whose points lie off every polynomial of degree d passes the Hankel check for a share of
1/|F|^k of the weights at most

A linear functional φ that vanishes on the evaluations of polynomials of degree at most d, and not on the bad value's
points, turns a passing response into one Hankel equation in g with a nonzero vector, which Hankel matrices meet for a
share 1/|F|^k of the weights. -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

/-- The evaluations on H of the polynomials of degree at most d. -/
def evals (d : ℕ) (H : Finset F) : Submodule F (H → F) where
  carrier := {v | ∃ Q : F[X], Q.natDegree ≤ d ∧ ∀ j : H, Q.eval (j : F) = v j}
  add_mem' := by
    rintro v w ⟨Q, hQ, hv⟩ ⟨Q', hQ', hw⟩
    exact ⟨Q + Q', (natDegree_add_le _ _).trans (max_le hQ hQ'), fun j => by simp [hv, hw]⟩
  zero_mem' := ⟨0, by simp, fun j => by simp⟩
  smul_mem' := by
    rintro a v ⟨Q, hQ, hv⟩
    exact ⟨C a * Q, (natDegree_C_mul_le _ _).trans hQ, fun j => by simp [hv]⟩

theorem share_mono {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ z, E z → E' z) : share E ≤ share E' := by
  unfold share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, h z (mem_filter.1 hz).2⟩

theorem binding : Binding (F := F) := by
  intro d k U H P B hU ⟨i0, hi0⟩
  let v0 : H → F := fun j => P j i0
  have hv0 : v0 ∉ evals d H := by
    rintro ⟨Q, hQ, hv⟩
    exact hi0 ⟨Q, hQ, fun j hj => hv ⟨j, hj⟩⟩
  obtain ⟨φ, hφ0, hφR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv0 inferInstance
  have hφ : ∀ v ∈ evals d H, φ v = 0 := fun v hv => by
    have : φ v ∈ (evals d H).map φ := Submodule.mem_map_of_mem hv
    rw [hφR] at this
    exact (Submodule.mem_bot F).1 this
  let D : Fin U → F := fun i => φ fun j : H => P j i
  let y : Fin k → F := fun c => -φ fun j : H => B j c
  have hD : D ≠ 0 := fun h => hφ0 (congrFun h i0)
  have hsub : ∀ g : Fin (k + U - 1) → F, (∃ Z : Fin k → F[X], (∀ c, (Z c).natDegree ≤ d) ∧
      ∀ j ∈ H, ∀ c, (Z c).eval j = B j c + hankel k g (P j) c) → hankel k g D = y := by
    rintro g ⟨Z, hZ, hP⟩
    funext c
    have hmem : (fun j : H => B j c + hankel k g (P j) c) ∈ evals d H :=
      ⟨Z c, hZ c, fun j => hP j j.2 c⟩
    have h0 := hφ _ hmem
    have split : (fun j : H => B j c + hankel k g (P j) c) =
        (fun j : H => B j c) + ∑ i : Fin U, (if h : c.val + i.val < k + U - 1 then g ⟨_, h⟩ else 0) •
          fun j : H => P j i := by
      funext j
      simp only [hankel, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [split, map_add, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simp only [hankel, LinearMap.coe_mk, AddHom.coe_mk, y, D]
    linear_combination h0
  calc share (fun g : Fin (k + U - 1) → F => ∃ Z : Fin k → F[X], (∀ c, (Z c).natDegree ≤ d) ∧
        ∀ j ∈ H, ∀ c, (Z c).eval j = B j c + hankel k g (P j) c)
      ≤ share (fun g : Fin (k + U - 1) → F => hankel k g D = y) := share_mono hsub
    _ = 1 / Fintype.card F ^ k := hankelUniversal F k (k + U - 1) U (by omega) D y hD
end Seed.Dealing
