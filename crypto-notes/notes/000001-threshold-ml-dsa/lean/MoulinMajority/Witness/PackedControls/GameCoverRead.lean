import MoulinMajority.Proof.Programs.BatchDefs
import MoulinMajority.Witness.PackedControls.GameCoverBase
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Moulin.Proof

def bad : Party Gc := ⟨4, by decide⟩
def xs (j : Party Gc) : Fp := (Gc.point j : Fp)
def poly2 (c : ℕ → Fp) : Fp[X] := ∑ m ∈ range 3, C (c m) * X ^ m

theorem poly2_natDegree (c : ℕ → Fp) : (poly2 c).natDegree ≤ 2 := by
  unfold poly2
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := mem_range.1 hm
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
theorem poly2_eval (c : ℕ → Fp) (x : Fp) : (poly2 c).eval x = ∑ m ∈ range 3, x ^ m * c m := by
  simp only [poly2, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_congr rfl fun m _ => mul_comm _ _

theorem xs_inj : Injective xs := by
  intro a b h
  simp only [xs, Gc] at h
  have ha := a.isLt; have hb := b.isLt
  simp only [Gc] at ha hb
  ext
  have : ((a.val + 1 : ℕ) : Fp) = ((b.val + 1 : ℕ) : Fp) := by exact_mod_cast h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt (by norm_num [P]; omega), Nat.mod_eq_of_lt (by norm_num [P]; omega), Nat.add_right_cancel_iff] at this

def rootOf (sq : Party Gc → Fp) (c : Fp) : Fp[X] :=
  if h : ∃ p : Fp[X], p.natDegree ≤ 2 ∧ (∀ j, j ≠ bad → p.eval (xs j) ^ 2 = sq j) ∧ p.eval (xs bad) = c then Classical.choose h
  else 0

theorem rootOf_eq (a : Fp[X]) (ha : a.natDegree ≤ 2) (hc : a.eval (xs bad) ≠ 0) :
    rootOf (fun j => a.eval (xs j) ^ 2) (a.eval (xs bad)) = a := by
  have h : ∃ p : Fp[X], p.natDegree ≤ 2 ∧ (∀ j, j ≠ bad → p.eval (xs j) ^ 2 = a.eval (xs j) ^ 2) ∧
      p.eval (xs bad) = a.eval (xs bad) := ⟨a, ha, fun _ _ => rfl, rfl⟩
  rw [rootOf, dif_pos h]
  obtain ⟨hd, hsq, hb⟩ := Classical.choose_spec h
  refine roots 2 _ _ (univ.image xs) (xs bad) hd ha ?_ (fun x hx => ?_) hb (by rw [hb]; exact hc)
  · rw [card_image_of_injective _ xs_inj, card_univ, Fintype.card_fin]; simp [Gc]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    rw [eval_pow, eval_pow]
    by_cases hj : j = bad
    · subst hj; rw [hb]
    · exact hsq j hj

def guessOf (r : Row) (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) (τ : ℕ) : Fp :=
  batchFirst r (toldOf K ys) 0 (zOf K ys E) (.noise τ) 0
end MoulinMajority.Packed.Ablation.Game.Cover
