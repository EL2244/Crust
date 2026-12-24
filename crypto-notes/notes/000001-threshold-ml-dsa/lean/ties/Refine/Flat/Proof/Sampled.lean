import Refine.Flat.Statement.Object
import Refine.Mldsa.Proof.Sample
import Fips204.Proof.Transform
/-! # ExpandA, one candidate at a time, and the transform as a sum -/
namespace Refine.Flat
open Aeneas Aeneas.Std Fips204 Refine.Mldsa Refine.Mldsa.Sample Finset

variable {x : ℕ → Fin 256} {t : ℕ} {a : Poly}
theorem holds_start : Sample.Holds x 0 (Array.repeat 256#usize 0#u32) 0 :=
  ⟨rfl, fun k hk => by rw [Sample.repeat_get (n := 256#usize) _ hk]; decide,
    fun k hk => by rw [Sample.repeat_get (n := 256#usize) _ hk]; simp [kept]⟩
theorem holds_keep {j : Usize} {z : U32} (h : Sample.Holds x t a j.val) (hj : j.val < 256) (ez : z.val = candidate x t)
    (hz : z.val < q) : Sample.Holds x (t + 1) (a.set j z) (j.val + 1) := by
  obtain ⟨e, hr, hv⟩ := h
  have ks := kept_succ x t
  rw [← ez, if_pos hz] at ks
  refine ⟨by rw [ks, List.length_append, List.length_singleton]; omega, hr.set j z hj hz, fun k hk => ?_⟩
  rw [set_get _ _ _ _ hj, ks]
  split_ifs with g
  · rw [List.getD_append_right _ _ _ _ (by omega), show k - (kept x t).length = 0 by omega]; rfl
  · rcases Nat.lt_or_gt_of_ne g with g | g
    · rw [List.getD_append _ _ _ _ (by omega)]; exact hv k hk
    · rw [hv k hk, List.getD_eq_default (kept x t) 0 (by omega), List.getD_eq_default (kept x t ++ [z.val]) 0 (by simp; omega)]
theorem holds_skip {j : ℕ} (h : Sample.Holds x t a j) (hz : ¬ candidate x t < q) : Sample.Holds x (t + 1) a j := by
  unfold Sample.Holds at h ⊢
  rwa [kept_succ, if_neg hz, List.append_nil]

theorem expand_eq {b rho A} (hA : A ∈ expandA ml65 real b rho) (k : Fin 6) (m : Fin 5) (i : Fin 256) :
    Aggregate.Built.expand rho k m i = A[k][m][i] := by
  have ex : ∃ b, (expandA ml65 real b rho).isSome := ⟨b, by rw [Option.mem_def.1 hA]; rfl⟩
  let n : Bound := ⟨max b.ball ex.choose.ball, max b.bounded ex.choose.bounded, max b.ntt ex.choose.ntt,
    max b.tries ex.choose.tries⟩
  rw [Aggregate.Built.expand, dif_pos ex, Option.some.inj ((expandA_keeps _ _ n ⟨le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _⟩ _ (Option.some_get _).symm).symm.trans (expandA_keeps _ _ n ⟨le_max_left _ _,
      le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ _ hA))]

theorem zeta_eq (i : ℕ) (hi : i < 256) : Aggregate.Flat.zeta i = 1753 ^ (2 * bitRev8 i + 1) := by
  have b : ∀ i < 256, ∑ b ∈ range 8, (if i.testBit b then 2 ^ (7 - b) else 0) = bitRev8 i := by decide +kernel
  rw [Aggregate.Flat.zeta_form, b i hi]
theorem ntt_transform (w : Rq) (f : ℕ → ℤ) (h : ∀ j : Fin 256, w[j] = (f j : Fq)) (i : Fin 256) :
    (ntt w)[i] = Aggregate.Flat.transform f i := by
  rw [transform_holds.2.1 w i, Aggregate.Flat.transform_form, sum_range, zeta_eq i i.2]
  exact sum_congr rfl fun j _ => by rw [h]
theorem val_of_red {r : Poly} (hr : Red r) (i : Fin 256) : (r.val[i.val]!).val = ((rq r)[i]).val := by
  rw [Fin.getElem_fin, rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (hr i i.2)]

end Refine.Flat
