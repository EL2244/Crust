import MoulinHelped.Witness.NonzeroKey.Batch
import MoulinHelped.Witness.NonzeroKey.KeyGeneration
import MoulinHelped.Witness.NonzeroKeyOnBytes.Verify
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)

def mask₂ (k : ℕ) : Fp := if k = 512 then 30 else 0
def weightZ (i : Party (trio 1)) : ℤ := if i.val = 0 then 3 else if i.val = 1 then -3 else 1
theorem prod_filter_ne {ι M : Type} [Fintype ι] [CommMonoid M] {_ : DecidableEq ι} {a : ι} {f : ι → M} :
    ∏ b, (if b = a then 1 else f b) = ∏ b ∈ univ.erase a, f b := by
  rw [← mul_prod_erase _ _ (mem_univ a), if_pos rfl, one_mul]
  exact prod_congr rfl fun b hb => if_neg (mem_erase.1 hb).1
theorem trio_weight (key : KeyInfo) (i : Party (trio 1)) : weightIn (tb key).rounders i = (weightZ i : Twin) := by
  have p : (2 : Fp) ≠ 0 := by decide +kernel
  have q : (2 : Fq) ≠ 0 := by decide +kernel
  rw [tb_rounders, weightIn, if_pos (mem_univ _), MoulinMajority.weight, ← prod_filter_ne]
  refine (Fin.prod_univ_three (M := Twin) _).trans ?_
  obtain ⟨i, hi⟩ := i
  have : i < 3 := hi
  interval_cases i <;> refine Prod.ext ?_ ?_ <;> simp [trio, weightZ, Fin.ext_iff] <;> norm_num <;> field_simp <;> norm_num
theorem rounds₂ (key : KeyInfo) (u : ℕ → Fp) (hu : ∀ k < 2816, u k = (flat x₁ k : ℤ) - mask₂ k) :
    modq (rounded (tb key) u 0).1 = modq ρ₂.1 ∧ modq (rounded (tb key) u 0).2 = modq ρ₂.2 := by
  obtain ⟨e1, e2⟩ := batch_made.2 key (fun k => (flat x₁ k : ℤ)) fun _ _ => rfl
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · have := k.2
    have e := congrFun e1 k
    simp only [modq, rounded, zero_add, residue, both, hu k (by omega), mask₂, ρ₁, ρ₂] at e ⊢
    split_ifs with h
    · simp [flat_x₁ (show k.val < 2816 by omega)]
    · rw [sub_zero]; exact e
  · have := k.2
    have e := congrFun e2 k
    simp only [modq, rounded, zero_add, residue, both, hu (1280 + k) (by omega), mask₂, ρ₁, ρ₂, if_neg (show ¬ 1280 + k.val = 512 by omega), sub_zero] at e ⊢
    exact e
theorem key_made_at (g : Oracles) (s : Pair) (hs : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ T δ N κ wd key, KeyEarly T δ keyR N κ ∧ KeyLate g T δ keyR N κ wd 9 key ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
      ∃ c : ℕ → Vals, cut (2944, 1280) (c 0) = keyAndGram Class.c32.row s ∧ TrueTags (c 0) ∧ ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ keyR N κ wd)
        (D (.keygen 0) T δ keyR N)) (keepK T δ keyR N κ wd j) = curve 1 c ((trio 1).point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts (sgKey s) sgKey_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_key t 0 htm _ hT
  have hold : mk0.parties = univ := trio_on_zero
  have hz : KeyKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) s := key_out (i := ⟨0, by decide⟩) (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hs hb hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hs hz
  obtain ⟨c, hc0, tags, hc⟩ := key_shared g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl hs hz
  exact ⟨T, δ, N, _, _, key, he, key_late_of' (fun _ => wide_zero _) hnf (fun j => ⟨8, by omega, hst j⟩)
    (fun j => ⟨9, le_rfl, hrep j⟩) hhome, hT0, c, hc0, tags, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
end MoulinHelped.Witness.Keyed
