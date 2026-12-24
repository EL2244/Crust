import Refine.SeedEngine.Proof.Terms.Base
import Refine.SeedEngine.Proof.Rings.Calls
import Refine.SeedEngine.Proof.Rings.Lanes
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Short
/-! # Weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms

/-- The loop collects pr(L z^k). -/
theorem row_spec {m : ℕ} {L : K} (e : small.Small) (he : IsSmall e m) (a : U8) (ha : IsE m a L) (n : Usize) (hn : n.val ≤ 15) :
    terms.Weight.new_loop ⟨0#usize, n⟩ e.m e.low 0#u32 a ⦃ r => ∀ i, r.val.testBit i = (i < n.val && pr m (L * zeta m ^ i)) ⦄ := by
  unfold terms.Weight.new_loop
  refine index_loop _ (fun k (s : U32 × U8) => (∀ i, s.1.val.testBit i = (i < k && pr m (L * zeta m ^ i))) ∧ IsE m s.2 (L * zeta m ^ k))
    _ _ _ (0#u32, a) (by simp) ⟨by simp, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨row, p⟩ hk e' ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [terms.Weight.new_loop.body, e', bind_tc_ok]
    step as ⟨i2, h3⟩
    step as ⟨i3, h4⟩
    step as ⟨i4, h5⟩
    step as ⟨row1, h6⟩
    refine spec_bind (double_spec e p he h2) fun p' h7 => ?_
    refine spec_ok _ |>.2 ⟨(row1, p'), rfl, fun i => ?_, by
      show IsE m p' _
      rwa [show L * zeta m ^ (k.val + 1) = zeta m * (L * zeta m ^ k.val) by ring]⟩
    have hp : pr m (L * zeta m ^ k.val) = p.val.testBit 0 := by rw [← h2.2, pr_inE he.1 h2.1]
    have e3 : i3.val = (p.val.testBit 0).toNat := by
      rw [h4, UScalar.val_and, h3, U8.cast_U32_val_eq, show (1#u32 : U32).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.toNat_testBit]
      simp
    have e4 : i4.val = (p.val.testBit 0).toNat * 2 ^ k.val := by
      have : 2 ^ k.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (p.val.testBit 0).toNat ≤ 1 := Bool.toNat_le _
      rw [h5, e3, Nat.shiftLeft_eq, U32.size_eq, Nat.mod_eq_of_lt (by nlinarith)]
    show row1.val.testBit i = _
    rw [h6, UScalar.val_or, Nat.testBit_or, h1, e4, Nat.testBit_mul_two_pow]
    rcases Nat.lt_trichotomy i k.val with c | c | c
    · simp [c, Nat.lt_succ_of_lt c, Nat.not_le_of_lt c]
    · subst c; rw [hp]; cases p.val.testBit 0 <;> simp
    · have : (p.val.testBit 0).toNat.testBit (i - k.val) = false :=
        Nat.testBit_lt_two_pow ((Bool.toNat_lt _).trans_le (Nat.pow_le_pow_right (n := 2) (i := 1) (by norm_num) (by omega)))
      rw [this]
      simp [Nat.not_lt_of_gt c, show ¬ i < k.val + 1 by omega]
  · rintro it it' ⟨row, p⟩ e' ⟨h1, -⟩
    simp only [terms.Weight.new_loop.body, e', bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h1⟩

/-- The weight at a slot in the Galois ring, read in the check ring. -/
theorem weight_slot {t : keys.Terms} (h : Valid t) {n U j : ℕ} (h1 : 1 ≤ n) (hU : U < 2 ^ t.n.val) (hj : j < t.n.val) (s : ℕ) :
    embedL (degree_of h).1 h1 (weight (pointG _ n) (inG _ n (Words.Rings.slotNum t s)) U j) = weightZ t n U j s := by
  have hm := (degree_of h).1
  have hd := (degree_of h).2
  have sl : 1 ≤ t.slots.val := (Words.Rings.valid_bounds h).2.1
  have pt : ∀ l, embedL hm h1 (pointG _ n l) = pointZ _ n l := fun l => embedL_digits hm h1 _
  have es : digits (zetaL (degreeOf t) n) (Words.Rings.slotNum t s) = slotZ t n s := by
    unfold Words.Rings.slotNum slotZ; split <;> simp
  rw [weightZ, weight, weight, map_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  have := Finset.mem_range.1 (members_subset hU hl)
  have u : IsUnit (pointG (degreeOf t) n j - pointG _ n l) := unit_inG hm (by omega) (by omega) (by omega)
  rw [map_mul, map_sub, pt, embedL_digits, es, ← pt j, ← pt l, ← map_sub]
  exact congrArg _ (inverse_eq (by rw [← map_mul, Ring.mul_inverse_cancel _ u, map_one])).symm

end Terms

theorem weighs_holds : Weighs := by
  intro t panel j s ht hp hj hs
  obtain ⟨hd, hn⟩ := degree_of ht
  have hb := hd.bounds
  obtain ⟨v1, v2, v3, -, v5, v6, -⟩ := id ht
  unfold terms.Weight.new
  refine spec_bind (small_spec t ht) fun e he => ?_
  refine spec_bind (slot_spec t s ht hs) fun a ha => ?_
  refine spec_bind (lagrange_atE_spec t.n.val e panel j a he ha (by omega) hp hj (by omega)) fun L hL => ?_
  have hm := he.2.1
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  refine spec_bind (Terms.row_spec e he L hL i2 (by omega)) fun row hrow => ?_
  refine spec_bind (lagrange_atQ_spec panel j s (by omega) (by omega)) fun r hr => ?_
  refine spec_bind (fp.lagrange_at_spec panel j s (by omega) (by omega)) fun v hv => ?_
  refine spec_bind (Words.Rings.slot_val t s ht hs) fun a' ha' => ?_
  refine spec_bind (Words.Rings.g_lagrange he panel j a' (h := t.n.val) (by omega) hp (ha' ▸ Words.Rings.slotNum_lt ht hs) hj (by omega)) fun g hg => ?_
  refine spec_bind (lagrangeP_spec panel j (by omega)) fun u hu => ?_
  refine spec_bind (embedK_spec e L he hL) fun k hk => ?_
  refine spec_ok _ |>.2 ⟨⟨rfl, rfl, hm⟩, fun i => ?_, hk, hr, fun n n1 n2 => ?_, hu, hv⟩
  · rw [hrow, h2, h1, hm]; rfl
  · exact (embedL_along hd n1 _).symm.trans ((congrArg _ (hg n n2)).trans (ha' ▸ Terms.weight_slot ht n1 hp hj s.val))

end Refine.SeedEngine.Batch.Proof
