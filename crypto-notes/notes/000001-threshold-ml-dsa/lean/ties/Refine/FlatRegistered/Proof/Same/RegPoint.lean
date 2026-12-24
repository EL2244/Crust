-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Aggregate.Registered.Statement.Rounds
import Rust.FlatVerifyRegistered.Funs.RegisteredEncode
/-! # The points of the positions of tree 0 -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (turned pointQ pointP)

/-- The two moduli. -/
def IsModulus (M : U64) : Prop := M.val = 8380417 ∨ M.val = 2199021936641
theorem IsModulus.pos {M : U64} (h : IsModulus M) : 1 < M.val := by rcases h with h | h <;> omega
theorem LOG_COSET_val : registered.LOG_COSET.val = 13 := by simp [registered.LOG_COSET]
theorem LOG_PLACES_val : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
theorem p_eq : Aggregate.Flat.p = 2199021936641 := by decide

theorem encode_mul_spec {M : U64} (hM : IsModulus M) (a b : U64) (ha : a.val < M.val) (hb : b.val < M.val) :
    registered.encode.mul M a b ⦃ r => r.val = a.val * b.val % M.val ⦄ := by
  unfold registered.encode.mul registered.encode.P
  step with P_spec as ⟨i, hi⟩
  rw [p_eq] at hi
  split
  · subst M
    have := mulp_spec a b (by omega) (by omega)
    rwa [p_eq, ← hi] at this
  · have hq : M.val = 8380417 := by
      rcases hM with h | h
      · exact h
      · exact absurd (UScalar.eq_of_val_eq (h.trans hi.symm)) ‹_›
    have : a.val * b.val ≤ 8380417 * 8380417 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨w, hw⟩
    step as ⟨r, hr⟩
    rw [hr, hw]
theorem encode_pow_spec {M : U64} (hM : IsModulus M) (u k : U64) (hu : u.val < M.val) :
    registered.encode.pow M u k ⦃ r => r.val = u.val ^ k.val % M.val ⦄ := by
  have h1 := hM.pos
  unfold registered.encode.pow registered.encode.pow_loop
  refine loop.spec_decr_nat (fun s => s.2.1.val) (fun s => s.1.val < M.val ∧ s.2.2.val < M.val ∧
    s.2.2.val * s.1.val ^ s.2.1.val % M.val = u.val ^ k.val % M.val) _ _ _ ?_ ⟨hu, h1, by simp⟩
  rintro ⟨a, e, r⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  simp only [registered.encode.pow_loop.body]
  split
  · step as ⟨i, hi⟩
    have hi' : i.val = e.val % 2 := by rw [hi]; exact Scalar.and_low (k := 1) rfl
    refine WP.spec_bind (Pₘ := fun r' : U64 => r'.val = r.val * a.val ^ (e.val % 2) % M.val) ?_ fun r' hr => ?_
    · split
      · have : e.val % 2 = 1 := by rw [← hi']; scalar_tac
        simpa [this] using encode_mul_spec hM r a h1 h0
      · have : e.val % 2 = 0 := by have : i.val ≠ 1 := by scalar_tac
                                   omega
        simp [this, Nat.mod_eq_of_lt h1]
    · step with encode_mul_spec hM a a h0 h0 as ⟨a', ha'⟩
      step as ⟨e', he'⟩
      have he : e'.val = e.val / 2 := by rw [he', Nat.shiftRight_eq_div_pow]
      refine ⟨ha' ▸ Nat.mod_lt _ (by omega), hr ▸ Nat.mod_lt _ (by omega), ?_, by scalar_tac⟩
      rw [← h2, hr, ha', he, Nat.mod_mul_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq,
        ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
  · have : e.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rw [← h2, this, pow_zero, mul_one, Nat.mod_eq_of_lt h1]
theorem encode_base_spec (M : U64) : registered.encode.base M ⦃ r => r.val = if M.val = 8380417 then 10 else 3 ⦄ := by
  unfold registered.encode.base registered.encode.Q
  have e : (UScalar.cast .U64 fq.Q).val = 8380417 := by rw [← Q_val]; simp
  simp only [bind_tc_ok]
  split
  · subst M; simp [e]
  · rw [if_neg fun h => ‹¬ _› (UScalar.eq_of_val_eq (h.trans e.symm))]; simp

theorem turned_mod (x : ℕ) : turned (x % 8192) = turned x :=
  sum_congr rfl fun i hi => by
    rw [show 8192 = 2 ^ 13 from rfl, Nat.testBit_mod_two_pow]; simp [mem_range.1 hi]
theorem turned_lt (x : ℕ) : turned x < 8192 :=
  (sum_le_sum (g := fun i => 2 ^ (12 - i)) fun i _ => by split <;> simp).trans_lt (by decide)
theorem point_turned_spec (x : U32) : registered.encode.turned x ⦃ r => r.val = turned x.val ⦄ := by
  unfold registered.encode.turned registered.encode.turned_loop
  have c := LOG_COSET_val
  refine index_loop _ (fun k (t : U64) => t.val = ∑ i ∈ range k, if x.val.testBit i then 2 ^ (12 - i) else 0) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' t hi e h
    simp only [registered.encode.turned_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    have hb' : d.val = if x.val.testBit i.val then 1 else 0 := by
      have : b.val = a.val % 2 := by rw [hb]; exact Scalar.and_low (k := 1) rfl
      rw [hd, UScalar.cast_val_eq, this, ha, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      have := Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val)
      rcases this with h | h <;> simp [h]
    have hl' : l.val = 12 - i.val := by omega
    have h2 : 2 ^ (12 - i.val) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    step as ⟨m, hm⟩
    have hm' : m.val = if x.val.testBit i.val then 2 ^ (12 - i.val) else 0 := by
      rw [hm, hb', hl', Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
      split
      · rw [one_mul, Nat.mod_eq_of_lt (by omega)]
      · simp
    have ht : t.val ≤ 13 * 2 ^ 12 := by
      rw [h]
      refine (sum_le_card_nsmul _ _ (2 ^ 12) fun j _ => ?_).trans (by simp; omega)
      split
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · omega
    have : m.val ≤ 2 ^ 12 := by rw [hm']; split <;> omega
    step as ⟨n, hn⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hn, h, hm']⟩
  · intro it it' t e h
    simp only [registered.encode.turned_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, by rw [h, c]; rfl⟩
theorem point_spec {M : U64} (hM : IsModulus M) (x : U32) : registered.encode.point M x ⦃ r =>
    r.val = (if M.val = 8380417 then 10 else 3) ^ (x.val / 8192 + turned x.val * ((M.val - 1) / 8192)) % M.val ⦄ := by
  unfold registered.encode.point
  have c := LOG_COSET_val
  have h1 := hM.pos
  have hx : x.val < 2 ^ 32 := x.hBounds
  have ht := turned_lt x.val
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  step with encode_base_spec as ⟨b, hb⟩
  step with point_turned_spec as ⟨t, ht'⟩
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  have hk' : k.val = x.val / 8192 := by rw [hk, UScalar.cast_val_eq, hi, c, Nat.shiftRight_eq_div_pow]; simp; omega
  have hn' : n.val = (M.val - 1) / 8192 := by rw [hn, hm, c, Nat.shiftRight_eq_div_pow]
  have : t.val * n.val ≤ 8192 * 2 ^ 41 := Nat.mul_le_mul (by omega) (by rcases hM with h | h <;> omega)
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  refine WP.spec_mono (encode_pow_spec hM b s (by rcases hM with h | h <;> simp [hb, h])) fun r hr => ?_
  rw [hr, hb, hs, hw, hk', ht', hn']
theorem pointQ_val (x : ℕ) : (pointQ x).val = 10 ^ (x / 8192 + turned x * 1023) % 8380417 := by
  rw [pointQ, turned_mod, mul_comm, ← ZMod.val_natCast]; simp
theorem pointP_val (x : ℕ) : (pointP x).val = 3 ^ (x / 8192 + turned x * ((2199021936641 - 1) / 8192)) % 2199021936641 := by
  rw [pointP, turned_mod, ← p_eq, ← ZMod.val_natCast]; simp
theorem pointQ_spec (x : U32) : registered.encode.point 8380417#u64 x ⦃ r => r.val = (pointQ x.val).val ⦄ :=
  WP.spec_mono (point_spec (.inl rfl) x) fun r hr => by rw [hr, pointQ_val]; rfl
theorem pointP_spec (x : U32) : registered.encode.point 2199021936641#u64 x ⦃ r => r.val = (pointP x.val).val ⦄ :=
  WP.spec_mono (point_spec (.inr rfl) x) fun r hr => by rw [hr, pointP_val]; rfl
theorem points_spec (x : U32) :
    registered.points x ⦃ r => r.1.val = (pointQ x.val).val ∧ r.2.val = (pointP x.val).val ⦄ := by
  unfold registered.points
  step with pointQ_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with pointP_spec as ⟨d, hd⟩
  refine ⟨?_, hd⟩
  have := ZMod.val_lt (pointQ x.val)
  rw [hb, UScalar.cast_val_eq, ha]
  exact Nat.mod_eq_of_lt (this.trans (by decide))

end Refine.FlatRegistered.Code
