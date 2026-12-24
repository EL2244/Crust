import Refine.GlazeJoined.Proof.Prove.Words
import Refine.Glaze.Proof.Draw.Stream
import Refine.GlazeProof.Proof.HashSponge
/-! # The coin of a trial -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
open Rust.Scalar

theorem rounded_range {x B : ℤ} {s : ℕ} (hs : 1 ≤ s) (h0 : 0 ≤ x) (h : x ≤ B * 2 ^ s) : 0 ≤ rounded x s ∧ rounded x s ≤ B := by
  have p : (0 : ℤ) < 2 ^ s := by positivity
  have e : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have q : (0 : ℤ) < 2 ^ (s - 1) := by positivity
  have hB : 0 ≤ B := by by_contra c; nlinarith
  unfold rounded
  rcases h0.eq_or_lt with rfl | h1
  · simpa using hB
  · rw [Int.sign_eq_one_of_pos h1, abs_of_pos h1, one_mul]
    exact ⟨Int.ediv_nonneg (by omega) p.le, Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul p (by nlinarith))⟩
theorem rounded_abs {x B : ℤ} {s : ℕ} (hs : 1 ≤ s) (h : |x| ≤ B * 2 ^ s) : |rounded x s| ≤ B := by
  have := rounded_range hs (abs_nonneg x) h
  have e : |rounded x s| = rounded |x| s := by
    rcases lt_trichotomy x 0 with c | rfl | c
    · have : 0 ≤ (|x| + 2 ^ (s - 1)) / 2 ^ s := Int.ediv_nonneg (by positivity) (by positivity)
      simp only [rounded, Int.sign_eq_neg_one_of_neg c, Int.sign_eq_one_of_pos (abs_pos.2 c.ne), abs_abs, neg_mul, one_mul, abs_neg, abs_of_nonneg this]
    · simp [rounded]
    · rw [abs_of_pos c] at this ⊢; exact abs_of_nonneg this.1
  exact e ▸ this.2
theorem chance_val : short.CHANCE.val = 120 := by simp [short.CHANCE]
theorem exponent_val : short.EXPONENT.val = 100 := by simp [short.EXPONENT]
theorem shl128 (x : ℤ) (n : ℕ) (h : |x * 2 ^ n| < 2 ^ 127) : (x <<< n).bmod I128.size = x * 2 ^ n := by
  rw [Int.shiftLeft_eq, show I128.size = 2 ^ (127 + 1) by simp [I128.size, I128.numBits]]; exact bmod_id h

def series (t : ℤ) (k : ℕ) : ℤ := (List.range k).foldl (fun a (i : ℕ) => 2 ^ 120 - rounded (rounded (t * a) 120 * (2 ^ 120 / (28 - i))) 120) (2 ^ 120)
theorem series_zero (t : ℤ) : series t 0 = 2 ^ 120 := rfl
theorem series_succ (t : ℤ) (k : ℕ) : series t (k + 1) = 2 ^ 120 - rounded (rounded (t * series t k) 120 * (2 ^ 120 / (28 - k))) 120 := by
  unfold series; rw [List.range_succ, List.foldl_concat]
theorem power_eq (x : ℤ) : power x = series (rounded (x * 2 ^ 20 * 58966440806378323534486035691038621099) 126) 28 + 2 ^ 10 := by
  unfold power series; rfl
attribute [local irreducible] series power rounded
theorem power_loop_spec (one t : I128) (v1 : one.val = 2 ^ 120) (bt : 0 ≤ t.val ∧ t.val ≤ 2 ^ 120) :
    short.power_loop ⟨0#i128, short.TERMS⟩ one t one ⦃ r => r.val = series t.val 28 ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 120 ⦄ := by
  have c := chance_val
  have T : short.TERMS.val = 28 := by simp [short.TERMS]
  unfold short.power_loop
  refine signed_loop signed128 _ (fun k a => a.val = series t.val k ∧ 0 ≤ a.val ∧ a.val ≤ 2 ^ 120) _ _ _ 28 rfl T _
    ⟨v1.trans (series_zero _).symm, by omega, by omega⟩ ?_ ?_
  · rintro i k it it' a hi hk e ⟨a1, a2, a3⟩
    simp only [short.power_loop.body, e, bind_tc_ok, lift]
    have b1 := rounded_range (x := t.val * a.val) (B := 2 ^ 120) (s := 120) (by omega) (mul_nonneg bt.1 a2) (mul_le_mul bt.2 a3 a2 (by omega))
    step with Glaze.mul_shift_spec t a short.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨u, eu⟩
    step as ⟨w, ew⟩
    step as ⟨q, eq⟩
    have vq : q.val = 2 ^ 120 / (28 - k) := by rw [eq, ew, T, hi, v1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have bq : 0 ≤ q.val ∧ q.val ≤ 2 ^ 120 := by
      rw [vq]; exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_self _ (by omega)⟩
    rw [c] at eu
    rw [← eu] at b1
    have b2 := rounded_range (x := u.val * q.val) (B := 2 ^ 120) (s := 120) (by omega) (mul_nonneg b1.1 bq.1) (mul_le_mul b1.2 bq.2 bq.1 (by omega))
    step with Glaze.mul_shift_spec u q short.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨m, em⟩
    rw [c] at em
    have s := sub128 one m (by rw [abs_lt]; omega)
    refine ⟨_, rfl, by rw [series_succ, ← a1, s, v1, em, eu, vq], by omega, by omega⟩
  · rintro it it' a e h
    simp only [short.power_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem power_spec (f : I128) (h : 0 ≤ f.val ∧ f.val < 2 ^ 100) : short.power f ⦃ r => r.val = power f.val ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 121 ⦄ := by
  unfold short.power
  have c := chance_val; have x := exponent_val
  step as ⟨one, e1⟩
  have v1 : one.val = 2 ^ 120 := by rw [e1, c, shl128 _ _ (by simp)]; simp
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  have vj : j.val = f.val * 2 ^ 20 := by rw [ej, ei, c, x, shl128 _ _ (by rw [abs_lt]; omega)]
  have l : short.LN2.val = 58966440806378323534486035691038621099 := by simp [short.LN2]
  have bt := rounded_range (x := j.val * short.LN2.val) (B := 2 ^ 120) (s := 126) (by omega) (by rw [vj, l]; omega) (by rw [vj, l]; omega)
  step with Glaze.mul_shift_spec j short.LN2 126#u32 (by decide) (by decide) (show |rounded (j.val * short.LN2.val) 126| < _ by rw [abs_lt]; omega) as ⟨t, et⟩
  replace et : t.val = rounded (j.val * short.LN2.val) 126 := et
  step with power_loop_spec one t v1 (et ▸ bt) as ⟨a, ea, a2, a3⟩
  step as ⟨k, ek⟩
  step as ⟨y, ey⟩
  have vy : y.val = 2 ^ 10 := by rw [ey, ek, c, shl128 _ _ (by simp)]; simp
  have s := add128 a y (by rw [abs_lt]; omega)
  refine ⟨?_, by omega, by omega⟩
  rw [s, vy, ea, et, vj, l, power_eq]

theorem read_add (f : Flow) (i m n : ℕ) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun k h1 h2 => ?_
  simp only [Mldsa.read, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  split
  · rfl
  · congr 1; omega
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  unfold number; rw [List.map_append, Nat.ofDigits_append, List.length_map]
theorem wide_spec {f i} (d) (h : Gives d f i) : short.wide d ⦃ x d' => x.val = number (read f i 16) ∧ Gives d' f (i + 16) ⦄ := by
  unfold short.wide
  simp only [lift, bind_tc_ok]
  step as ⟨a, d1, ea, g1⟩
  step as ⟨b, d2, eb, g2⟩
  step as ⟨c, ec⟩
  have ha : a.val < 2 ^ 64 := a.hBounds
  have hb : b.val < 2 ^ 64 := b.hBounds
  have vc : c.val = b.val * 2 ^ 64 := by
    rw [ec, Glaze.Fx.c128, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  refine ⟨?_, by simpa [Nat.add_assoc] using g2⟩
  rw [or_high (k := 64) (by rw [Glaze.Fx.c128]; exact ha) vc, Glaze.Fx.c128, ea, eb]
  rw [read_add f i 8 8, number_append, Glaze.Argument.read_length]
  omega

attribute [local irreducible] number Mldsa.read in
/-- The coin is 1 or 0. -/
theorem coin_spec {f i} (d) (h : Gives d f i) (e : I128) (he : 0 ≤ e.val) : short.coin d e ⦃ x d' => x.val ≤ 1 ∧ Gives d' f (i + 32) ∧
    (x.val = 1 ↔ (∀ j : ℕ, j < 128 → (j : ℤ) < e.val / 2 ^ 100 → ¬ (number (read f i 16)).testBit j) ∧
      (number (read f (i + 16) 16) / 2 ^ 8 : ℕ) < power (e.val % 2 ^ 100)) ⦄ := by
  unfold short.coin
  have c := chance_val; have x := exponent_val
  have be := Glaze.Fx.bnd e
  step as ⟨w, ew⟩
  have vw : (IScalar.cast .I64 w).val = e.val / 2 ^ 100 := by
    rw [IScalar.cast_val_eq, ew, x, shr_eq]; exact bmod_id' (n := 63) (by omega)
  simp only [lift, bind_tc_ok]
  generalize IScalar.cast .I64 w = whole at vw
  step with wide_spec d h as ⟨bits, d1, eb, g1⟩
  have loop : short.coin_loop ⟨0#i32, 128#i32⟩ whole bits 0#u64 ⦃ s => s.val ≤ 1 ∧
      (s.val = 0 ↔ ∀ j : ℕ, j < 128 → (j : ℤ) < whole.val → ¬ bits.val.testBit j) ⦄ := by
    unfold short.coin_loop
    refine signed_loop signed32 _ (fun k s => s.val ≤ 1 ∧ (s.val = 0 ↔ ∀ j : ℕ, j < k → (j : ℤ) < whole.val → ¬ bits.val.testBit j)) _ _ _ 128 rfl rfl _
      (by simp) ?_ ?_
    · rintro i k it it' s hi hk e ⟨s1, s2⟩
      simp only [short.coin_loop.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      have sb := sub64 (IScalar.cast .I64 i) whole (by rw [cast64, abs_lt]; omega)
      step as ⟨m, em⟩
      have vm : m.val = if (k : ℤ) < whole.val then -1 else 0 := by
        rw [em, shr_sign _ rfl, sb, cast64, hi]; simp
      simp only [core.hint.black_box, bind_tc_ok]
      have mk := (mask_of_sign vm .U64).and_right (UScalar.cast .U64 u &&& 1#u64)
      have lo : (UScalar.cast .U64 u &&& 1#u64).val = if bits.val.testBit k then 1 else 0 := by
        rw [and_low (k := 1) rfl, Glaze.Fx.c64, eu, Nat.mod_mod_of_dvd _ (by norm_num), show i.val.toNat = k by simp [hi],
          Nat.shiftRight_eq_div_pow, pow_one, Glaze.Argument.bit_eq]
      rw [lo] at mk
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [UScalar.val_or, mk]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 s1 with z | z <;> rw [z] <;> split_ifs <;> decide
      · rw [or_zero, mk, s2]
        constructor
        · rintro ⟨p, q⟩ j hj hw
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
          · exact p j c hw
          · simpa [hw] using q
        · intro p
          refine ⟨fun j hj => p j (by omega), ?_⟩
          split_ifs with c1 c2
          · exact absurd c2 (p k (by omega) c1)
          all_goals rfl
    · rintro it it' s e h
      simp only [short.coin_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨set, s1, s2⟩
  step with wide_spec d1 g1 as ⟨y, d2, ey, g2⟩
  step as ⟨n, en⟩
  step as ⟨z, ez⟩
  step as ⟨o, eo⟩
  have vo : o.val = 2 ^ 100 := by rw [eo, x, shl128 _ _ (by simp)]; simp
  step as ⟨p, ep⟩
  have va := and_low' e p (k := 100) (by simp) (by omega)
  step with power_spec _ (by rw [va]; omega) as ⟨q, eq, q1, q2⟩
  have vz : z.val = y.val / 2 ^ 8 := by rw [ez, en, c, Nat.shiftRight_eq_div_pow]
  have ly := Glaze.Fx.lt128 y
  have vh : (UScalar.hcast .I128 z).val = z.val := by rw [Glaze.Fx.hcastI, Glaze.Fx.bmod128 (by rw [abs_lt]; omega)]
  have sb := sub128 (UScalar.hcast .I128 z) q (by rw [vh, abs_lt]; omega)
  step as ⟨b, eb'⟩
  have vb : b.val = if (z.val : ℤ) < q.val then -1 else 0 := by
    rw [eb', shr_sign _ rfl, sb, vh]; simp
  have mk := (mask_of_sign vb .U64).and_left 1#u64
  have nt : (IScalar.hcast .U64 b &&& 1#u64 &&& ~~~set).val = if (z.val : ℤ) < q.val ∧ set.val = 0 then 1 else 0 := by
    rw [UScalar.val_and, mk]
    have : (~~~set).val = 2 ^ 64 - 1 - set.val := by
      show (~~~set.bv).toNat = _; rw [BitVec.toNat_not]; rfl
    rw [this]
    by_cases c1 : (z.val : ℤ) < q.val <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 s1 with z | z <;> rw [z] <;> simp only [c1] <;> decide
  refine ⟨by rw [nt]; split <;> omega, by simpa [Nat.add_assoc] using g2, ?_⟩
  rw [nt, ← vw, ← eb, ← s2, ← ey, ← vz, ← va, ← eq]
  by_cases c1 : (z.val : ℤ) < q.val <;> by_cases c2 : set.val = 0 <;> simp only [c1, c2] <;> decide

end Refine.GlazeJoined.Prover
