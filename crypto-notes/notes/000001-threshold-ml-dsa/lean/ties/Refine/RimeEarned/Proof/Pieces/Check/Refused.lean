import Refine.RimeEarned.Proof.Pieces.Check.Words
import Refine.RimeEarned.Proof.Pieces.Shares.Base
import Refine.RimeEarned.Proof.Test
import Refine.RimeEarned.Proof.Rows
/-! # Line 2 of the key check -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {x : params.Row} {ρ : Row} {X : ℕ → ℤ}
theorem outside_spec (v : Slice SignedPoly) {n : ℕ} (hv : Holds n v.val X) (hX : Within (256 * n) (2 ^ 29 + 1) X) (nb : U32) (hn : nb.val ≤ 18) :
    check.outside v nb ⦃ r => r.val = 0 ↔ ∀ p < 256 * n, -2 ^ nb.val ≤ X p ∧ X p < 2 ^ nb.val ⦄ := by
  have hp : 2 ^ nb.val ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hn
  have h0 : 0 < 2 ^ nb.val := by positivity
  generalize hq : 2 ^ nb.val = q at hp h0
  have hz : (2 : ℤ) ^ nb.val = q := by rw [← hq]; simp
  unfold check.outside check.outside_loop0
  refine spec_mono (zero_loop _ (fun l => ∀ i < 256, -2 ^ nb.val ≤ X (256 * l + i) ∧ X (256 * l + i) < 2 ^ nb.val) _ _ ?_ ?_) fun r hr => ?_
  · intro l it it' s hl e
    have hl : l.val < n := by rw [← hv.1]; simpa using hl
    unfold check.outside_loop0.body check.outside_loop0_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (zero_loop _ (fun i => -2 ^ nb.val ≤ X (256 * l.val + i) ∧ X (256 * l.val + i) < 2 ^ nb.val) _ _ ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro i it it' s hi e
      have hi : i.val < 256 := hi
      unfold check.outside_loop0_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (sget v l (hv.1 ▸ hl)) fun a ha => spec_bind (aget a i hi) fun u hu => ?_
      have eu : u.val = X (256 * l.val + i.val) := by rw [hu, ha, Holds.at hv hl hi]
      have b := abs_le.1 (hX (256 * l.val + i.val) (by omega))
      step as ⟨w, hw⟩
      have ew : w.val = q := by
        rw [hw, Int.shiftLeft_eq, one_mul, hz,
          show I32.size = 4294967296 by simp [I32.size, I32.numBits]]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [or_zero, hy, IScalar.hcast_val_eq, Signed.add32 _ _ (by rw [abs_lt, ew]; push_cast at b; omega), hk, eu, ew, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff, pow_succ, hq]
      refine and_congr_right fun _ => ?_
      rw [hz, show (2 : ℤ) ^ UScalarTy.U32.numBits = 4294967296 from rfl]
      push_cast at b
      omega
    · intro it it' x e; simp [check.outside_loop0_loop0.body, e]
  · intro it it' x e; simp [check.outside_loop0.body, e]
  · rw [hr]
    have : (Slice.len v).val = n := by rw [← hv.1]; simp
    rw [this]
    refine ⟨fun h p hp => ?_, fun h => ⟨rfl, fun l hl i hi => h _ (by omega)⟩⟩
    have := h.2 (p / 256) (by omega) (p % 256) (by omega)
    rwa [Nat.div_add_mod] at this
theorem holds_one {ty : IScalarTy} {v : List (Array (IScalar ty) 256#usize)} (h : Holds 11 v X) : Holds 5 (List.slice 0 5 v) X :=
  ⟨by simp [List.slice, h.1], fun p hp => by rw [get_slice _ _ _ (by omega), zero_add, h.2 p (by omega)]⟩
theorem holds_two {ty : IScalarTy} {v : List (Array (IScalar ty) 256#usize)} (h : Holds 11 v X) : Holds 6 (v.drop 5) fun p => X (1280 + p) :=
  ⟨by simp [h.1], fun p hp => by
    rw [get_drop, Holds.at h (by omega) (by omega)]; congr 1; omega⟩
omit [rime_earned.Ext] in section
theorem rows_norms : ∀ ρ ∈ rows, 1 ≤ ρ.X1 ∧ 1 ≤ ρ.X2 ∧ ρ.a1 * (ρ.X2 - 1) < 2 ^ 46 ∧ ρ.a2 * (ρ.X1 - 1) < 2 ^ 46 ∧
    (ρ.X1 - 1) * (ρ.X2 - 1) < 2 ^ 60 ∧ ρ.nr < 2 ^ 30 ∧ 1 ≤ ρ.den ∧ ρ.den < 2 ^ 16 ∧ ρ.den * (2 ^ ρ.nb1 + 1) ≤ 2 ^ 34 ∧
    ρ.den * (2 ^ ρ.nb2 + 1) ≤ 2 ^ 34 := by decide +kernel
theorem unrounded {d b : ℕ} (hd : 1 ≤ d) {v : ℤ} (h : -(b : ℤ) ≤ (v + d / 2) / d ∧ (v + d / 2) / d < b) : |v| ≤ (d * (b + 1) : ℕ) := by
  have e := Int.mul_ediv_add_emod (v + d / 2) d
  have m0 := Int.emod_nonneg (v + d / 2) (show (d : ℤ) ≠ 0 by omega)
  have m1 := Int.emod_lt_of_pos (v + d / 2) (show (0 : ℤ) < d by omega)
  generalize (v + d / 2) / (d : ℤ) = k at *
  have a1 : (d : ℤ) * -b ≤ d * k := mul_le_mul_of_nonneg_left h.1 (by omega)
  have a2 : (d : ℤ) * (k + 1) ≤ d * b := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [abs_le]; push_cast
  rw [mul_add, mul_one] at a2 ⊢; rw [mul_neg] at a1
  generalize (d : ℤ) * b = P at *; generalize (d : ℤ) * k = Q at *
  omega
theorem squares_le {n : ℕ} (hX : Within n (2 ^ 34) X) (hn : n ≤ 2048) : ∃ s : ℕ, ∑ p ∈ range n, X p ^ 2 = s ∧ s ≤ 2 ^ 79 := by
  have a : 0 ≤ ∑ p ∈ range n, X p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b : ∑ p ∈ range n, X p ^ 2 ≤ n * 2 ^ 68 := (sum_le_card_nsmul _ _ ((2 : ℤ) ^ 68) fun p hp => by
    rw [pow_two]
    exact (le_abs_self _).trans ((abs_mul_le (hX p (mem_range.1 hp)) (hX p (mem_range.1 hp))).trans (by norm_num))).trans (by simp)
  exact ⟨(∑ p ∈ range n, X p ^ 2).toNat, by omega, by omega⟩
end
theorem refused_spec (h : Checked x ρ) (v : Slice Long) (w : Slice SignedPoly) {X} (hv : Holds 11 v.val X) (hb : Within 2816 (2 ^ 56) X) (hw : Holds 11 w.val (ρ.rounded X))
    (hX : Within 2816 (2 ^ 29 + 1) (ρ.rounded X)) : check.refused x v w ⦃ r => r.val = 0 ↔ ρ.Good X ⦄ := by
  obtain ⟨r0, r0', r1, r2, r3, r4, d0, d1, q1, q2⟩ := rows_norms ρ h.1
  have lv : v.val.length = 11 := hv.1
  have lw : w.val.length = 11 := hw.1
  have w1 : Within (256 * 5) (2 ^ 29 + 1) (ρ.rounded X) := fun p hp => hX p (by omega)
  have w2 : Within (256 * 6) (2 ^ 29 + 1) fun p => ρ.rounded X (1280 + p) := fun p hp => hX _ (by omega)
  have nb := (reads h).snb
  have f := (reads h)
  have x1 := f.x1; have x2 := f.x2
  unfold check.refused
  rw [l1_eq h]
  refine spec_bind (U64.sub_spec (x := x.x1) (y := 1#u64) (by rw [x1]; exact r0)) fun s1 ⟨e1, _⟩ => ?_
  refine spec_bind (U64.sub_spec (x := x.x2) (y := 1#u64) (by rw [x2]; exact r0')) fun s2 ⟨e2, _⟩ => ?_
  replace e1 : s1.val = ρ.X1 - 1 := by rw [e1, x1]; rfl
  replace e2 : s2.val = ρ.X2 - 1 := by rw [e2, x2]; rfl
  refine spec_bind (den_spec h.base.first) fun den hden => ?_
  rw [bind_tc_ok]
  refine spec_bind (U64.mul_spec (x := x.a1) (y := s2) (by rw [f.a1, e2]; scalar_tac)) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨one, ho, _⟩
  have ho : Holds 5 one.val X := ho ▸ holds_one hv
  refine spec_bind (squares_spec one ho (by norm_num) fun p hp => hb p (by omega)) fun t1 ht1 => ?_
  refine spec_bind (U64.mul_spec (x := x.a2) (y := s1) (by rw [f.a2, e1]; scalar_tac)) fun j hj => ?_
  step as ⟨two, ht, _⟩
  have ht : Holds 6 two.val fun p => X (1280 + p) := ht ▸ holds_two hv
  refine spec_bind (squares_spec two ht (by norm_num) fun p hp => hb _ (by omega)) fun t2 ht2 => ?_
  refine spec_bind (U64.mul_spec (x := s1) (y := s2) (by rw [e1, e2]; scalar_tac)) fun k hk => ?_
  rw [f.a1, e2] at hi; rw [f.a2, e1] at hj; rw [e1, e2] at hk
  have m3 : ρ.nr * ((ρ.X1 - 1) * (ρ.X2 - 1)) ≤ 2 ^ 30 * 2 ^ 60 := Nat.mul_le_mul r4.le r3.le
  refine spec_bind (U128.mul_spec (x := core.convert.num.FromU128U64.from x.nr) (y := core.convert.num.FromU128U64.from k) (by
    simp only [core.convert.num.FromU128U64.from_val_eq, f.nr, hk]; scalar_tac)) fun b1 hb1 => ?_
  simp only [core.convert.num.FromU128U64.from_val_eq, f.nr, hk] at hb1
  have m4 : ρ.den * ρ.den ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul d1.le d1.le
  refine spec_bind (U64.mul_spec (x := den) (y := den) (by rw [hden]; scalar_tac)) fun dd hdd => ?_
  rw [hden] at hdd
  have m5 : b1.val * dd.val ≤ 2 ^ 30 * 2 ^ 60 * (2 ^ 16 * 2 ^ 16) := Nat.mul_le_mul (hb1 ▸ m3) (hdd ▸ m4)
  refine spec_bind (U128.mul_spec (x := b1) (y := core.convert.num.FromU128U64.from dd) (by
    simp only [core.convert.num.FromU128U64.from_val_eq]; scalar_tac)) fun bd hbd => ?_
  simp only [core.convert.num.FromU128U64.from_val_eq] at hbd
  step as ⟨o, ho'⟩
  step as ⟨u1, hu1, _⟩
  refine spec_bind (outside_spec u1 (hu1 ▸ holds_one hw) w1 x.nb1 (by rw [f.nb1]; omega)) fun a ha => ?_
  step as ⟨u2, hu2, _⟩
  refine spec_bind (outside_spec u2 (hu2 ▸ holds_two hw) w2 x.nb2 (by rw [f.nb2]; omega)) fun b hb => (spec_ok _).2 ?_
  rw [or_zero, or_zero, ha, hb, f.nb1, f.nb2, good_iff h, and_assoc]
  refine and_congr_right fun g1 => and_congr_right fun g2 => ?_
  obtain ⟨S1, c1, l1⟩ := squares_le (X := X) (n := 256 * 5) (fun p hp => (unrounded (b := 2 ^ ρ.nb1) d0 (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Row.rounded] using g1 p hp)).trans (by exact_mod_cast q1)) (by norm_num)
  obtain ⟨S2, c2, l2⟩ := squares_le (X := fun p => X (1280 + p)) (n := 256 * 6) (fun p hp => (unrounded (b := 2 ^ ρ.nb2) d0 (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Row.rounded] using g2 p hp)).trans (by exact_mod_cast q2)) (by norm_num)
  have c (d : I128) (s : ℕ) (e : d.val = (s : ℤ)) (hs : s ≤ 2 ^ 79) : (IScalar.hcast .U128 d).val = s := by
    rw [IScalar.hcast_val_eq, e, show (2 : ℤ) ^ UScalarTy.U128.numBits = 2 ^ 128 from rfl]; omega
  have m1 : i.val * S1 ≤ 2 ^ 46 * 2 ^ 79 := Nat.mul_le_mul (by omega) l1
  have m2 : j.val * S2 ≤ 2 ^ 46 * 2 ^ 79 := Nat.mul_le_mul (by omega) l2
  rw [core.num.U128.wrapping_sub_val_eq, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq,
    core.num.U128.wrapping_mul_val_eq, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
    c t1 S1 (c1 ▸ ht1) l1, c t2 S2 (c2 ▸ ht2) l2, hbd, Nat.shiftRight_eq_div_pow,
    show UScalar.size .U128 = 2 ^ 128 by simp [U128.size, U128.numBits]] at ho'
  have eo : (UScalar.cast .U32 o).val = 0 ↔ i.val * S1 + j.val * S2 ≤ b1.val * dd.val := by
    rw [UScalar.cast_val_eq, ho', show 2 ^ UScalarTy.U32.numBits = 2 ^ 32 from rfl]
    generalize i.val * S1 = A at *; generalize j.val * S2 = B at *; generalize b1.val * dd.val = C at *
    omega
  rw [eo, show 1280 = 256 * 5 from rfl, show 1536 = 256 * 6 from rfl, c1, show 256 * 5 = 1280 from rfl, c2, hi, hj, hb1, hdd,
    ← Nat.cast_le (α := ℤ)]
  push_cast [Nat.cast_sub r0, Nat.cast_sub r0']
  rw [mul_assoc (ρ.nr : ℤ) (ρ.X1 - 1), pow_two]
end Refine.RimeEarned.Pieces.Check
