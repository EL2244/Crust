import Refine.SeedEngineFirm.Proof.Dispute.Rings.Eight
/-! # Coordinates and calls on points of bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
namespace Two
variable {m : ℕ}
theorem narrowK : ¬ (deadK m).Wide := (by decide : ¬ 0 = 3)
theorem ofK_congr (l l' : List ℕ) (h : ∀ c < (deadK m).parts, l[c]! = l'[c]!) : (deadK m).ofCoords l = (deadK m).ofCoords l' :=
  congrArg (inE m) (h 0 one_pos)
theorem ptK {a y} : (deadK m).IsPt a y ↔ wd a 0 < 2 ^ m ∧ (∀ c, 1 ≤ c → wd a c = 0) ∧ inE m (wd a 0) = y := by
  rw [pt_iff (show 1 ≤ 8 by omega) ofK_congr]
  exact and_congr_left fun _ => ⟨fun h => h 0 one_pos, fun h c hc => by obtain rfl : c = 0 := Nat.lt_one_iff.1 hc; exact h⟩
theorem looseK {a y} : Loose (deadK m) a y ↔ (deadK m).IsPt a y := by rw [Loose, if_neg narrowK]
theorem nearK {a y} : Near (deadK m) a y ↔ (deadK m).IsPt a y := ⟨fun h => looseK.1 h.1, fun h => ⟨looseK.2 h, (ptK.1 h).2.1⟩⟩
theorem smallK (a : ℕ) : small (deadK m) a = inE m a := rfl
theorem pt_bits {x : U32} {y} (h : x.val < 2 ^ m) (e : inE m x.val = y) : field.pt x ⦃ r => (deadK m).IsPt r y ⦄ :=
  spec_mono (pt_words x) fun r hr => ptK.2 ⟨by rwa [hr], fun c hc => by rw [hr, if_neg (by omega)], by rwa [hr]⟩
theorem pt_byte {x : U8} {y} (h : IsE m x y) : field.pt (UScalar.cast .U32 x) ⦃ r => (deadK m).IsPt r y ⦄ :=
  pt_bits (by simpa using h.1) (by simpa using h.2)
variable (hm : Degree m)
include hm
theorem top_le : 2 ^ m ≤ 256 := Nat.pow_le_pow_right two_pos hm.bounds.2.1
theorem coordsK (l y) (h : (deadK m).Coords l y) : (deadK m).coords y = l := by
  refine coords_of (fun l l' y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => ?_) l y h
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 k1
  rw [inE_inj hm (h2 a (by simp)) (k2 b (by simp)) (h3.trans k3.symm)]
theorem low32 {a y} (h : (deadK m).IsPt a y) : (UScalar.cast .U32 a.val[0]!).val = wd a 0 := by
  have := (ptK.1 h).1; have := top_le hm
  rw [UScalar.cast_val_eq, ← Gr.nats_at]; exact Nat.mod_eq_of_lt (by show wd a 0 < 2 ^ 32; omega)
theorem low8 {a y} (h : (deadK m).IsPt a y) : IsE m (UScalar.cast .U8 (UScalar.cast .U32 a.val[0]!)) y := by
  have := (ptK.1 h).1; have := top_le hm
  have e : (UScalar.cast .U8 (UScalar.cast .U32 a.val[0]!)).val = wd a 0 := by
    rw [UScalar.cast_val_eq, low32 hm h]; exact Nat.mod_eq_of_lt (by show wd a 0 < 2 ^ 8; omega)
  exact ⟨e ▸ (ptK.1 h).1, e ▸ (ptK.1 h).2.2⟩

variable {b : field.Base} (hb : b.«class» = .Bits)
include hb
theorem subK {a a' x y} (h : (deadK m).IsPt a x) (h' : (deadK m).IsPt a' y) : field.Base.sub b a a' ⦃ r => (deadK m).IsPt r (x - y) ⦄ := by
  unfold field.Base.sub
  simp only [Gr.aget a 0#usize (by simp), Gr.aget a' 0#usize (by simp), lift, bind_tc_ok, hb]
  have e := low32 hm h; have e' := low32 hm h'
  refine pt_bits ?_ ?_ <;> rw [UScalar.val_xor] <;> erw [e, e']
  · exact Nat.xor_lt_two_pow (ptK.1 h).1 (ptK.1 h').1
  · rw [Rings.inE_xor, (ptK.1 h).2.2, (ptK.1 h').2.2, CharTwo.sub_eq_add]
theorem mulK (he : IsSmall b.e m) {a a' x y} (h : (deadK m).IsPt a x) (h' : (deadK m).IsPt a' y) :
    field.Base.mul b a a' ⦃ r => (deadK m).IsPt r (x * y) ⦄ := by
  unfold field.Base.mul
  simp only [Gr.aget a 0#usize (by simp), Gr.aget a' 0#usize (by simp), lift, bind_tc_ok, hb]
  exact spec_bind (mulE_spec _ _ _ he (low8 hm h) (low8 hm h')) fun _ => pt_byte
theorem inverseK (he : IsSmall b.e m) {a x} (h : (deadK m).IsPt a x) : field.Base.inverse b a ⦃ r => (deadK m).IsPt r (Ring.inverse x) ⦄ := by
  unfold field.Base.inverse
  simp only [Gr.aget a 0#usize (by simp), lift, bind_tc_ok, hb]
  exact spec_bind (inverseE_spec _ _ he (low8 hm h)) fun _ => pt_byte
theorem holderK (j : Usize) (hj : j.val + 1 < 2 ^ m) : field.Base.holder b j ⦃ r => (deadK m).IsPt r (pointE m j.val) ⦄ := by
  unfold field.Base.holder
  simp only [not_wide hb, bind_tc_ok, Bool.false_eq_true, if_false, lift]
  have := top_le hm
  have e : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  step as ⟨i, hi⟩
  exact pt_bits (by rw [hi, e]; exact hj) (by rw [hi, e]; rfl)
theorem powerK (k : Usize) (hk : k.val < m) : field.Base.power b k ⦃ r => (deadK m).IsPt r (zeta m ^ k.val) ⦄ := by
  unfold field.Base.power
  simp only [not_wide hb, bind_tc_ok, Bool.false_eq_true, if_false]
  have m8 := hm.bounds.2.1
  have := top_le hm
  step as ⟨i, hi⟩
  have lt : 2 ^ k.val < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hk
  have e : i.val = 1 * 2 ^ k.val := by
    rw [hi, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  exact pt_bits (by omega) (by rw [e, inE, digits_shift, digits_one, one_mul])
theorem laneK {planes d v} (count i : Usize) (hp : planes = 1 ∨ planes = m) (hv : IsVec m planes .Bit count.val d v) (t : v.There)
    (hi : i.val < count.val) : field.Base.lane b d count i ⦃ r => (deadK m).IsPt r (v.ks.getD i.val 0) ⦄ := by
  obtain ⟨ll, -, ex⟩ := hv.wordsOf t
  have pm : planes ≤ m := by have := hm.bounds; omega
  have m8 := hm.bounds.2.1
  have ne : core.cmp.PartialEq.ne.trait_default firm.pads.Class.Insts.CoreCmpPartialEqClass b.«class» .Bits = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hb, firm.pads.Class.Insts.CoreCmpPartialEqClass.eq]
  unfold field.Base.lane field.Base.lane_loop1
  simp only [not_wide hb, ne, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (words_spec _) fun s es => spec_bind (core.num.Usize.div_ceil_spec _ 64#usize (by simp)) fun w ew => ?_
  have ew : w.val = (count.val + 63) / 64 := ew
  rw [← es, ← ew] at ll ex
  step as ⟨n, en⟩
  have en : n.val = planes := by rw [en]; simp [ll, Nat.mul_div_cancel _ (show 0 < w.val by omega)]
  refine index_loop _ (fun k (r : Array U64 8#usize) => wd r 0 < 2 ^ k ∧ (∀ c, 1 ≤ c → wd r c = 0) ∧ inE m (wd r 0) =
    ∑ c ∈ range k, bitK (bit s.val (64 * (c * w.val) + i.val)) * zeta m ^ c) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp only [wd, Gr.nats_at, Gr.repeat_zero]; simp [inE]
  · rintro c it it' x hc e ⟨h1, h2, h3⟩
    simp only [field.Base.lane_loop1.body, e, bind_tc_ok]
    have b1 : (c.val + 1) * w.val ≤ s.val.length := by rw [ll]; exact Nat.mul_le_mul_right _ (by omega)
    have := s.property
    rw [Nat.add_mul] at b1
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨y, ey⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    simp only [lift, bind_tc_ok]
    have e7 : (i6 &&& 1#u64).val = (bit s.val (64 * (c.val * w.val) + i.val)).toNat := by
      rw [UScalar.val_and, e6, bit_eq, show (64 * (c.val * w.val) + i.val) / 64 = i3.val by omega,
        show (64 * (c.val * w.val) + i.val) % 64 = i5.val by omega, getElem!_pos s.val _ (by omega), ← ey]
      exact Gr.bit_val _ _
    step as ⟨i8, e8⟩
    have lt : (bit s.val (64 * (c.val * w.val) + i.val)).toNat ≤ 1 := Bool.toNat_le _
    have p8 : 2 ^ c.val ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos (by omega)
    have lt' := Nat.mul_le_mul_left (2 ^ c.val) lt
    have e8 : i8.val = 2 ^ c.val * (bit s.val (64 * (c.val * w.val) + i.val)).toNat := by
      rw [e8, e7, Nat.shiftLeft_eq, mul_comm]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    refine spec_bind (wd_at x 0#usize (by simp)) fun u eu => ?_
    step as ⟨z, ez⟩
    have e0 : wd z 0 = wd x 0 + 2 ^ c.val * (bit s.val (64 * (c.val * w.val) + i.val)).toNat := by
      have : wd z 0 = (u ||| i8).val := by rw [wd, Gr.nats_at, ez]; simp
      rw [this, UScalar.val_or, show u.val = wd x 0 from eu, e8, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h1, add_comm]
    refine ⟨_, rfl, by rw [e0, pow_succ]; omega, fun k hk => ?_, ?_⟩
    · rw [← h2 k hk, wd, wd, Gr.nats_at, Gr.nats_at, ez]; simp [List.getElem?_set_ne (show 0 ≠ k by omega)]
    · rw [e0, inE, digits_add _ h1, sum_range_succ, ← h3, inE, mul_comm, bitK]
      cases bit s.val (64 * (c.val * w.val) + i.val) <;> simp
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [field.Base.lane_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ptK.2 ⟨h1.trans_le (Nat.pow_le_pow_right two_pos (by omega)), h2, ?_⟩⟩
    rw [h3, ex, getD_range_map, if_pos hi, en]
end Two

end Refine.SeedEngineFirm.Dispute
