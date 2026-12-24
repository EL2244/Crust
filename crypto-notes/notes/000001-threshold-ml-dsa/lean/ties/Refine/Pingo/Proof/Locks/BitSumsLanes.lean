import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Seeds
/-! # One batch adds its bits to the lanes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Bs
open Finset Sd

/-- Lane l of word a, and entry i of row k. -/
def lv (v : List Lanes) (a l : ℕ) : ℕ := ((v[a]!).val[l]!).val
def cell (v : List (Std.Array U16 13#usize)) (k i : ℕ) : ℕ := ((v[k]!).val[i]!).val
/-- A bit that counts if its lane is in use. -/
def counts (b : seeds.Batch) (l : ℕ) (x : Bool) : ℕ := if live b l = -1 then x.toNat else 0
theorem counts_le (b l x) : counts b l x ≤ 1 := by unfold counts; split <;> simp [Bool.toNat_le]
theorem size64' : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem score_bits : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]

theorem lanes_add {s} (bs : alloc.vec.Vec seeds.Batch) (b : Usize) (hb : b.val < bs.val.length) (fb : Fine s bs.val[b.val]) (bits : Lanes)
    (i : Usize) (hi : i.val < 64) (z : Lanes) (hz : ∀ l < 4, (z.val[l]!).val < 2 ^ 63) :
    seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ bs b bits i z ⦃ r => ∀ l < 4,
      (r.val[l]!).val = (z.val[l]!).val + counts bs.val[b.val] l ((bits.val[l]!).val.testBit i.val) ⦄ := by
  unfold seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0
  have e4 := lanes_val
  refine spec_mono (fill_loop _ (fun l v => v.val = (z.val[l]!).val + counts bs.val[b.val] l ((bits.val[l]!).val.testBit i.val)) _ _ _
    (by simp) (by simp [e4]) ?_ ?_) fun r hr l hl => hr.1 l (by simp) (by omega)
  · intro l it it' y _ hl e _ hy
    rw [e4] at hl
    simp only [seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd, _⟩
    step as ⟨b1, hb1⟩
    step as ⟨m, hm⟩
    simp only [lift, bind_tc_ok]
    step as ⟨y', hy'⟩
    refine ⟨_, ?_, by rw [hy']⟩
    have va : a = z.val[l.val]! := by rw [ha, unbang, hy _ (.inr le_rfl)]
    have vm : m.val = live bs.val[b.val] l.val := by rw [hm, unbang, hb1]; rfl
    have bz := hz _ hl
    have key : ((d &&& IScalar.hcast .U64 m) &&& 1#u64).val = counts bs.val[b.val] l.val ((bits.val[l.val]!).val.testBit i.val) := by
      rw [UScalar.val_and, UScalar.val_and, IScalar.hcast_val_eq, vm, counts, hd, hc, unbang]
      have bc : (bits.val[l.val]!).val >>> i.val < 2 ^ 64 := lt_of_le_of_lt (Nat.shiftRight_le _ _) (bits.val[l.val]!).hBounds
      rcases (fb l.val hl).2 with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
      · rw [if_pos rfl, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]
        show (_ &&& (2 ^ 64 - 1)) &&& (2 ^ 1 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bc]
      · simp
    have := counts_le bs.val[b.val] l.val ((bits.val[l.val]!).val.testBit i.val)
    rw [core.num.U64.wrapping_add_val_eq, key, va, size64']
    exact Nat.mod_eq_of_lt (by omega)
  · intro it it' y e
    simp [seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0.body, e]

theorem row_add {s} (bs : alloc.vec.Vec seeds.Batch) (b : Usize) (hb : b.val < bs.val.length) (fb : Fine s bs.val[b.val]) (bits : Lanes)
    (k : Usize) (v : alloc.vec.Vec Lanes) (hk : 13 * k.val + 13 ≤ v.val.length) (hv : ∀ a, 13 * k.val ≤ a → ∀ l < 4, lv v.val a l < 2 ^ 63) :
    seeds.Seeds.bit_sums_loop0_loop0_loop0 ⟨0#usize, params.SCORE_BITS⟩ bs v b k bits ⦃ r => r.val.length = v.val.length ∧ ∀ a, ∀ l < 4,
      lv r.val a l = lv v.val a l + if 13 * k.val ≤ a ∧ a < 13 * k.val + 13 then
        counts bs.val[b.val] l ((bits.val[l]!).val.testBit (a - 13 * k.val)) else 0 ⦄ := by
  unfold seeds.Seeds.bit_sums_loop0_loop0_loop0
  have e13 := score_bits
  have top := v.property
  refine index_loop _ (fun i (y : alloc.vec.Vec Lanes) => y.val.length = v.val.length ∧ ∀ a, ∀ l < 4, lv y.val a l = lv v.val a l +
    if 13 * k.val ≤ a ∧ a < 13 * k.val + i then counts bs.val[b.val] l ((bits.val[l]!).val.testBit (a - 13 * k.val)) else 0) _ _ _ _
    (by simp) ⟨rfl, fun a l _ => by rw [if_neg (by simp)]; rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    rw [e13] at hi
    simp only [seeds.Seeds.bit_sums_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have vq : q.val = 13 * k.val + i.val := by rw [hq, hp, e13]
    step as ⟨z, back, hz, hback⟩
    have ez : ∀ l < 4, (z.val[l]!).val = lv v.val q.val l := fun l hl => by
      have := h2 q.val l hl
      rw [if_neg (by omega)] at this
      rw [hz, unbang]; exact this
    step with lanes_add bs b hb fb bits i (by omega) z (fun l hl => by rw [ez l hl]; exact hv _ (by omega) l hl) as ⟨z', hz'⟩
    refine ⟨_, rfl, by simp [hback, h1], fun a l hl => ?_⟩
    rw [hback, lv, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega)]
    by_cases c : a = q.val
    · rw [if_pos c, hz' l hl, ez l hl, if_pos (by omega), c, vq, Nat.add_sub_cancel_left]
    · rw [if_neg c, ← lv, h2 a l hl]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' y e h
    simp only [seeds.Seeds.bit_sums_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e13 ▸ h⟩

/-- The place in a stream of the bit that word a counts. -/
def spot (active slot a : ℕ) : ℕ := 16 * (a / 13 * active + slot) + a % 13

theorem batch_add {s} (hw : Words64) (bs : alloc.vec.Vec seeds.Batch) (b : Usize) (hb : b.val < bs.val.length) (fb : Fine s bs.val[b.val])
    (active slot n : Usize) (hs : slot.val < active.val) (ha : active.val ≤ 17) (hn : n.val ≤ 2 ^ 16) (room : seeds.Room) {st c}
    (hr : Bits room.words.val st c) (hc : c < room.words.length) (hc' : active.val * n.val ≤ 4 * c) (v : alloc.vec.Vec Lanes)
    (hl : v.val.length = 13 * n.val) (hv : ∀ a, ∀ l < 4, lv v.val a l < 2 ^ 63) :
    seeds.Seeds.bit_sums_loop0_loop0 ⟨0#usize, n⟩ active slot bs room v b ⦃ r y => r = room ∧ y.val.length = v.val.length ∧ ∀ a, ∀ l < 4,
      lv y.val a l = lv v.val a l + if a < 13 * n.val then counts bs.val[b.val] l (st l (spot active.val slot.val a)) else 0 ⦄ := by
  unfold seeds.Seeds.bit_sums_loop0_loop0
  have mx := hw.max
  refine index_loop _ (fun k (y : alloc.vec.Vec Lanes) => y.val.length = v.val.length ∧ ∀ a, ∀ l < 4, lv y.val a l = lv v.val a l +
    if a < 13 * k then counts bs.val[b.val] l (st l (spot active.val slot.val a)) else 0) _ _ _ _
    (by simp) ⟨rfl, fun a l _ => by simp⟩ ?_ ?_
  · rintro k it it' y hk e ⟨h1, h2⟩
    simp only [seeds.Seeds.bit_sums_loop0_loop0.body, e, bind_tc_ok]
    have b1 : k.val * active.val + slot.val + 1 ≤ active.val * n.val := by nlinarith
    have b2 : active.val * n.val ≤ 17 * 2 ^ 16 := Nat.mul_le_mul ha hn
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    step as ⟨w, hw'⟩
    have vw : w.val = 13 := by rw [hw']; simp [params.SCORE_BITS]
    step with take_spec hw (alloc.vec.Vec.deref room.words) (st := st) (c := c) (by simpa using hr) o w (by omega) (by omega) (by omega)
      (by simpa using hc) as ⟨bits, hbits⟩
    step with row_add bs b hb fb bits k y (by omega) (fun a h l hl => by
      rw [h2 a l hl, if_neg (by omega)]; exact hv a l hl) as ⟨y', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun a l hl => ?_⟩
    rw [g2 a l hl, h2 a l hl]
    by_cases c1 : a < 13 * k.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega)]; rfl
    · by_cases c2 : a < 13 * k.val + 13
      · rw [if_neg c1, if_pos (by omega), if_pos (by omega), hbits l hl, num_testBit, vw, decide_eq_true (by omega), Bool.true_and, spot,
          show a / 13 = k.val by omega, show a % 13 = a - 13 * k.val by omega, ho, hq, hp]; rfl
      · rw [if_neg c1, if_neg (by omega), if_neg (by omega)]
  · rintro it it' y e h
    simp only [seeds.Seeds.bit_sums_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

end Bs

end Refine.Pingo
