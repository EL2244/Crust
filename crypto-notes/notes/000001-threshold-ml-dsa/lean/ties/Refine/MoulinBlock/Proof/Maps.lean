import Refine.MoulinBlock.Proof.MapsBack
import Refine.MoulinBlock.Proof.MapsMixer
import Refine.MoulinBlock.Proof.MapsLinear
import Refine.MoulinLines.Proof.Mixer
import Refine.MoulinLines.Proof.Layout
import Refine.MoulinLines.Proof.Factors
import Refine.MoulinUnaided.Proof.ToolsToss
import Refine.MoulinUnaided.Proof.CoreStream
/-! # src/maps.rs -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset MoulinTracked.Lines Refine.Moulin Refine.MoulinLines moulin_block
open _root_.Moulin (P Fp sign)
open Refine.MoulinUnaided.Wire (calls coinOf Wide)
open _root_.Block.Joined
open _root_.Block.Joined.Layout (signsOf signAt)

namespace Maps
/-! ## The readings of the two statements -/
theorem sizes : directions p18 = 18 ∧ pointCount p18 = 3613153 ∧ outerAt p18 = 4953953 ∧ rowBytes p18 = 25 ∧
    directionBytes p18 = 468025 ∧ publicBytes p18 = 8424450 := by decide +kernel
/-- Bytes that hold the streams s one after the other give the signs of s. -/
theorem public_eq {y : Common.Bytes} {s : _root_.MoulinBlock.Engine.Signs}
    (h : ∀ a j, y.getD (468025 * a.val + j.val) 0 = s a j) : publicOf p18 y = signsOf s := by
  funext l k
  have hm : listed p18 l < 18 * 193 ^ 2 := sizes.1 ▸ good18.listed_lt l
  have hk : k.val < 97 := k.isLt
  have at' : signAt l k = (.ofNat _ (listed p18 l / 193 ^ 2),
    .ofNat _ (25 * (193 * k + listed p18 l % 193 ^ 2 / 193) + listed p18 l % 193 ^ 2 % 193 / 8),
    .ofNat _ (listed p18 l % 193 ^ 2 % 193)) := rfl
  have no : bitNo p18 l k = 8 * (468025 * (listed p18 l / 193 ^ 2) + 25 * (193 * k + listed p18 l % 193 ^ 2 / 193)) +
    listed p18 l % 193 ^ 2 % 193 := by rw [bitNo, rowAt, sizes.2.2.2.1, sizes.2.2.2.2.1]
  rw [publicOf, bitOf, signsOf, ← h, at', no]
  generalize listed p18 l = m at hm
  have ha : m / 193 ^ 2 < 18 := by omega
  have hb : m % 193 ^ 2 / 193 < 193 := by omega
  have hc : m % 193 ^ 2 % 193 < 193 := by omega
  generalize m / 193 ^ 2 = a, m % 193 ^ 2 / 193 = b, m % 193 ^ 2 % 193 = c at ha hb hc
  simp only [Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 25 * (193 * k.val + b) + c / 8 < 468025 by omega)]
  have e (i i' j j' : ℕ) (h : i = i') (h' : j = j') : (y.getD i 0).val.testBit j = (y.getD i' 0).val.testBit j' := by rw [h, h']
  exact congrArg not (e _ _ _ _ (by omega) (by omega))
variable {A : p18.Public} {e : Fin 4953953 → Fp} {v : ℕ → Fp} (hv : ∀ j : Fin 4953953, v j = e j)
include hv
theorem at_eq {j : ℕ} (hj : j < 4953953) : v j = e (.ofNat _ j) := by rw [← hv, Fin.val_ofNat, Nat.mod_eq_of_lt hj]
theorem read_eq (l : p18.Line) (k : Fin 97) : MoulinLines.read p18 A v l k = Box.read A (onPoint e) l k := by
  rw [MoulinLines.read, Box.read, onPoint, smul_eq_mul, at_eq hv ((points_apart.2 _).trans (by rw [sizes.2.1]; decide))]
  congr 3
  show (193 * _ + _) * 193 + _ = _
  ring
theorem short_eq (l : p18.Line) : short p18 A v l = Box.short A (onPoint e) (onOwn e) l := by
  have : l.val < 670400 := l.isLt
  rw [short, Box.short, onOwn, smul_eq_mul, smul_eq_mul, sizes.2.1, at_eq hv (by omega)]
  simp only [read_eq hv]
  rfl
theorem long_eq (l : p18.Line) : long p18 A v l = Box.long A (onPoint e) (onOwn e) l := by
  have : l.val < 670400 := l.isLt
  rw [long, Box.long, onOwn, smul_eq_mul, sizes.2.1, at_eq hv (show 3613153 + 670400 + l.val < _ by omega)]
  simp only [read_eq hv, smul_eq_mul]
  rfl
omit hv

/-! ## The sums -/
open maps.Lines.Insts.Moulin_mpcProgramOutsideLinear in
theorem computes_sums [moulin_unaided.Ext] (y : alloc.vec.Vec U8) (hy : y.val.length = publicBytes p18) :
    Computes maps.Lines.Insts.Moulin_mpcProgramOutsideLinear ⟨moulin_lines.profile.D18, y⟩ (sums (publicOf p18 (bytes y.val))) := by
  refine ⟨fun x e hx => ?_, fun out w hw => ?_⟩
  · show apply _ x ⦃ _ ⦄
    unfold apply
    refine spec_bind ((factors layout18 good18 y.deref x).1 (by simpa using hy) (sizes.2.2.1.trans hx.length.symm).le
      (fps_reduced (below_fps hx))) fun ⟨s, t⟩ ⟨hs, ht⟩ => ?_
    have big := usize_big
    have ls : s.val.length = 670400 := hs.length
    have lt : t.val.length = 670400 := ht.length
    simp only [secret_deref, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (MoulinUnaided.secret_extend _ (fun _ => rfl) s (alloc.vec.Vec.deref t) (by rw [deref_val]; omega)) fun r hr => ?_
    rw [deref_val, funext (short_eq (below_vals hx))] at hs
    rw [deref_val, funext (long_eq (below_vals hx))] at ht
    rw [Below, hr, deref_val, nats_append, List.ofFn_add]
    exact congrArg₂ _ (hs.trans (congrArg List.ofFn (funext fun l => congrArg ZMod.val (sums_left _ e l).symm)))
      (ht.trans (congrArg List.ofFn (funext fun l => congrArg ZMod.val (sums_right _ e l).symm)))
  · refine spec_mono (transpose_spec layout18 good18 y out (below_fps hw) hy (by rw [sizes.2.1]; norm_num)) fun r ⟨t, ht, sum⟩ => ?_
    rw [sizes.2.2.1] at ht sum
    refine ⟨_, fps_below ht, fun e => ?_⟩
    have hv (j : Fin 4953953) : (fun j => if h : j < 4953953 then e ⟨j, h⟩ else 0) j.val = e j := dif_pos j.isLt
    have := sum fun j => if h : j < 4953953 then e ⟨j, h⟩ else 0
    rw [sum_range, funext (short_eq hv), funext (long_eq hv)] at this
    rw [Fin.sum_univ_add]
    refine (sum_congr rfl fun j _ => congrArg _ (hv j)).symm.trans (this.trans (congrArg₂ _ ?_ ?_))
    · exact sum_congr rfl fun l _ => congrArg₂ _ (dif_pos (Fin.castAdd 670400 l).isLt) (sums_left _ e l).symm
    · exact sum_congr rfl fun l _ => congrArg₂ _ (dif_pos (Fin.natAdd 670400 l).isLt) (sums_right _ e l).symm

variable [X : moulin_unaided.Ext]
theorem streams_spec (toss) (n size : Usize) (hn : n.val = 18) (hs : size.val = 468025) (v : alloc.vec.Vec U8)
    (hv : v.val.length = 8424450) : maps.Lines.new_loop ⟨0#usize, n⟩ toss size v ⦃ r => r.val.length = 8424450 ∧
      ∀ a < 18, ∀ j < 468025, byte r.val[468025 * a + j]! = (coinOf toss).stream calls (64 + a) 0 j ⦄ := by
  have big := usize_big
  have first : maps.FIRST_STREAM.val = 64 := by unfold maps.FIRST_STREAM; rfl
  unfold maps.Lines.new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 8424450 ∧
    ∀ a < k, ∀ j < 468025, byte r.val[468025 * a + j]! = (coinOf toss).stream calls (64 + a) 0 j) _ _ _ _ (by simp) ⟨hv, nofun⟩ ?_ ?_
  · rintro a it it' r ha en ⟨len, hr⟩
    unfold maps.Lines.new_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [MoulinUnaided.Wire.coin_stream toss ⟨by omega, by simp⟩, bind_tc_ok]
    have m1 : size.val * a.val = 468025 * a.val := by rw [hs]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have m3 : size.val * i2.val = 468025 * a.val + 468025 := by rw [hs, h2]; rfl
    step as ⟨i3, h3⟩
    step as ⟨s, back, e1, e2, e3⟩
    have ls : s.val.length = 468025 := by have : s.val.length = _ := e2; omega
    refine spec_bind (MoulinUnaided.fill_yields (MoulinUnaided.yields_opened _ (by decide) _) s) fun ⟨_, t⟩ ⟨ht, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lt : t.val.length = 468025 := by simpa [moulin_core.Xof.first, ls] using congrArg List.length ht
    have set : (back t).val = r.val.setSlice! i1.val t.val := by rw [e3]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
    rw [set]
    refine ⟨by simp [len], fun b hb j hj => ?_⟩
    by_cases c : b < a.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]; exact hr b c j hj
    · obtain rfl : b = a.val := by omega
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show 468025 * a.val + j - i1.val = j by omega,
        getElem!_pos t.val j (by omega)]
      have := List.getElem_of_eq ht (i := j) (by simp; omega)
      simpa [bytes, moulin_core.Xof.first, hi, first] using this
  · rintro it it' r en h
    unfold maps.Lines.new_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
end Maps

open Maps
theorem sums_hold [moulin_unaided.Ext] : Sums := fun toss => by
  obtain ⟨-, -, hd, -, -, -, -, -, -, size, all⟩ := layout18.sized
  unfold maps.Lines.new
  step with size as ⟨n, hn⟩
  step with all as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 m rfl as ⟨v, _, hv⟩
  refine spec_bind (streams_spec toss _ n (hd.trans sizes.1) (hn.trans sizes.2.2.2.2.1) v (hv.trans (hm.trans sizes.2.2.2.2.2)))
    fun y ⟨ly, hy⟩ => (spec_ok _).2 ?_
  rw [← public_eq (y := bytes y.val) fun a j => ?_]
  · exact computes_sums y (ly.trans sizes.2.2.2.2.2.symm)
  · have lt : 468025 * a.val + j.val < y.val.length := by omega
    rw [signsIn, ← hy a a.isLt j j.isLt, getElem!_pos y.val _ lt]
    exact Fin.ext (bytes_getD lt)
theorem mixes_hold : Mixes := fun w => by
  have h64 : Words64 := by
    rcases System.Platform.numBits_eq with h | h
    · exact absurd w (by simp [Wide, Usize.max, Usize.numBits, UScalarTy.numBits, h])
    · exact h
  have count := layout18.sized.lines
  have kept := Fits.coordinates_spec fits18 good18
  unfold maps.Mixer.new
  step with count as ⟨n, hn⟩
  refine spec_bind ((mixer h64).made p18 n hn good18.order.1 good18.order.2.1 (by decide)).1 fun U hU => ?_
  step with count as ⟨n', hn'⟩
  step with kept as ⟨c, hc⟩
  exact ⟨fun x e hx => mixer_apply (M := p18) (m := ⟨U, n', c⟩) hU hc (by decide) x e hx,
    fun y v hy => mixer_transpose (M := p18) (m := ⟨U, n', c⟩) hU hn' hc (by decide) (by decide) (by decide) y v hy⟩
end Refine.MoulinBlock
