import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Sets
import Refine.AllLive.Proof.Steer
/-! # Steering, from the law of H alone -/
noncomputable section
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest least shiftOf Challenge)
open AllLive (Row Filter)
open Refine.Mldsa (Poly SignedPoly Red AllRed)

/-- The call of H in steering computes F. -/
def Hashes [all_live.Ext] (F : Bytes → Out) : Prop :=
  ∀ a b : Slice U8, hash.h a b ⦃ v => Rust.fixed 256 v.val = F (bytes a.val ++ bytes b.val) ⦄
theorem candidate_at [all_live.Ext] {F : Bytes → Out} (hH : Hashes F) (mu : Array U8 64#usize) (offset : U32)
    (w1 : alloc.vec.Vec Poly) {x : Vec 6 (ZMod 16)} (hw : Holds 6 w1.val x) :
    all_live.steer.candidate mu offset w1 ⦃ p => p.offset = offset ∧ p.w1 = w1 ∧
      bytes p.hash.val = take 48 (F (bytes mu.val ++ w1Encode x)) ∧ Red p.c ∧
      chal p.c = sampleInBall (F (take 48 (F (bytes mu.val ++ w1Encode x)))) ⦄ := by
  have eH : params.HASH.val = 48 := by unfold params.HASH; rfl
  have lw : w1.deref.val.length = 6 := by rw [deref_val, hw.1]
  have ep : packed 4 6 (word w1.val) = w1Encode x := (congrArg (bitPack 4) (funext hw.2)).trans (w1Encode_form x).symm
  unfold all_live.steer.candidate
  rw [K_val]
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  replace lz : z.val.length = 768 := by have : z.val.length = n.val := lz; omega
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine spec_bind (put_spec _ 4#u32 _ 0#usize (by decide) (by decide) (by rw [lw, deref_val]; exact hw.under)
    (by rw [lw]; exact lz.ge)) fun b hb => ?_
  have eb : bytes b.val = w1Encode x := by
    have := hb.1
    rw [lw, deref_val, show (4#u32).val = 4 from rfl, show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append,
      List.drop_of_length_le (by rw [packed_length, bytes_length]; exact lz.le), List.append_nil, ep] at this
    exact this
  simp only [Array.to_slice_mut]
  refine spec_bind (hH _ _) fun a ha => ?_
  rw [Array.val_to_slice, deref_val, show bytes (⟨b⟩ : alloc.vec.Vec U8).val = w1Encode x from eb] at ha
  step as ⟨u, u1, u2⟩
  step as ⟨v, ev⟩
  obtain ⟨h, eh, hh⟩ : ∃ h : Array U8 48#usize, h = (Array.repeat 48#usize 0#u8).from_slice v ∧ h.val = u.val :=
    ⟨_, rfl, by rw [ev]; exact Array.from_slice_val _ _ (by simpa [eH] using u2)⟩
  rw [← eh]
  have e1 : bytes h.val = take 48 (F (bytes mu.val ++ w1Encode x)) := by
    rw [hh, u1, take, ← ha, ofFn_fixed 256 _ a.property, eH, ← bytes_take, Array.val_to_slice]; rfl
  refine spec_bind (hH _ _) fun a' ha' => spec_bind (ball_spec a') fun c ⟨c1, c2⟩ => (spec_ok _).2 ⟨rfl, rfl, e1, c1, ?_⟩
  rw [c2, ha', Array.val_to_slice, e1]
  exact congrArg (fun y => sampleInBall (F y)) (List.append_nil _)
theorem steer_at [all_live.Ext] {F : Bytes → Out} (hH : Hashes F) (t : steer.Table) (hidden : U64) (mu : Array U8 64#usize)
    (w : Slice Poly) {r : Row} {A : Mat} {key : Vec 6 Fq} (ht : IsTable t A key) (hr : hidden.val = r.hid) (hh : r.hid < 2 ^ 15) (hl : w.val.length = 6)
    (hw : AllRed w.val 6) :
    steer.steer t hidden mu w ⦃ o => Option.Rel IsPick o (steerAt F r A key (bytes mu.val) (fqs 6 w.val)) ⦄ := by
  have hW : Holds 6 w.val (fqs 6 w.val) := holds_iff.2 ⟨hl, hw, rfl⟩
  generalize fqs 6 w.val = W at hW
  rw [← hr] at hh
  unfold steer.steer
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 15) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun wide ewide => ?_
  rw [if_neg (by clear * - hh ewide; scalar_tac)]
  refine spec_bind (vec_phases_spec w hW) fun ph hph => ?_
  have hph' : Phased ph.deref.val (phase W) := by rwa [deref_val]
  refine spec_bind (best_offset_spec t ht hidden hh _ hph') fun kappa hk => ?_
  have hκ := ((phases A W).best hidden.val).isLt
  refine spec_bind (UScalar.cast_inBounds_spec .Usize kappa (by clear * -; scalar_tac)) fun k ek => ?_
  refine spec_bind (cells_spec t ht _ hph' k _ (ek.trans hk)) ?_
  rintro ⟨w1, off⟩ ⟨⟨l1, l2⟩, h1, h2⟩
  replace h1 (p) : w6 w1.val p = (cellV (phases A W) ((phases A W).best hidden.val) p / 4096 : ℕ) := congrArg _ (h1 p)
  refine spec_bind (nearest_spec off.deref (by rwa [deref_val])) fun near hn => ?_
  refine spec_bind (U64.mul_spec (by clear * - hh; scalar_tac)) fun i1 e1 => ?_
  refine spec_bind (U64.div_spec _ (by decide)) fun i2 e2 => ?_
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 19) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun i3 e3 => ?_
  replace e1 : i1.val = hidden.val * 24 := e1
  replace e2 : i2.val = i1.val / 10 := e2
  refine spec_bind (U64.mul_spec (by clear * - hh e1 e2 e3; scalar_tac)) fun i4 e4 => spec_bind steer_q fun u hQ => ?_
  refine spec_bind (U64.div_spec _ (by rw [hQ]; decide)) fun i5 e5 => ?_
  rw [e4, e3, e2, e1, hQ] at e5
  refine spec_bind (UScalar.hcast_inBounds_spec .I32 i5 (by clear * - hh e5; scalar_tac)) fun reach hr' => ?_
  have top : reach.val < 2 ^ 14 := by omega
  rw [e5] at hr'
  have hC := cells_eq A hidden.val W _ _ h1 h2
  have hv (p) : cellV (phases A W) ((phases A W).best hidden.val) p < 65536 := ZMod.val_lt _
  rw [deref_val] at hn
  rw [steerAt, choose_score, ← hr]
  generalize cells A hidden.val W = C at hC ⊢
  refine spec_mono (steer_loop_spec t mu kappa w1 off near reach (fun m => filters (pickedAt F C (bytes mu.val) m).c)
    (fun m => hintScore hidden.val key (C.o m) (pickedAt F C (bytes mu.val) m).c)
    (fun m x => IsPick x (pickedAt F C (bytes mu.val) m)) fun mask m hm => ?_) ?_
  · refine spec_mono (flipped_spec w1.deref off.deref near mask (by rwa [deref_val]) (by rwa [deref_val]) _ m hn hm
      (fun p => by have := hv p; rw [deref_val, h1]; omega) fun p => by rw [deref_val, h2]; omega) ?_
    rintro ⟨w', o'⟩ ⟨⟨g0, g0'⟩, g1, g2⟩
    simp only [deref_val] at g1 g2
    have ew : Holds 6 w'.val (C.w1 m) := ⟨g0, fun i => by
      have r16 : 0 ≤ w6 w'.val i ∧ w6 w'.val i < 16 := by rw [g1]; omega
      have : ((w6 w'.val i : ℤ) : ZMod 16) = C.w1 m i := by
        rw [g1, hC]
        refine (ZMod.intCast_mod _ 16).trans ?_
        push_cast; exact add_eq_left.2 rfl
      have e := ZMod.val_intCast (n := 16) (w6 w'.val i)
      rw [this, Int.emod_eq_of_lt r16.1 (by exact r16.2)] at e
      exact Int.ofNat.inj e.symm⟩
    have eo : off6 o'.val = C.o m := by rw [hC]; exact funext g2
    refine spec_mono (candidate_at hH mu kappa w' ew) ?_
    rintro x ⟨x1, x2, x3, x4, x5⟩
    have one (k) : |chal x.c k| ≤ 1 := x5 ▸ Regularity.abs_sampleInBall_le _ k
    replace x3 : bytes x.hash.val = (pickedAt F C (bytes mu.val) m).ct := by rw [x3]; simp only [pickedAt]
    replace x5 : chal x.c = (pickedAt F C (bytes mu.val) m).c := by rw [x5]; simp only [pickedAt]
    refine ⟨⟨by rw [x1, hC]; exact hk, x2 ▸ ⟨g0, ew.under, ew.vi⟩, x3, x4, x5⟩,
      spec_mono (admissible_spec x.c x4 one) fun b hb => by rw [← x5, Bool.eq_iff_iff, hb, filters_iff],
      spec_mono (centred_chal x.c x4) fun a ha => ?_⟩
    have := hint_score_spec t.low.deref (key := key) (by rw [deref_val]; exact ht.rows.2) (by rw [deref_val]; exact ht.low) a ha one
      o'.deref (by rwa [deref_val]) reach (hidden := hidden.val) hr' top
    rwa [deref_val, eo, x5] at this
  · intro o h
    generalize least ((List.finRange 8).filter _) _ = L at h ⊢
    cases h with
    | none => exact .none
    | some g => exact .some g
end AllLive.Tie.Steer

namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open AllLive.Tie (fqs IsPick Picked)
open AllLive (Filter)
open Refine.Mldsa (Poly AllRed)

/-- A pick has a challenge of SampleInBall that passes the filter, and a hash of 48 bytes. -/
theorem steer_some {φ : Fns} {g : Group} {mu : Bytes} {w : Vec 6 Fq} {p : Picked} (h : g.steer φ mu w = some p) :
    (∃ o, p.c = sampleInBall o) ∧ Filter p.c ∧ p.ct.length = 48 :=
  have k := AllLive.Tie.steerAt_some h
  ⟨⟨_, k.2.2.1⟩, k.2.2.2, k.2.1⟩
theorem steer_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
    (mu : Array U8 64#usize) (w : Slice Poly) (hl : w.val.length = 6) (hw : AllRed w.val 6) :
    all_live.steer.steer x.steer x.row.hidden mu w ⦃ o => Option.Rel IsPick o (g.steer φ (bytes mu.val) (fqs 6 w.val)) ⦄ :=
  AllLive.Tie.Steer.steer_at hX.steering x.steer x.row.hidden mu w (r := { AllLive.stock3of5 with hid := g.ρ.hid })
    hg.steer hg.row.session.2.2.1 ((tame hg.row.listed).session.2.2.2.2.1.trans (by decide)) hl hw
end Refine.RimeWider
