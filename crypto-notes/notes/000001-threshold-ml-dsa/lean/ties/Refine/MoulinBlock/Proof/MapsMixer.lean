import Refine.MoulinBlock.Proof.MapsSpread
import Refine.MoulinBlock.Proof.MapsPure
import Refine.MoulinLines.Proof.Nonce
/-! # The mixer at the places that a block keeps, and its transpose -/
noncomputable section
namespace Refine.MoulinBlock.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin Refine.MoulinLines
open moulin_block moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear
open _root_.Moulin (P Fp sign)

variable {M : Profile} {m : maps.Mixer} {n : ℕ} (hU : MoulinLines.Mixes M m.paley) (hl : m.lines.val = M.lines)
  (hc : m.coordinates.val = n) (hn : n ≤ M.lines)
include hU hc hn in
theorem mixer_apply (x : Slice U64) (e : M.Line → Fp) (hx : Below P x.val e) :
    apply m x ⦃ r => Below P (held r) fun i : Fin n => ∑ l, M.mixer (i.castLE hn) l * e l ⦄ := by
  unfold apply
  step with hU.2 x hx.length (fps_reduced (below_fps hx)) as ⟨s, hs⟩
  have ls := hs.length
  simp only [secret_deref, secret_new, bind_tc_ok]
  rw [held_eq] at hs ls
  step as ⟨s1, h1, h2⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s1 fun _ _ => rfl) fun v hv => (spec_ok _).2 ?_
  have := fps_below (fps_slice (below_fps hs) (a := 0) (b := n) hn)
  rw [held_eq, show v.val = s1.val by rw [hv]; rfl, h1, hc]
  refine (show _ = _ from this).trans (congrArg List.ofFn (funext fun i => congrArg ZMod.val ?_))
  simp only [zero_add, dif_pos (i.isLt.trans_le hn), below_vals hx]
  rfl

theorem twice_spec (all mixed : alloc.vec.Vec U64) (k : Usize) {f g : ℕ → Fp} (ha : Fps all.val k.val f) (hm : Fps mixed.val k.val g) :
    transpose_loop ⟨0#usize, k⟩ all mixed ⦃ r => Fps r.val k.val fun i => f i + f i - g i ⦄ := by
  have lm := hm.1
  unfold transpose_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U64) => Fps s.val k.val fun j => if j < i then f j + f j - g j else f j) _ _ _ _
    (by simp) (ha.congr fun _ _ => by simp) (fun i it it' s hi en hs => ?_) fun it it' s en hs => ?_
  · have ls := hs.1
    unfold transpose_loop.body
    simp only [en, bind_tc_ok, secret_deref]
    step as ⟨a, ea⟩
    have fa : Fp1 a (f i.val) := by simpa [ea] using hs.get (i := i.val) (by omega)
    step as ⟨a', ea'⟩
    step with Circ.add_spec _ _ _ _ fa (ea' ▸ ea ▸ fa : Fp1 a' (f i.val)) as ⟨b, hb⟩
    step as ⟨c, ec⟩
    step with Circ.sub_spec _ _ _ _ hb (ec ▸ hm.get _ : Fp1 c (g i.val)) as ⟨d, hd⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hs.set i.val hd).congr fun j _ => ?_
    by_cases e : j = i.val
    · simp [e]
    · simp only [if_neg e, show j < i.val + 1 ↔ j < i.val by omega]
  · unfold transpose_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.congr fun i hi => if_pos hi⟩

include hU hl hc hn in
theorem mixer_transpose (h : 4 ≤ M.lines) (h4 : M.lines % 4 = 0) (y : Slice U64) (w : Fin n → Fp) (hy : Below P y.val w) :
    transpose m y ⦃ r => ∃ t : M.Line → Fp, Below P r.val t ∧
      ∀ e : M.Line → Fp, ∑ j, t j * e j = ∑ i, w i * ∑ l, M.mixer (i.castLE hn) l * e l ⦄ := by
  have ly := hy.length
  unfold transpose
  step with zeros_spec as ⟨z, hz⟩
  have lz := hz.1
  step as ⟨s, back, s1, s2, s3⟩
  step as ⟨s', es⟩
  have fa : Fps (back s').val M.lines fun i => if hi : i < n then w ⟨i, hi⟩ else 0 := by
    have : (back s').val = z.val.setSlice! 0 y.val := by rw [s3, es]
    rw [this]
    exact (fps_setSlice (hl ▸ hz) (below_fps hy) (by omega)).congr fun i _ => by by_cases c : i < n <;> simp [c]
  step with hU.2 (back s').deref (by simpa using fa.1) (by simpa using fps_reduced fa) as ⟨u, hu⟩
  have twice := fun a b => twice_spec (back s') u m.lines (f := a) (g := b)
  rw [hl] at twice
  refine spec_mono (twice _ _ fa (below_fps hu)) fun r hr => ⟨_, fps_below hr, fun e => ?_⟩
  have := mixer_adjoint h h4 (fun l => if hi : l.val < n then w ⟨l, hi⟩ else 0) e
  simp only [Fin.is_lt, dif_pos, deref_val, fps_vals fa (Fin.isLt _), Fin.eta]
  rw [this]
  refine (sum_bij_ne_zero (fun i _ _ => i.castLE hn) (by simp) (fun _ _ _ _ _ _ e => Fin.castLE_injective hn e)
    (fun l _ ne => ?_) fun i _ _ => by simp).symm
  have lt : l.val < n := by by_contra c; simp [c] at ne
  exact ⟨⟨l, lt⟩, mem_univ _, by simpa [lt] using ne, rfl⟩
end Refine.MoulinBlock.Maps
