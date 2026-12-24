import Refine.Ogive.Proof.Chain.Start
import Refine.Ogive.Proof.Halves.Response
import Refine.Ogive.Proof.Halves.Shapes
import Refine.Ogive.Proof.Sets.Parts
/-! # The flag, the part of the response and the keys of one place -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext] {φ : Fns} {τ : Terms} {xp : pool.Pool} {p : Pool} {y : list.List} {l : Listing} {pick : group.Pick} {P : Pick}

theorem own_pos (τ : Terms) : 0 < τ.own := by unfold Terms.own; split <;> decide
theorem shares_pos (hp : IsPool τ xp p) : 0 < p.shares.length := by rw [hp.shares.2.1, hp.links.2.1]; split <;> decide
theorem flag_spec {xg g} (hg : IsGroup xg g) (hp : IsPool g.τ xp p) (ha : List.Forall₂ (IsAttempt g.τ) y.attempts.val l.attempts)
    (k : Usize) (hk : k.val < l.attempts.length) (hc : IsPick g.τ pick P) :
    chain.flag xg xp y k pick ⦃ b => b.val = (flagAt g p l k.val P.c).toNat ⦄ := by
  unfold chain.flag
  refine spec_bind (index_rel _ ha k hk) fun a ha => spec_bind (index_rel _ ha.drawn.1 0#usize (ha.drawn.2 ▸ own_pos _)) fun d hd =>
    spec_bind (index_rel _ hp.shares.1 0#usize (shares_pos hp)) fun v hv =>
    spec_bind (times_spec _ _ hc.c.2 hv (by decide)) fun w hw => ?_
  rw [hc.c.1] at hw
  replace hw := hw.mono (show 49 * 512 ≤ 2 ^ 15 by decide)
  have el := hg.terms.row.fields.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine spec_bind (energy_spec _ hw) fun Q hQ => spec_bind (exponent_spec _ _ _ _ hw hd.y (el ▸ hg.terms.row.tame.lnMZ) hQ.1 hQ.2)
    fun e he => spec_bind (accept_spec _ _ e _ hg.trials hd.coins (by rw [he, el])) fun b hb => (spec_ok _).2 ?_
  have hb : b = flagAt g p l k.val P.c := hb
  rw [← hb]
  clear hb
  cases b <;> rfl
theorem response_spec (hp : IsPool τ xp p) (ha : List.Forall₂ (IsAttempt τ) y.attempts.val l.attempts)
    (k : Usize) (hk : k.val < l.attempts.length) (hc : IsPick τ pick P) :
    chain.part xp y k pick ⦃ r => bytes r.val = responsePart p l k.val P.c ∧ r.val.length = 1600 ⦄ := by
  have e2 : (xp.at &&& 1#usize).val = p.p % 2 := by rw [UScalar.val_and, hp.places.2.2.1]; exact Nat.and_one_is_mod _
  unfold chain.part
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_rel _ ha k hk) fun a ha => spec_bind (index_rel _ ha.drawn.1 0#usize (ha.drawn.2 ▸ own_pos _)) fun d hd =>
    spec_bind (index_rel _ hp.shares.1 0#usize (shares_pos hp)) fun v hv =>
    spec_bind (times_spec _ _ hc.c.2 hv (by decide)) fun w hw => spec_bind (respond_spec _ _ 1#i64 hd.y hw (by decide)) fun z hz =>
    spec_bind half_z_spec fun n1 h1 => spec_bind (umul _ _ (by rw [h1, e2]; omega)) fun i1 hi1 =>
    spec_bind half_z_spec fun n2 h2 => spec_bind (umul _ _ (by rw [h2, e2]; omega)) fun i2 hi2 =>
    spec_bind half_z_spec fun n3 h3 => spec_bind (uadd _ _ (by rw [hi2, h2, h3, e2]; omega)) fun i3 hi3 => ?_
  rw [h1, e2] at hi1; rw [hi2, h2, h3, e2] at hi3
  rw [hc.c.1] at hz
  have lz : z.val.length = 1280 := by rw [← nats_length, hz, (respond_shape ..).1]
  unfold alloc.vec.Vec.index
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i1, i3⟩ z.slice (by scalar_tac)
    (by show _ ≤ z.val.length; dsimp only; omega)) fun s hs => ?_
  have ls : s.length = 640 := by rw [hs.2]; dsimp only; omega
  refine spec_mono (packed_spec s ls) fun r hr => ?_
  have e : nats s.val = part (nats z.val) (640 * (p.p % 2)) 640 := by
    rw [hs.1, slice_part]
    show nats (part z.val i1.val (i3.val - i1.val)) = _
    rw [hi3, hi1, Nat.add_sub_cancel_left]; simp [nats, part]
  rw [e, hz] at hr
  exact ⟨hr, by rw [← bytes_length, hr, pack20_length (part_length _ (by rw [(respond_shape ..).1]; omega))]⟩
theorem far_keys_spec (hX : Computes φ) {g : Group} (f : params.Form) (hf : form f = g.τ.form) (c : chain.Chain)
    (hc : c.far.val.map (bytes ·.val) = l.chain.far) (h2 : l.chain.far.length = 2) (d : Array U8 64#usize) (hd : bytes d.val = l.opened)
    (k : Usize) (hk : k.val < 2 ^ 16) (b : U8) : chain.far_keys f c d k b ⦃ r => bytes r.val = farKeys φ g l k.val b.val ⦄ := by
  have lc : c.far.val.length = 2 := by rw [← h2, ← hc]; simp
  have get (m : ℕ) (hm : m < 2) : bytes (c.far.val[m]!).val = l.chain.far[m]! := by rw [← hc]; simp [lc, hm]
  unfold chain.far_keys
  simp only [wiped_new, bind_tc_ok, full, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    bind_assoc_eq]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simp)) ?_
  rintro ⟨s, back⟩ ⟨-, h1, h2⟩
  refine spec_bind (vec_index _ _ (by simp [lc])) fun w hw => spec_bind (chain_key_spec hX _ _ _ _ _ hk) fun u hu =>
    spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simpa using h1)) fun t ht => ?_
  have e1 : (back t).val = u.val ++ List.replicate 32 0#u8 := by
    rw [h2, ht]; simp [List.setSlice!]
  have e1' : (Array.from_slice (Array.repeat 64#usize 0#u8) (back t)).val = u.val ++ List.replicate 32 0#u8 := by
    rw [Array.from_slice_val _ _ (by simp [e1]), e1]
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec _ _ (by simp)) ?_
  rintro ⟨s', back'⟩ ⟨-, h3, h4⟩
  refine spec_bind (vec_index _ _ (by simp [lc])) fun w' hw' => spec_bind (chain_key_spec hX _ _ _ _ _ hk) fun u' hu' =>
    spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simpa using h3)) fun t' ht' => (spec_ok _).2 ?_
  have e2 : (back' t').val = u.val ++ u'.val := by
    rw [h4, ht', to_slice_val, e1']; simp [List.setSlice!]
  rw [Array.from_slice_val _ _ (by simp [e2]), e2, bytes_append, hu, hu', hw, hw', get _ (by decide), get _ (by decide), hd, hf]; rfl
end Refine.Ogive.Chain
