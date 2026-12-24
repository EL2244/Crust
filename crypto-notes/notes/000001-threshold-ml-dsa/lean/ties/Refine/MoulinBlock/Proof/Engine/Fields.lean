import Refine.MoulinUnaided.Proof.Engine.Fields
import Refine.MoulinBlock.Proof.Engine.Shared
import Refine.MoulinUnaided.Proof.WireCode
/-! # src/engine/lattice.rs: the fields of each step, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (plain_field one_form)
export Refine.MoulinUnaided.Engine (vectors_forms push_field fields_loop)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
variable [X : Ext]
theorem summed_spec (m) (n : Usize) : summed m n ⦃ f => fieldOf f = field .summed (forms m n) ⦄ :=
  spec_bind (vectors_forms m n) fun _ h => plain_field _ _ (.inl ⟨rfl, rfl⟩) (by simpa using h)
theorem push_claims_spec (v : alloc.vec.Vec wire.Field) {l} (hv : v.val.map fieldOf = l) (few : l.length < 1000) :
    push_claims v ⦃ r => r.val.map fieldOf = l ++ (List.range 36).map fun c => field .summed (forms (modOf c) 128) ⦄ := by
  rw [show push_claims = engine.lattice.push_claims by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.push_claims_spec v hv few
theorem fields_spec : Fields := by
  intro G D L opened held s n hL hn hT
  have nv := n_val; have caps := hL.caps
  have tail (body) (v : alloc.vec.Vec wire.Field) {l} (hv : v.val.map fieldOf = l) (few : l.length < 1000)
      (hb : ∀ it t, body (it, t) = fields_loop1.body it t) : loop body (((⟨1#usize, 4#usize⟩ : Span), v) : Span × alloc.vec.Vec wire.Field) ⦃ (r : alloc.vec.Vec wire.Field) => r.val.map fieldOf =
        l ++ [field .summed (forms .Q3 32768), field .summed (forms .Q3 16384), field .summed (forms .Q3 5376)] ⦄ := by
    refine fields_loop (fun i => field .summed (forms .Q3 ([6144, 32768, 16384, 5376].getD i 0))) _ _ _ v hv (by decide) (by simp; omega)
      (fun i it it' t h1 hi e n => ?_) fun it it' t e => ?_ <;> simp only [hb, fields_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, lengths_eq]
    step as ⟨k, hk⟩
    refine spec_bind (summed_spec _ _) fun f hf => spec_bind (push_val _ _ n) fun w hw => (spec_ok _).2 ⟨_, f, rfl, hw, hf.trans ?_⟩
    have : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by scalar_tac
    rcases this with h | h | h <;> simp [hk, h]
  unfold fields
  simp only [lengths_eq, bind_tc_ok]
  step as ⟨k, hk⟩
  refine spec_bind (vectors_forms _ k) fun v hv => spec_bind (plain_field _ _ (.inr ⟨rfl, rfl⟩) (fs := forms .Q3 6144) (by simpa [hk] using hv))
    fun listed hl => ?_
  have nil : (alloc.vec.Vec.new wire.Field).val.map fieldOf = [] := rfl
  cases s <;> simp only [Std.lift, bind_tc_ok, stepOf, shape]
  · refine spec_bind (push_field _ _ nil hl (by simp)) fun a ha => spec_bind hL.sizes.1 fun c hc => ?_
    unfold fields_loop0
    refine spec_bind (fields_loop (fun _ => field .summed (forms .Rest 16384)) _ _ _ a ha (by simp) (by simp; omega)
      (fun i it it' t _ hi e n => ?_) fun it it' t e => ?_) fun b hb => ?_
    · simp only [fields_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (summed_spec _ _) fun f hf => spec_bind (push_val _ _ n) fun w hw => (spec_ok _).2 ⟨_, f, rfl, hw, nv ▸ hf⟩
    · simp only [fields_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (summed_spec _ _) fun f hf => spec_bind (push_field _ _ hb hf (by simp; omega)) fun b1 h1 =>
      spec_bind (summed_spec _ _) fun f' hf' => spec_bind (push_field _ _ h1 hf' (by simp; omega)) fun b2 h2 =>
      ?_
    unfold fields_loop1
    refine spec_bind (tail _ _ h2 (by simp; omega) fun _ _ => rfl) fun b3 h3 => ?_
    simp only [low_base.1, low_base.2, bind_tc_ok]
    exact spec_bind (summed_spec _ _) fun g hg => spec_mono (push_field _ _ h3 hg (by simp; omega)) fun r hr => by
      simp [hr, nv, hc, List.map_const']
  · exact spec_bind (cut_form_spec _ (by simp [engine.params.KEY_CUT])) fun w hw => spec_bind (one_form _ _ (.inl ⟨rfl, rfl⟩) hw)
      fun f hf => spec_mono (push_field _ _ nil hf (by simp)) fun r hr => by simp [hr, engine.params.KEY_CUT]
  · refine spec_bind (form_multiply n (by omega)) fun w hw => ?_
    refine spec_bind (Pₘ := fun f => fieldOf f = field (.products opened held) [⟨16384 * D.L.pairs.length, bt D.T, 2 ^ bt D.T⟩]) ?_
      fun f hf => spec_bind (push_field _ _ nil hf (by simp)) fun a ha => ?_
    · unfold engine.products_field engine.products_field_loop
      refine spec_bind (Pₘ := fun h : alloc.vec.Vec Usize => nats h.val = held) ?_ fun h hh => spec_bind hL.sizes.2 fun c hc => ?_
      · refine push_loop (fun s : alloc.vec.Vec Usize => s.val) (fun i x => x.val = held.getD i 0) (fun _ => True) _ _ _ _ (by simp) trivial ?_ ?_
        · intro i it it' t _ hi e _ k
          simp only [engine.products_field_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          exact spec_bind (hL.counts.2.2 i n (by omega) hn) fun c hc => spec_bind (push_val _ _ (by simp at k; omega)) fun w hw =>
            (spec_ok _).2 ⟨_, c, rfl, hw, hc, trivial⟩
        · intro it it' t k e _ h1 h2 h3
          simp only [engine.products_field_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          have := hL.counts.2.1
          refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [nats, h1, h2]; omega) fun i p q => ?_⟩
          have := h3 i (by simp; omega)
          rw [getElem!_pos k i (by simp at h2; omega)] at this
          simpa [nats, h1, List.getElem?_eq_getElem q] using this
      have := usize_big
      step as ⟨m, hm⟩
      refine spec_bind hL.counts.1 fun o ho => ?_
      unfold wire.Field.products
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Wire.new_spec _ _) fun f ⟨a, b, c', d, e⟩ => (spec_ok _).2 ?_
      simp only [formOf, Wire.Form.mk.injEq] at hw
      simp [fieldOf, field, a, b, c', d, e, ho, hh, Wire.sideOf, Wire.formsOf, formOf, hm, hc, nv, hw, hn]
    unfold fields_loop2
    refine spec_mono (fields_loop (fun i => field .summed [⟨256, prBits i, 0⟩]) _ _ _ a ha (by decide) (by simp)
      (fun i it it' t _ hi e n => ?_) fun it it' t e => ?_) fun r hr => by simp [hr, List.range_eq_range']
    · simp only [fields_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      exact spec_bind (form_spec i hi) fun u hu => spec_bind (one_form _ _ (.inl ⟨rfl, rfl⟩) hu) fun f hf =>
        spec_bind (push_val _ _ n) fun w hw => (spec_ok _).2 ⟨_, f, rfl, hw, hf⟩
    · simp only [fields_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind (push_claims_spec _ nil (by simp)) fun a ha => spec_bind (push_field _ _ ha hl (by simp)) fun b hb => ?_
    unfold fields_loop3
    refine spec_bind (tail _ _ hb (by simp) fun _ _ => rfl) fun c hc =>
      spec_bind (cut_form_spec _ (by simp [engine.params.KEY_MASK_CUT])) fun w hw => spec_bind (one_form _ _ (.inl ⟨rfl, rfl⟩) hw)
      fun f hf => spec_bind (push_field _ _ hc hf (by simp)) fun e he => spec_mono (push_claims_spec _ he (by simp)) fun r hr => ?_
    simp [hr, engine.params.KEY_MASK_CUT]
  · unfold moulin_core.pack.Vector.integers
    simp only [bind_tc_ok]
    step as ⟨k', hk'⟩
    exact spec_bind (one_form _ _ (.inr ⟨rfl, rfl⟩) rfl) fun f hf => spec_bind (push_field _ _ nil hf (by simp)) fun a ha =>
      spec_bind (one_form _ _ (.inl ⟨rfl, rfl⟩) rfl) fun g hg => spec_mono (push_field _ _ ha hg (by simp)) fun r hr => by
        simp [hr, formOf, hk', nv, engine.params.RESPONSE_BITS]
end Refine.MoulinBlock.Engine
