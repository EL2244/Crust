import Refine.GlazeLevers.Proof.Plan.Sizes
import Refine.GlazeLasting.Proof.Session.Fields
/-! # The test of a plan, and the fields of the steps -/
noncomputable section
namespace Refine.GlazeLevers.Sums
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting.Session (big_size fields_of)
open GlazeLasting.Plan (field)
open MoulinUnaided.Wire (FieldsAre Parties Form Route fieldOf formOf formsOf)

theorem two_of (a : Std.Array Usize 2#usize) : ∃ x y, a.val = [x, y] := List.length_eq_two.1 (by simp)
theorem twos_get {v : List (Std.Array Usize 2#usize)} {e} (h : e < v.length) {x y} (hx : (v[e]).val = [x, y]) : (twos v)[e]! = (x.val, y.val) := by
  simp [twos, h, hx]
/-- The test of a plan, place by place. -/
theorem fits_iff (P : Plan) (n : P.samples ≤ P.products.length) :
    (P.products.take P.samples = (List.range P.samples).map (fun j => (j, j)) ∧ (∀ y ∈ P.products.drop P.samples, y.1 < y.2 ∧ y.2 < P.samples) ∧
      (P.products.drop P.samples).IsChain fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) ↔
    ∀ e < P.products.length, (if e < P.samples then P.products[e]! = (e, e) else P.products[e]!.1 < P.products[e]!.2 ∧ P.products[e]!.2 < P.samples) ∧
      (e ≤ P.samples ∨ P.products[e - 1]!.1 < P.products[e]!.1 ∨ P.products[e - 1]!.1 = P.products[e]!.1 ∧ P.products[e - 1]!.2 < P.products[e]!.2) := by
  rw [List.isChain_iff_getElem, List.forall_mem_iff_forall_getElem]
  simp only [List.length_drop, List.getElem_drop]
  constructor
  · rintro ⟨a, b, c⟩ e he
    refine ⟨?_, (le_or_gt e P.samples).imp id fun q => ?_⟩
    · split
      · next q => simpa [he, q] using List.getElem_of_eq a (i := e) (by simp; omega)
      · next q => simpa [he, show P.samples + (e - P.samples) = e by omega] using b (e - P.samples) (by omega)
    · have := c (e - 1 - P.samples) (by omega)
      simpa [he, show e - 1 < P.products.length by omega, show P.samples + (e - 1 - P.samples) = e - 1 by omega,
        show P.samples + (e - 1 - P.samples + 1) = e by omega] using this
  · refine fun all => ⟨List.ext_getElem (by simp [n]) fun i h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hi : i < P.samples := by simpa using h2
      simpa [hi, show i < P.products.length by omega] using (all i (by omega)).1
    · simpa [show P.samples + i < P.products.length by omega] using (all (P.samples + i) (by omega)).1
    · have := (all (P.samples + (i + 1)) (by omega)).2
      simpa [show P.samples + (i + 1) < P.products.length by omega, show P.samples + i < P.products.length by omega] using this
variable [C : Class.Laws]
theorem fits_spec (w : Glaze.Words64) (p : session.Plan) (h1 : p.samples.val < 2 ^ 32) (h2 : p.products.length < 2 ^ 32) : p.fits ⦃ b => b = true ↔ (planOf p).Fits ⦄ := by
  have wd := GlazeLasting.wide_of w; unfold MoulinUnaided.Wire.Wide at wd
  have := degree_val
  have mg : glaze_lasting_samples.params.MOST_GROUPS.val = 64 := by simp [glaze_lasting_samples.params.MOST_GROUPS]
  have lp : (planOf p).products.length = p.products.val.length := by simp [planOf, twos]
  unfold session.Plan.fits
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < p.samples.val ∧ 256 * p.samples.val ≤ cap p.class ∧ p.last.val ≤ p.samples.val) ?_ fun a ha => ?_
  · split
    · step as ⟨i, hi⟩
      refine spec_bind (C.constants _) fun c hc => ?_
      have := hc.1
      split <;> simp only [spec_ok, decide_eq_true_eq] <;> scalar_tac
    · simp only [spec_ok]; scalar_tac
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ p.groups.val ≤ 64 ∧ p.samples.val ≤ p.products.val.length ∧ 2 * p.products.val.length ≤ 5 * p.samples.val) ?_ fun b hb => ?_
  · split
    · dsimp only; split
      · step as ⟨i, hi⟩; step as ⟨j, hj⟩; simp only [decide_eq_true_eq]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    · simp only [spec_ok]; scalar_tac
  unfold session.Plan.fits_loop
  let P := planOf p
  refine spec_mono (all_loop _ (fun e => (if e < P.samples then P.products[e]! = (e, e) else P.products[e]!.1 < P.products[e]!.2 ∧ P.products[e]!.2 < P.samples) ∧
      (e ≤ P.samples ∨ P.products[e - 1]!.1 < P.products[e]!.1 ∨ P.products[e - 1]!.1 = P.products[e]!.1 ∧ P.products[e - 1]!.2 < P.products[e]!.2))
    _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro e it it' x _ he q
    have he : e.val < p.products.val.length := by simpa using he
    obtain ⟨u, v, huv⟩ := two_of p.products.val[e.val]
    have ge : P.products[e.val]! = (u.val, v.val) := twos_get he huv
    have at_e : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.products e = ok p.products.val[e.val] := by
      rw [MoulinUnaided.Wire.vec_at p.products he, getElem!_pos p.products.val e.val he]
    have es : P.samples = p.samples.val := rfl
    simp only [session.Plan.fits_loop.body, q, bind_tc_ok, Std.uncurry_apply_pair, at_e, ge, es]
    refine spec_bind (Pₘ := fun r => r.1 = it' ∧ (r.2 = true ↔ if e.val < p.samples.val then (u.val, v.val) = (e.val, e.val) else u.val < v.val ∧ v.val < p.samples.val)) ?_ ?_
    · split
      · next c =>
        have c : e.val < p.samples.val := by scalar_tac
        obtain ⟨r, e1, e2⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize p.products.val[e.val].to_slice
          (Array.make 2#usize [e, e]).to_slice fun x y => by simp)
        have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize p.products.val[e.val] (Array.make 2#usize [e, e]) = ok r := by
          rw [← e1]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
        simp only [this, bind_tc_ok, spec_ok, c, if_true, true_and, e2, Slice.eq_iff, Array.val_to_slice, huv]
        simp [UScalar.eq_equiv]
      · next c =>
        have c : ¬ e.val < p.samples.val := by scalar_tac
        step as ⟨i, hi⟩; step as ⟨j, hj⟩
        simp only [huv] at hi hj
        split
        · step as ⟨k, hk⟩; simp only [huv] at hk; simp_all
        · simp_all
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ e.val ≤ p.samples.val ∨ P.products[e.val - 1]!.1 < u.val ∨ P.products[e.val - 1]!.1 = u.val ∧ P.products[e.val - 1]!.2 < v.val) ?_
      fun z hz => (spec_ok _).2 ⟨_, rfl, by simp only [Bool.and_eq_true, hy, hz, and_assoc]⟩
    split
    · simp only [spec_ok]; scalar_tac
    · next c =>
      have c : ¬ e.val ≤ p.samples.val := by scalar_tac
      step as ⟨i, hi⟩; step as ⟨t, ht⟩
      obtain ⟨u', v', huv'⟩ := two_of p.products.val[i.val]
      rw [← hi, show P.products[i.val]! = _ from twos_get (v := p.products.val) (by omega) huv', ht]
      refine spec_mono (Array.Insts.CoreCmpPartialOrdArray.lt_spec _ _ _ (some (if u'.val = u.val then compare v'.val v.val else compare u'.val u.val)) ?_) fun r hr => ?_
      · rw [huv, huv']
        by_cases d : u'.val = u.val <;> by_cases d' : v'.val = v.val <;> simp [core.cmp.listCmp, core.cmp.impls.PartialOrdUsize.partial_cmp, d, d']
      · by_cases d : u'.val = u.val <;> simp [hr, d, c, compare_lt_iff_lt]
  · intro it it' x q
    simp only [session.Plan.fits_loop.body, q, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [hr, Bool.and_eq_true, ha, hb]
    unfold Plan.Fits Plan.n
    rw [lp]
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, b1, b2, b3⟩, all⟩
      exact ⟨a1, a2, a3, b1, b2, b3, (fits_iff P (lp ▸ b2)).2 fun e he => all e (by simp) (by simpa [← lp] using he)⟩
    · rintro ⟨a1, a2, a3, b1, b2, b3, all⟩
      exact ⟨⟨⟨a1, a2, a3⟩, b1, b2, b3⟩, fun e _ he => (fits_iff P (lp ▸ b2)).1 all e (by simpa [← lp] using he)⟩

variable [X : glaze_lasting_levers.Ext]
omit C in
theorem one_field {r : moulin_mpc.wire.Route} {R : Route} {v f} {ps : Parties} (hv : formOf v = f) (sane : f.Sane)
    (hr : r = .Summed ∧ R = .summed ∨ r = .Handed ∧ R = .handed ∨ r = .Listed ∧ R = .listed) :
    (do let x ← moulin_mpc.wire.Field.new r (Array.to_slice (Array.make 1#usize [v]))
        ok (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [x])))) ⦃ y => FieldsAre y.val ps [field R f] ⦄ := by
  refine spec_bind (MoulinUnaided.Wire.new_spec _ _) fun x ⟨a, b, c, d, e⟩ => (spec_ok _).2 (fields_of ?_ (by simp) ?_ ?_)
  · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [alloc.slice.Slice.into_vec, fieldOf, field, a, b, c, d, e, MoulinUnaided.Wire.sideOf, formsOf, hv]
  · simp only [List.forall_mem_singleton]
    refine ⟨by simp [field], by simp [field], by simpa [field] using sane, fun _ => rfl, ?_⟩
    rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [field]
  · rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [alloc.slice.Slice.into_vec, a]
theorem fields_spec [GlazeLasting.Arith.Laws] [W : GlazeSamples.Wide.Laws] [K : GlazeSamples.Packed.Laws] (m p) (ps : Parties) :
    session.fields m p ⦃ v => FieldsAre v.val ps ((planOf p).fields (moveOf m)) ⦄ := by
  have := kind_small p.class; have := big_size; have := W.onQ
  unfold session.fields
  refine spec_bind (C.constants _) fun c hc => ?_
  obtain ⟨-, h1, -, h2, -⟩ := hc
  cases m <;> simp only [moveOf, Plan.fields, lift, bind_tc_ok, LawfulMonad.bind_assoc]
  · refine spec_bind (K.size _ GlazeSamples.onQ GlazeLasting.IsZ _ (by omega)) fun i hi => spec_bind (MoulinUnaided.Wire.vector_bytes i) fun v hv => ?_
    have hi : i.val = (148 * (planOf p).rows + 7) / 8 := by rw [hi, h1]; rfl
    exact one_field (hi ▸ hv) (by simp [Form.Sane, Form.bytes, Plan.rows, planOf]; omega) (by simp)
  · unfold moulin_core.pack.Vector.integers
    simp only [bind_tc_ok]
    exact one_field (by simp [formOf, h1, h2, Plan.rows, planOf]) (by simp [Form.Sane, Plan.rows, planOf]; omega) (by simp)
  · have : glaze_lasting.pairs.TAG.val = 32 := GlazeLasting.tag_val
    unfold session.CLAIMS glaze_lasting_samples.params.TOSSED
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
    refine spec_bind (MoulinUnaided.Wire.vector_bytes d) fun v hv => ?_
    exact one_field (by rw [hv, show d.val = 179 by omega]) (by simp [Form.Sane, Form.bytes]) (by simp)

end Refine.GlazeLevers.Sums
