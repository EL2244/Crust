import Refine.SeedEngine.Statement.Bundle
import Refine.SeedEngine.Proof.Bundle.Product
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Bundle.Plain
import Refine.SeedEngine.Proof.Terms.Lanes
import Refine.SeedEngine.Proof.Dot.Bits
/-! # The points of a form on bits less its mask -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Product
variable {c : ℕ} {a b : Vec} {P : Plan} {s : store.Store} {x : Mem}

/-- Lane i of a vector over K, or 0 past its end. -/
def laneOf (v : Vec) (i : ℕ) : K := v.ks.getD i 0
theorem zip_getD (g : K → K → K) (h0 : g 0 0 = 0) {l l' : List K} (h : l.length = l'.length) (i : ℕ) :
    (List.zipWith g l l').getD i 0 = g (l.getD i 0) (l'.getD i 0) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi), List.getElem_zipWith]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), h0]
theorem laneOf_add (ha : a.Has .Bit c) (hb : b.Has .Bit c) (i : ℕ) : laneOf (a.add b) i = laneOf a i + laneOf b i := by
  rw [ha.1, hb.1]; exact zip_getD _ (add_zero 0) (ha.2.trans hb.2.symm) i
theorem laneOf_mul (ha : a.Has .Bit c) (hb : b.Has .Bit c) (i : ℕ) : laneOf (a.mul b) i = laneOf a i * laneOf b i := by
  rw [ha.1, hb.1]; exact zip_getD _ (mul_zero 0) (ha.2.trans hb.2.symm) i
theorem neg_eq (ha : a.Has .Bit c) : a.neg = a := by
  rw [ha.1]; exact congrArg Vec.k (by rw [List.map_congr_left (g := id) fun y _ => CharTwo.neg_eq y, List.map_id])
theorem laneOf_zero (i : ℕ) : laneOf (.zero .Bit c) i = 0 := by
  show (List.replicate c (0 : K)).getD i 0 = 0
  by_cases hi : i < c
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
theorem fold_products (y : ℕ → Vec) (l : List (Wire × Wire)) (h : ∀ p ∈ l, (y p.1.val).Has .Bit c ∧ (y p.2.val).Has .Bit c)
    (ha : a.Has .Bit c) : (l.foldl (fun sum p => sum.add ((y p.1.val).mul (y p.2.val))) a).Has .Bit c ∧ ∀ i,
      laneOf (l.foldl (fun sum p => sum.add ((y p.1.val).mul (y p.2.val))) a) i =
        laneOf a i + (l.map fun p => laneOf (y p.1.val) i * laneOf (y p.2.val) i).sum := by
  induction l generalizing a with
  | nil => exact ⟨ha, by simp⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    obtain ⟨g1, g2⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (ha.add (h1.mul h2))
    exact ⟨g1, fun i => by rw [List.foldl_cons, g2, laneOf_add ha (h1.mul h2), laneOf_mul h1 h2, List.map_cons, List.sum_cons, add_assoc]⟩

/-- The words of a wire of bits that is there. -/
theorem wire_words {β : Type} (hs : Stands P s x) (w : Wire) (hw : IsWire P w.val .Bit c) (t : (x.points w.val).There)
    {f : Slice U64 → Result β} {post : β → Prop} (hf : ∀ l : Slice U64, l.val.length = deg P * ((c + 63) / 64) →
      (∀ i < 64 * ((c + 63) / 64), lane (deg P) ((c + 63) / 64) l.val i = laneOf (x.points w.val) i) → f l ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let l ← store.Data.words d; f l) ⦃ post ⦄ := by
  refine spec_bind (point_is hs w hw.1) fun d hd => spec_bind (words_spec d) fun l hl => ?_
  rw [hw.2.1, hw.2.2] at hd
  have := hd.wordsOf t
  rw [← hl] at this
  exact hf l this.words fun i hi => this.lane_getD hi
theorem wire_has (hs : Stands P s x) {w : ℕ} (hw : IsWire P w .Bit c) (t : (x.points w).There) : (x.points w).Has .Bit c := by
  have := hs.point hw.1
  rw [hw.2.1, hw.2.2] at this
  exact (this.has t).2
theorem add_wire_spec (hs : Stands P s x) (out : Slice U64) (w : Option Wire) (ho : out.val.length = deg P * ((c + 63) / 64))
    (hw : ∀ a ∈ w, IsWire P a.val .Bit c ∧ (x.points a.val).There) :
    bundle.add_wire out s w ⦃ r => r.val.length = deg P * ((c + 63) / 64) ∧ ∀ i < 64 * ((c + 63) / 64),
      lane (deg P) ((c + 63) / 64) r.val i = lane (deg P) ((c + 63) / 64) out.val i + w.elim 0 fun a => laneOf (x.points a.val) i ⦄ := by
  unfold bundle.add_wire
  cases w with
  | none => exact (spec_ok _).2 ⟨ho, by simp⟩
  | some a =>
    refine wire_words hs a (hw a rfl).1 (hw a rfl).2 fun l h1 h2 => spec_mono (xor_lanes_spec out l ho h1) fun r ⟨g1, g2⟩ => ⟨g1, fun i hi => ?_⟩
    rw [g2 i hi, h2 i hi]; rfl
theorem products_spec (hs : Stands P s x) (e : small.Small) (he : IsSmall e (deg P)) (out : alloc.vec.Vec U64)
    (v : alloc.vec.Vec (Wire × Wire)) (ho : out.val.length = deg P * ((c + 63) / 64))
    (hw : ∀ p ∈ v.val, (IsWire P p.1.val .Bit c ∧ (x.points p.1.val).There) ∧ IsWire P p.2.val .Bit c ∧ (x.points p.2.val).There) :
    bundle.form_loop ⟨0#usize, v.len⟩ e.m e.low s out v ⦃ r => r.val.length = deg P * ((c + 63) / 64) ∧ ∀ i < 64 * ((c + 63) / 64),
      lane (deg P) ((c + 63) / 64) r.val i = lane (deg P) ((c + 63) / 64) out.val i +
        (v.val.map fun p => laneOf (x.points p.1.val) i * laneOf (x.points p.2.val) i).sum ⦄ := by
  unfold bundle.form_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = deg P * ((c + 63) / 64) ∧ ∀ i < 64 * ((c + 63) / 64),
      lane (deg P) ((c + 63) / 64) r.val i = lane (deg P) ((c + 63) / 64) out.val i +
        ((v.val.take k).map fun p => laneOf (x.points p.1.val) i * laneOf (x.points p.2.val) i).sum) _ _ _ out (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro t it it' o ht nx ⟨l, hI⟩
    rw [vec_len_val] at ht
    simp only [bundle.form_loop.body, nx, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.index_usize_spec v t ht) ?_
    rintro ⟨a, b⟩ hab
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hw (a, b) (hab ▸ List.getElem_mem ht)
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine wire_words hs a a1 a2 fun la h1 h2 => wire_words hs b b1 b2 fun lb h3 h4 => ?_
    refine spec_bind (add_product_spec e _ la lb he l h1 h3) fun r ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, g1, fun i hi => ?_⟩
    have := g2 i hi
    rw [h2 i hi, h4 i hi] at this
    rw [List.take_succ_eq_append_getElem ht, ← hab, List.map_append, List.sum_append, ← add_assoc, ← hI i hi, List.map_singleton, List.sum_singleton]
    exact this
  · rintro it it' o nx ⟨l, hI⟩
    simp only [bundle.form_loop.body, nx, bind_tc_ok]
    rw [vec_len_val, List.take_length] at hI
    exact (spec_ok _).2 ⟨_, rfl, l, hI⟩
end Product
open Product

theorem form_on (W : Words64) {P : Plan} {s : store.Store} {x : Mem} {t : Step} (e : small.Small) (h : Terms.Rules P t) (hs : Stands P s x)
    (he : IsSmall e (deg P)) (hr : t.ring = .Bit) (hf : t.form.isSome) (ht : Sendable x.points t .none) :
    bundle.form e s t ⦃ r => Planes (deg P) (deg P) t.count.val r.val (masked x.points t .none).ks ∧
      (masked x.points t .none).Has .Bit t.count.val ⦄ := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨tm, tf⟩ := ht
  rw [ef] at tf
  have held := Terms.lanesBit.heldOn h hs hr ef
    (fun a ha => tf a ((List.mem_append.1 ha).elim (fun c => List.mem_append_left _ (List.mem_append_left _ c)) (List.mem_append_right _)))
    (H := fun a => HasBits (deg P) s a (x.points a.val).ks ∧ x.points a.val = .k (x.points a.val).ks)
    fun a h1 h2 h3 h4 => ⟨Terms.bits_held hs a h1 h2 h3 h4, (Terms.lanesBit.wire hs h1 h2 h3).1⟩
  replace tf := fun a ha => tf a (List.mem_append_left _ ha)
  have hc := h.count
  have hmask := h.mask
  have hi : t.inner = none := Option.eq_none_iff_forall_ne_some.2 fun i g => by cases hr.symm.trans (h.inner i g).1
  have wires := (h.form f ef).2.2
  have ns := star_none (h.form f ef) (.inl hr)
  rw [hr] at wires hmask
  have M := umax W
  have hm := he.2.1
  have h8 := he.1.bounds.2.1
  rw [cap_eq] at hc
  have all : ∀ w ∈ formWires f, IsWire P w .Bit t.count.val ∧ (x.points w).There := fun w hw => ⟨wires w hw, tf w (List.mem_append_left _ hw)⟩
  have prods : ∀ q ∈ f.products.val, (IsWire P q.1.val .Bit t.count.val ∧ (x.points q.1.val).There) ∧
      IsWire P q.2.val .Bit t.count.val ∧ (x.points q.2.val).There := fun q hq =>
    ⟨all _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)), all _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩))⟩
  have lin : ∀ a ∈ f.linear, IsWire P a.val .Bit t.count.val ∧ (x.points a.val).There := fun a ha =>
    all _ (List.mem_append_right _ (List.mem_map.2 ⟨a, by simpa using ha, rfl⟩))
  have msk : ∀ a ∈ t.mask, IsWire P a.val .Bit t.count.val ∧ (x.points a.val).There := fun a ha => ⟨hmask a ha, tm a ha⟩
  have start : (f.linear.elim (.zero .Bit t.count.val) fun a => x.points a.val : Vec).Has .Bit t.count.val ∧ ∀ i,
      laneOf (f.linear.elim (.zero .Bit t.count.val) fun a => x.points a.val) i = f.linear.elim 0 fun a => laneOf (x.points a.val) i := by
    cases el : f.linear with
    | none => exact ⟨Vec.has_zero .., laneOf_zero⟩
    | some a => exact ⟨wire_has hs (lin a el).1 (lin a el).2, fun _ => rfl⟩
  obtain ⟨e1, e2⟩ := fold_products x.points f.products.val
    (fun q hq => ⟨wire_has hs (prods q hq).1.1 (prods q hq).1.2, wire_has hs (prods q hq).2.1 (prods q hq).2.2⟩) start.1
  have dotted : (pointsAt x.points t f).Has .Bit t.count.val ∧ ∀ i, laneOf (pointsAt x.points t f) i =
      laneOf (evaluate x.points .Bit t.count.val f) i + (dotOf (fun w => (x.points w).ks) t).getD i 0 := by
    simp only [pointsAt, hr, dotOf, evaluate_starless _ ns, hi, Option.elim_none]
    cases ed : t.dot with
    | none => exact ⟨e1, by simp⟩
    | some d =>
      obtain ⟨-, c, left, -, right⟩ := held.2.2 d ed
      rw [hi] at right
      have e : dotOn d (x.points d.left.wire.val) (x.points d.right.wire.val) =
          .k (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks) := by
        conv_lhs => rw [left.2, right.1.2]
        rfl
      have z : (Vec.k (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks)).Has .Bit t.count.val :=
        ⟨rfl, by simp [Vec.ks, dotLanes, c]⟩
      simp only [Option.elim_some, e]
      exact ⟨Vec.Has.add e1 z, laneOf_add e1 z⟩
  have whole : (masked x.points t .none).Has .Bit t.count.val ∧ ∀ i, laneOf (masked x.points t .none) i =
      laneOf (pointsAt x.points t f) i + t.mask.elim 0 fun a => laneOf (x.points a.val) i := by
    simp only [masked, ef, Option.elim_some]
    cases em : t.mask with
    | none => exact ⟨dotted.1, by simp⟩
    | some a =>
      have ha := wire_has hs (msk a em).1 (msk a em).2
      simp only [Option.elim_some, Vec.sub, neg_eq ha]
      exact ⟨Vec.Has.add dotted.1 ha, laneOf_add dotted.1 ha⟩
  unfold bundle.form
  step as ⟨w, hw⟩
  have hw' : w.val = (t.count.val + 63) / 64 := hw
  have : e.m.val * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨n, hn⟩
  refine spec_bind (fromElem_spec _ _ rfl n) fun o ho => ?_
  rw [hn, hm, hw'] at ho
  have zero := Planes.zero (deg P) (deg P) t.count.val
  rw [← ho] at zero
  refine spec_bind (Pₘ := fun o1 : alloc.vec.Vec U64 => o1.val.length = deg P * ((t.count.val + 63) / 64) ∧ ∀ i < 64 * ((t.count.val + 63) / 64),
    lane (deg P) ((t.count.val + 63) / 64) o1.val i = (dotOf (fun w => (x.points w).ks) t).getD i 0) ?_ fun o1 ⟨l1, g1⟩ => ?_
  · cases ed : t.dot with
    | none => exact (spec_ok _).2 ⟨zero.words, fun i hi => by
        rw [zero.lane_getD hi, show (List.replicate t.count.val (0 : K)).getD i 0 = 0 from laneOf_zero i]; simp [dotOf, ed]⟩
    | some d =>
      obtain ⟨ok, c, left, dl, right⟩ := held.2.2 d ed
      rw [hi] at right
      have len : (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks).length = t.count.val := by simp [dotLanes, c]
      have all := (Dots.dotsBits_holds W e _ s d _ _ he ok left.1 right.1.1 dl right.2).1 o.slice (by rw [len]; exact ho)
      simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind all fun r q => (spec_ok _).2 ?_
      rw [len] at q
      exact ⟨q.words, fun i hj => by simp only [dotOf, ed, hi, Option.elim]; exact q.lane_getD hj⟩
  simp only [ef, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (products_spec hs e he o1 f.products l1 prods) fun o2 ⟨l2, g2⟩ => ?_
  refine spec_bind (add_wire_spec hs _ f.linear l2 lin) fun o3 ⟨l3, g3⟩ => ?_
  refine spec_bind (add_wire_spec hs _ t.mask l3 msk) fun o4 ⟨l4, g4⟩ => (spec_ok _).2 ?_
  clear hi
  refine ⟨Planes.of_lanes he.1 l4 whole.1.2 fun i hi => ?_, whole.1⟩
  have a4 := g4 i hi
  have a3 := g3 i hi
  have a2 := g2 i hi
  rw [g1 i hi] at a2
  have b := whole.2 i
  rw [dotted.2, evaluate_starless _ ns, e2, start.2] at b
  refine Eq.trans ?_ b.symm
  refine a4.trans (congrArg (· + _) (a3.trans ((congrArg (· + _) a2).trans (by ring))))
theorem form_spec (W : Words64) {P : Plan} {s : store.Store} {x : Mem} {p : ℕ} (e : small.Small) (h : Framed P) (hs : Stands P s x)
    (he : IsSmall e (deg P)) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Bit) (hf : (step P p).form.isSome)
    (ht : Sendable x.points (step P p) .none) :
    bundle.form e s (step P p) ⦃ r => Planes (deg P) (deg P) (step P p).count.val r.val (masked x.points (step P p) .none).ks ⦄ :=
  spec_mono (form_on W e (Terms.rules h hp) hs he hr hf ht) fun _ g => g.1

end Refine.SeedEngine.Batch.Proof
