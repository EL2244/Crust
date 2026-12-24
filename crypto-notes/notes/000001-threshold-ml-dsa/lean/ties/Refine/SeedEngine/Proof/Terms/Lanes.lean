import Refine.SeedEngine.Statement.DotTerms
import Refine.SeedEngine.Proof.Terms.Bridge
/-! # Places on bits and modulo p, lane by lane -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Terms
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {R : Type} [CommRing R] {ring : Ring} {wrap : List R → Vec} {read : Vec → List R} {P : Plan} {s : store.Store} {x : Mem} {p : ℕ} {f : Form}

/-- The vectors of a ring are lists with sums and products by lanes. -/
structure Lanes (ring : Ring) (wrap : List R → Vec) (read : Vec → List R) : Prop where
  narrow : (∀ n, ring ≠ .Z n) ∧ ¬ (ring = .P ∨ ring = .Large)
  has : ∀ c (v : Vec), v.Has ring c → v = wrap (read v) ∧ (read v).length = c
  zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  mul : ∀ a b, (wrap a).mul (wrap b) = wrap (List.zipWith (· * ·) a b)
  neg : ∀ a, (wrap a).neg = wrap (a.map (- ·))
  dot : ring = .Bit ∨ ring = .Short → ∀ d a b, dotOn d (wrap a) (wrap b) = wrap (dotLanes d a b)
theorem lanesBit : Lanes .Bit .k Vec.ks := ⟨by simp, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
theorem lanesShort : Lanes .Short .ten Vec.ss :=
  ⟨by simp, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
theorem lanesWhole : Lanes .P26 .p26 Vec.ts := ⟨by simp, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, by simp⟩

theorem range_getD (l : List R) {c} (h : l.length = c) : l = (List.range c).map (l.getD · 0) :=
  List.ext_getElem (by simp [h]) fun i a _ => by simp [List.getD_eq_getElem?_getD, a]
theorem no_dot (hP : Framed P) (hp : p < P.steps.val.length) (h1 : (step P p).ring ≠ .Bit) (h2 : (step P p).ring ≠ .Short) :
    (step P p).dot = none := by
  obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := hP.steps p hp
  exact Option.eq_none_iff_forall_ne_some.2 fun d e => (hd d e).1.1.elim h1 h2
theorem pointsAt_none {y : ℕ → Vec} {t : Step} (h : t.dot = none) : pointsAt y t f = evaluate y t.ring t.count.val f := by
  rw [pointsAt, h]; rfl

/-- The rules on a place that its form, dot and mask read. -/
structure Rules (P : Plan) (t : Step) : Prop where
  count : t.count.val < cap
  form : ∀ f ∈ t.form, FormOk P f t.ring t.count.val
  mask : ∀ a ∈ t.mask, IsWire P a.val t.ring t.count.val
  dot : ∀ d ∈ t.dot, DotFits P t.ring d ∧ t.count.val = d.rows.val * d.cols.val * d.outer.val ∧ (t.inner = none → SideOk P t.ring d d.right)
  inner : ∀ e ∈ t.inner, t.ring = .Short ∧ DotFits P .Short e ∧ SideOk P .Short e e.right
  sides : ∀ f ∈ t.form, ∀ w ∈ starWires f ++ dotWires t, w < P.nodes.val.length → 0 < (node P w).count.val ∧ (node P w).count.val < cap
theorem rules (hP : Framed P) (hp : p < P.steps.val.length) : Rules P (step P p) := by
  obtain ⟨-, -, hc, -, -, -, -, -, hd, hi, -, -, hm, -, -, hform, -⟩ := hP.steps p hp
  exact ⟨hc, fun f e => (hform f e).1, fun a e => (hm a e).1, fun d e => ⟨(hd d e).1, (hd d e).2.1, (hd d e).2.2.2⟩, fun i e => (hi i e).2,
    fun _ _ w _ hw => ⟨(hP.nodes w hw).2.1, (hP.nodes w hw).2.2.1⟩⟩
/-- A place with no star and no dot. -/
theorem Rules.flat {t : Step} (hc : t.count.val < cap) (hf : ∀ f ∈ t.form, FormOk P f t.ring t.count.val ∧ f.star = none)
    (hm : ∀ a ∈ t.mask, IsWire P a.val t.ring t.count.val) (hd : t.dot = none) (hi : t.inner = none) : Rules P t :=
  ⟨hc, fun f e => (hf f e).1, hm, by simp [hd], by simp [hi], fun f e w hw => by simp [starWires, dotWires, (hf f e).2, hd] at hw⟩
theorem Rules.small {t : Step} (h : Rules P t) (hf : t.form = some f) {w : ℕ} (hw : w ∈ formWires f ++ dotWires t) (lt : w < P.nodes.val.length) :
    (node P w).count.val < cap :=
  (List.mem_append.1 hw).elim (fun c => ((h.form f hf).2.2 w c).2.2 ▸ h.count) fun c => (h.sides f hf w (List.mem_append_right _ c) lt).2
theorem Rules.no_dot {t : Step} (h : Rules P t) (h1 : t.ring ≠ .Bit) (h2 : t.ring ≠ .Short) : t.dot = none :=
  Option.eq_none_iff_forall_ne_some.2 fun d e => (h.dot d e).1.1.elim h1 h2

namespace Lanes
variable (L : Lanes ring wrap read)
include L
theorem reads (c : ℕ) : Bridge.Reads ring c fun v y => v = wrap ((List.range c).map y) where
  zero := by rw [L.zero, List.map_const', List.length_range]
  add := by rintro _ _ y z rfl rfl; rw [L.add, Bridge.zip_range]
  mul := by rintro _ _ y z rfl rfl; rw [L.mul, Bridge.zip_range]
  neg := by rintro _ y rfl; rw [L.neg, List.map_map]; rfl
theorem wire (hs : Stands P s x) {w : ℕ} (hw : w < P.nodes.val.length) (hr : (node P w).ring = ring) (t : (x.points w).There) :
    x.points w = wrap (read (x.points w)) ∧ (read (x.points w)).length = (node P w).count.val :=
  L.has _ _ (hr ▸ ((hs.point hw).has t (.inr (hr ▸ L.narrow.1))).2)
theorem starless {c} (h : FormOk P f ring c) : f.star = none := Option.eq_none_iff_forall_ne_some.2 fun a e => by
  obtain ⟨_, -, ⟨⟨n, e⟩, -⟩ | ⟨e, -⟩⟩ := h.1 a e
  exacts [L.narrow.1 n e, L.narrow.2 e]
/-- The store holds all that the form and the dot of a place read. -/
theorem heldOn {u : Step} (h : Rules P u) (hs : Stands P s x) (hr : u.ring = ring) (hf : u.form = some f) (t : ∀ a ∈ formWires f ++ dotWires u, (x.points a).There) {H : Wire → Prop}
    (hH : ∀ a : Wire, a.val < P.nodes.val.length → (node P a.val).ring = ring → (x.points a.val).There →
      (node P a.val).count.val < cap → H a) :
    FormHeld (fun w => read (x.points w)) u H f := by
  have side : ∀ {d : Dot} {v : View}, SideOk P ring d v → v.wire.val ∈ dotWires u →
      H v.wire ∧ d.outer.val ∣ (read (x.points v.wire.val)).length := fun k m =>
    have q := t _ (List.mem_append_right _ m)
    ⟨hH _ k.1 k.2.1 q (h.small hf (List.mem_append_right _ m) k.1), (L.wire hs k.1 k.2.1 q).2 ▸ k.2.2⟩
  refine ⟨hf, fun a ha => ?_, fun d e => ?_⟩
  · have w := hr ▸ (h.form f hf).2.2 _ ha
    have q := t _ (List.mem_append_left _ ha)
    exact ⟨hH a w.1 w.2.1 q (h.small hf (List.mem_append_left _ ha) w.1), (L.wire hs w.1 w.2.1 q).2.trans w.2.2⟩
  · obtain ⟨fit, c, right⟩ := h.dot d e
    rw [hr] at fit right
    have e := Option.mem_def.1 e
    have left := side fit.2.2.2.2 (by simp [dotWires, e])
    refine ⟨fit.2.1, c.symm, left.1, left.2, ?_⟩
    cases g : u.inner with
    | none => exact side (right g) (by simp [dotWires, e, g])
    | some i =>
      obtain ⟨r, fi, ri⟩ := h.inner i g
      rw [← r, hr] at fi ri
      exact ⟨fi.2.1, (side fi.2.2.2.2 (by simp [dotWires, e, g])).1, (side ri (by simp [dotWires, e, g])).1⟩
theorem pointsOn {u : Step} (h : Rules P u) (hs : Stands P s x) (hr : u.ring = ring) (hf : u.form = some f)
    (t : ∀ a ∈ formWires f ++ dotWires u, (x.points a).There) :
    pointsAt x.points u f = wrap (placeLanes (fun w => read (x.points w)) u f) := by
  have held := L.heldOn h hs hr hf t (H := fun a => x.points a.val = wrap (read (x.points a.val))) fun a h1 h2 h3 _ => (L.wire hs h1 h2 h3).1
  have ok := hr ▸ h.form f hf
  have ev := (L.reads u.count.val).evaluate (x := x.points) (X := fun w i => (read (x.points w)).getD i 0) (p := fun _ => 0) (f := f)
    (fun w hw => by
      have a := L.wire hs (ok.2.2 w hw).1 (ok.2.2 w hw).2.1 (t w (List.mem_append_left _ hw))
      rw [← range_getD _ (a.2.trans (ok.2.2 w hw).2.2)]; exact a.1) (by simp [L.starless ok])
  have form : ∀ i, Words.formAt (fun w i => (read (x.points w)).getD i 0) (fun _ => 0) f i = formLane (fun w => read (x.points w)) f i := fun i => by
    rw [Words.formAt, formLane, L.starless ok]; simp [add_comm]
  rw [pointsAt, hr, ev, placeLanes, dotOf]
  cases e : u.dot with
  | none => simp only [Option.elim_none, List.getD_nil, add_zero, ← form]
  | some d =>
    obtain ⟨-, c, left, -, right⟩ := held.2.2 d e
    have small := L.dot (hr ▸ (h.dot d e).1.1)
    have : u.inner.elim (x.points d.right.wire.val) (fun e => dotOn e (x.points e.left.wire.val) (x.points e.right.wire.val)) =
        wrap (u.inner.elim (read (x.points d.right.wire.val)) fun e =>
          dotLanes e (read (x.points e.left.wire.val)) (read (x.points e.right.wire.val))) := by
      cases g : u.inner with
      | none => rw [g] at right; exact right.1
      | some i => rw [g] at right; rw [Option.elim_some, Option.elim_some, ← small, ← right.2.1, ← right.2.2]
    simp only [Option.elim_some]
    rw [this, left, small, L.add, range_getD (dotLanes ..) (c := u.count.val) (by simp [dotLanes, c]), Bridge.zip_range, ← left]
    refine congrArg wrap (List.map_congr_left fun i hi => ?_)
    rw [form]
variable (hP : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hr : (step P p).ring = ring)
include hP hs hp hr
theorem held (hf : (step P p).form = some f) (t : ∀ a ∈ formWires f ++ dotWires (step P p), (x.points a).There) {H : Wire → Prop}
    (hH : ∀ a : Wire, a.val < P.nodes.val.length → (node P a.val).ring = ring → (x.points a.val).There → H a) :
    FormHeld (fun w => read (x.points w)) (step P p) H f := L.heldOn (rules hP hp) hs hr hf t fun a h1 h2 h3 _ => hH a h1 h2 h3
theorem points (hf : (step P p).form = some f) (t : ∀ a ∈ formWires f ++ dotWires (step P p), (x.points a).There) :
    pointsAt x.points (step P p) f = wrap (placeLanes (fun w => read (x.points w)) (step P p) f) := L.pointsOn (rules hP hp) hs hr hf t
theorem maskHeld (t : ∀ a ∈ (step P p).mask, (x.points a.val).There) {H : Wire → Prop}
    (hH : ∀ a : Wire, a.val < P.nodes.val.length → (node P a.val).ring = ring → (x.points a.val).There → H a) :
    MaskHeld (fun w => read (x.points w)) (step P p) H := by
  obtain ⟨-, -, hc, -, -, -, -, -, -, -, -, -, hm, -⟩ := hP.steps p hp
  refine ⟨hc, fun a ha => ?_⟩
  have w := hr ▸ (hm a ha).1
  exact ⟨hH a w.1 w.2.1 (t a ha), (L.wire hs w.1 w.2.1 (t a ha)).2.trans w.2.2⟩
/-- Points less the mask. -/
theorem less (t : ∀ a ∈ (step P p).mask, (x.points a.val).There) (y : List R) (hy : y.length = (step P p).count.val) :
    ((step P p).mask.elim (wrap y) fun a => (wrap y).sub (x.points a.val)) = wrap (termLanes (fun w => read (x.points w)) (step P p) 1 y) := by
  have held := L.maskHeld hP hs hp hr t (H := fun a => x.points a.val = wrap (read (x.points a.val))) fun a h1 h2 h3 => (L.wire hs h1 h2 h3).1
  rw [termLanes]
  cases e : (step P p).mask with
  | none => simpa using congrArg wrap (range_getD y hy)
  | some a =>
    obtain ⟨h1, h2⟩ := held.2 a e
    simp only [Option.elim_some]
    conv_lhs => rw [h1, Vec.sub, L.neg, L.add, range_getD y hy, range_getD (read (x.points a.val)) h2, List.map_map, Bridge.zip_range]
    exact congrArg wrap (List.map_congr_left fun i _ => by simp [sub_eq_add_neg])
end Lanes
theorem termLanes_scale (X : ℕ → List R) (t : Step) (a : R) (y : List R) : (termLanes X t 1 y).map (a * ·) = termLanes X t a y := by
  simp [termLanes]

/-! ## The words behind the lanes -/
theorem bits_held (hs : Stands P s x) (a : Wire) (ha : a.val < P.nodes.val.length) (hr : (node P a.val).ring = .Bit)
    (t : (x.points a.val).There) (hc : (node P a.val).count.val < cap) : HasBits (deg P) s a (x.points a.val).ks := by
  obtain ⟨l, e, -, q⟩ := (hr ▸ hs.point ha).bit t
  exact ⟨q.length ▸ hc, l, by rw [← e, getElem!_pos s.points.val _ (hs.points.1 ▸ ha), List.getElem?_eq_getElem], q.length ▸ q⟩
theorem short_held (hs : Stands P s x) (a : Wire) (ha : a.val < P.nodes.val.length) (hr : (node P a.val).ring = .Short)
    (t : (x.points a.val).There) (hc : (node P a.val).count.val < cap) : HasShort s a (x.points a.val).ss := by
  obtain ⟨l, e, v, n, r⟩ := (hr ▸ hs.point ha).ten t
  rw [v]
  exact ⟨by simpa [Vec.ss, n] using hc, l, by rw [← e, getElem!_pos s.points.val _ (hs.points.1 ▸ ha), List.getElem?_eq_getElem], r, rfl⟩
variable (hP : Framed P) (hs : Stands P s x) (a : Wire) (ha : a.val < P.nodes.val.length)
include hP hs ha
theorem cell_at : s.points.val[a.val]? = some s.points.val[a.val]! ∧ (node P a.val).count.val < cap :=
  ⟨by rw [getElem!_pos s.points.val _ (hs.points.1 ▸ ha), List.getElem?_eq_getElem], (hP.nodes _ ha).2.2.1⟩
theorem has_bits (hr : (node P a.val).ring = .Bit) (t : (x.points a.val).There) : HasBits (deg P) s a (x.points a.val).ks :=
  bits_held hs a ha hr t (cell_at hP hs a ha).2
theorem has_short (hr : (node P a.val).ring = .Short) (t : (x.points a.val).There) : HasShort s a (x.points a.val).ss :=
  short_held hs a ha hr t (cell_at hP hs a ha).2
theorem has_whole (hr : (node P a.val).ring = .P26) (t : (x.points a.val).There) : HasWhole s a (x.points a.val).ts := by
  obtain ⟨l, e, v, n, r⟩ := (hr ▸ hs.point ha).p26 t
  obtain ⟨c1, c2⟩ := cell_at hP hs a ha
  rw [v]
  exact ⟨by simpa [Vec.ts, elsP, n] using c2, l, e ▸ c1, r, rfl⟩

end Refine.SeedEngine.Batch.Proof.Terms
