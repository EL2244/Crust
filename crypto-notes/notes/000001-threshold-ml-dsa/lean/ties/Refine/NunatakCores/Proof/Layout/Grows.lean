import Refine.NunatakCores.Statement.Layout
import Refine.NunatakCores.Proof.Circuit.Base
import Refine.SeedEngine.Proof.Program
/-! # Facts on a plan last while it grows -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)

/-- P' keeps the parts of P. -/
structure Grows (P P' : Plan) : Prop where
  terms : P'.terms = P.terms
  node : ∀ w < P.nodes.val.length, let a := node P w; let b := node P' w
    w < P'.nodes.val.length ∧ b.ring = a.ring ∧ b.count = a.count ∧ b.ready = a.ready ∧ b.known = a.known ∧ b.op = a.op ∧ (a.output → b.output)
  step : P.steps.val <+: P'.steps.val
  shown : ∀ p < P.publics.val.length, p < P'.publics.val.length ∧ shown P' p = shown P p
  tie : ∀ t < P.ties.val.length, t < P'.ties.val.length ∧ sides P' t = sides P t
  factors : P.factors.val <+: P'.factors.val
  region : ∀ r < P.regions.val.length, r < P'.regions.val.length ∧ (region P' r).stream = (region P r).stream ∧
    (region P' r).family = (region P r).family

theorem grows_of_extends {c c' : Program} (h : Extends c c') : Grows c.plan c'.plan :=
  ⟨h.fixed.1, fun _ hw => let x := h.node hw; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩,
    h.lists.1, fun _ hp => h.shown hp, fun _ ht => h.tie ht, h.lists.2.2.2.2.2,
    fun r hr => ⟨hr.trans_le h.regions.1, h.regions.2 r hr⟩⟩
theorem prefix_get {α : Type} [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : i < b.length ∧ b[i]! = a[i]! := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨by simp; omega, by simp [List.getElem?_append_left hi]⟩
theorem grows_of_keeps {c : Program} {P : Plan} (h : Batch.Build.Keeps c P) : Grows c.plan P := by
  refine ⟨h.fixed.1, fun w hw => ?_, h.lists.2.1, fun p hp => prefix_get h.lists.2.2.1 hp, fun t ht => ?_, by rw [h.lists.2.2.2.2.2.2],
    fun r hr => ⟨hr.trans_le h.regions.1, h.regions.2 r hr⟩⟩
  · obtain ⟨a, b⟩ := prefix_get h.lists.1 hw
    simp only [Batch.node, b]; simpa using a
  · simp only [sides, h.lists.2.2.2.2.1]; simpa using ht

section
variable {P P' : Plan} (g : Grows P P')
include g
theorem Grows.step_eq {x : ℕ} (h : x < P.steps.val.length) : x < P'.steps.val.length ∧ Batch.step P' x = Batch.step P x := prefix_get g.step h
theorem Grows.latest : latest P ≤ latest P' := by
  obtain ⟨t, e⟩ := g.step
  have := Batch.Build.most_append (P.steps.val.map (·.round.val)) (t.map (·.round.val))
  simp only [NunatakCores.latest, ← e, List.map_append]; exact (le_max_left ..).trans_eq this.symm
theorem Grows.isWire {w r k} (h : IsWire P w r k) : IsWire P' w r k := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨x, y, z, -⟩ := g.node w a; exact ⟨x, y.trans b, z ▸ c⟩
theorem Grows.isShown {u r k} (h : IsShown P u r k) : IsShown P' u r k := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨x, y⟩ := g.shown u a; exact ⟨x, y ▸ b, y ▸ c⟩
theorem Grows.wired {w r k t U} (h : Wired P w r k t U) : Wired P' w r k t U := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨-, -, -, x, y, -⟩ := g.node _ a.1; exact ⟨g.isWire a, x ▸ b, y ▸ c⟩
theorem Grows.op {w} (h : w < P.nodes.val.length) : (Batch.node P' w).op = (Batch.node P w).op := (g.node _ h).2.2.2.2.2.1
theorem Grows.ready {w} (h : w < P.nodes.val.length) : (Batch.node P' w).ready = (Batch.node P w).ready := (g.node _ h).2.2.2.1
theorem Grows.knowers (f) : knowers P' f = knowers P f := by cases f <;> simp [NunatakCores.knowers, g.terms]
theorem Grows.source {w r k f} (h : Source P w r k f) : Source P' w r k f := by
  obtain ⟨a, G, x, b, c, d, e⟩ := h; obtain ⟨u, v, y⟩ := g.region _ c
  exact ⟨g.knowers f ▸ g.wired a, G, x, (g.op a.1.1).trans b, u, v.trans d, y.trans e⟩
theorem Grows.input {w j k} (h : Input P w j k) : Input P' w j k := ⟨g.wired h.1, (g.op h.1.1.1).trans h.2⟩
theorem Grows.given {w r k t U} (h : Given P w r k t U) : Given P' w r k t U := ⟨g.wired h.1, (g.op h.1.1.1).trans h.2⟩
theorem Grows.output {w k} (h : Output P w k) : Output P' w k :=
  ⟨g.isWire h.1, (g.node _ h.1.1).2.2.2.2.2.2 h.2.1, g.ready h.1.1 ▸ h.2.2.trans g.latest⟩
theorem Grows.placed {x kind r k U t} (h : Placed P x kind r k U t) : Placed P' x kind r k U t := by
  obtain ⟨a, b⟩ := g.step_eq h.1; unfold Placed at *; rw [b]; exact ⟨a, h.2⟩
theorem Grows.replies {u r k x} (h : Replies P u r k x) : Replies P' u r k x := by
  obtain ⟨a, b, c, d⟩ := h; obtain ⟨x, y⟩ := g.step_eq c; obtain ⟨-, z⟩ := g.shown _ a.1
  exact ⟨g.isShown a, z ▸ b, x, by rw [z, y, d]⟩
theorem Grows.opened {u r k} (h : Disclosed P u r k) : Disclosed P' u r k := by
  obtain ⟨x, a, b⟩ := h; exact ⟨x, g.replies a, (g.step_eq a.2.2.1).2 ▸ b⟩
theorem Grows.loose {x r k v U t} (h : Loose P x r k v U t) : Loose P' x r k v U t :=
  ⟨g.placed h.1, (g.step_eq h.1.1).2 ▸ h.2.1, g.isWire h.2.2⟩
theorem Grows.makes {p r side s k x} (h : Makes P p r side s k x) : Makes P' p r side s k x :=
  ⟨h.sizes, ⟨h.xi.1, fun i hi => g.source (h.xi.2 i hi)⟩, ⟨h.inputs.1, fun i hi => ⟨(h.inputs.2 i hi).1, fun w hw => g.input ((h.inputs.2 i hi).2 w hw)⟩⟩,
    ⟨h.set.1, fun w hw => ⟨g.knowers _ ▸ g.wired (h.set.2 w hw).1, (g.op (h.set.2 w hw).1.1.1).trans (h.set.2 w hw).2⟩⟩,
    ⟨h.kept.1, fun w hw => g.output (h.kept.2 w hw)⟩,
    fun e i hi => let ⟨a, l, b, c⟩ := h.dithers e i hi; ⟨g.wired a, l, (g.op a.1.1).trans b, fun y hy => g.source (c y hy)⟩,
    ⟨h.g.1, fun u hu => g.opened (h.g.2 u hu)⟩⟩
theorem Grows.pieced {j w k x} (h : Pieced P j w k x) : Pieced P' j w k x :=
  ⟨h.odd, ⟨h.random.1, fun w hw => g.source (h.random.2 w hw)⟩, ⟨h.inputs.1, fun w hw => g.input (h.inputs.2 w hw)⟩⟩
theorem Grows.lower {p o r s l} (h : Lower P p o r s l) : Lower P' p o r s l := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.carried
  refine ⟨h.runs, ⟨h.nonces.1, fun x hx => g.makes (h.nonces.2 x hx)⟩, ⟨h.blocks.1, fun x hx => g.makes (h.blocks.2 x hx)⟩,
    ⟨a, b, h1, h2, fun i hi => g.given (h3 i hi), h4, fun w hw => g.given (h5 w hw)⟩, ⟨h.dithers.1, fun i hi => g.source (h.dithers.2 i hi)⟩,
    h.masks.1, fun m hm => ?_⟩
  obtain ⟨u, v, w, y⟩ := h.masks.2 m hm
  exact ⟨u, fun j hj => ⟨g.pieced (v j hj).1, g.pieced (v j hj).2⟩, w, fun x hx => let ⟨a, b, c⟩ := y x hx
    ⟨g.source a, g.opened b, (g.shown _ b.choose_spec.1.1.1).2 ▸ c⟩⟩
theorem Grows.factor {k m : ℕ} (e : (nats P.factors.val)[k]? = some m) : (nats P'.factors.val)[k]? = some m := by
  obtain ⟨z, y⟩ := g.factors
  unfold nats at e ⊢
  rw [← y, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem Grows.upper {p o known last s l} (h : Upper P p o known last s l) : Upper P' p o known last s l := by
  refine ⟨⟨h.ties.1, fun t ht => ?_⟩, ⟨h.j.1, fun u hu => ?_⟩, h.w.1, fun w hw => ?_⟩
  · obtain ⟨a, b, c, k, d, e⟩ := h.ties.2 t ht
    obtain ⟨z, y⟩ := g.factors
    refine ⟨g.given a, (g.tie _ b).1, (g.tie _ b).2.trans c, k, d, ?_⟩
    unfold nats at e ⊢
    rw [← y, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  · obtain ⟨a, b⟩ := h.j.2 u hu; exact ⟨g.isShown a, (g.shown _ a.1).2 ▸ b⟩
  · obtain ⟨a, b⟩ := h.w.2 w hw; exact ⟨g.output a, g.ready a.1.1 ▸ b⟩
end

end Refine.NunatakCores.Proof
