import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Terms
import Refine.SeedEngine.Statement.Bundle
/-! # Plans on fields: the rules in their short form -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan}

instance : Coe (OnFields P) (Plain P) := ⟨OnFields.toPlain⟩
def NodeF (P : Plan) (w : ℕ) : Prop :=
  let n := node P w
  let same (a : Wire) := Feeds P w a.val ∧ (node P a.val).count = n.count
  let pub (p : Public) := IsShown P p.val .Bit n.count.val ∧ (shown P p.val).ready.val ≤ n.ready.val
  PlainRing n.ring ∧ 0 < n.count.val ∧ n.count.val < cap ∧ n.slot.val < P.terms.slots.val ∧ match n.op with
  | .Drawn r a => r.val < P.regions.val.length ∧ a.val + pieces n ≤ (region P r.val).len.val ∧ n.ready.val = 0 ∧
      n.slot = (region P r.val).slot ∧ (region P r.val).unit = if n.ring = .Bit ∨ n.ring = .K then .Word else .String
  | .Given | .Shown => True
  | .OfSet U => n.ring = .Bit ∧ U.val < 2 ^ P.terms.n.val ∧ n.known.val = 2 ^ P.terms.n.val - 1 - U.val
  | .Xor a b => n.ring = .Bit ∧ same a ∧ same b
  | .Not a => n.ring = .Bit ∧ same a
  | .And a p | .Flip a p => n.ring = .Bit ∧ same a ∧ pub p
  | .Sum l _ => n.ring = .Bit ∧ l.val ≠ [] ∧ ∀ a ∈ l.val, same a
  | .Concat l => n.ring = .Bit ∧ (l.val.map (·.2.2.val)).sum = n.count.val ∧
      ∀ x ∈ l.val, Feeds P w x.1.val ∧ x.2.1.val + x.2.2.val ≤ (node P x.1.val).count.val
  | .Zero => n.ring = .Bit
  | _ => False
def FormF (P : Plan) (f : Form) (ring : Ring) (count : ℕ) : Prop :=
  f.star = none ∧ f.products.val.length < cap ∧ ∀ w ∈ formWires f, IsWire P w ring count
def StepF (P : Plan) (p : ℕ) : Prop :=
  let s := step P p
  let c := s.count.val
  let masked := ∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (node P o.val).op = .Shown ∧ (node P o.val).ready = s.round
  let open' := s.mask = none ∧ s.out = none ∧ s.public.isSome
  PlainRing s.ring ∧ 0 < c ∧ c < cap ∧ 1 ≤ s.round.val ∧ s.round.val ≤ rounds P ∧ s.senders.val ≠ 0 ∧
  s.senders.val &&& preparers P = s.senders.val ∧ s.slot.val < P.terms.slots.val ∧
  s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧
  (∀ a ∈ s.mask, IsWire P a.val s.ring c ∧ ∃ r i, (node P a.val).op = .Drawn r i) ∧ (∀ o ∈ s.out, IsWire P o.val s.ring c) ∧
  (∀ u ∈ s.public, IsShown P u.val s.ring c ∧ (shown P u.val).ready = s.round) ∧
  (∀ f ∈ s.form, FormF P f s.ring c ∧ formWires f ≠ [] ∧ ∀ w ∈ formWires f, (node P w).ready.val < s.round.val) ∧
  (∀ k ∈ s.packed, k = s.slot ∧ 1 < P.terms.slots.val ∧ s.senders.val = preparers P ∧ s.form.isSome ∧ (s.ring = .Bit ∨ s.ring = .Residue) ∧
    (s.kind = .Kept ∨ s.kind = .Open)) ∧
  (∀ v ∈ s.voids, ∃ k, s.kind = .Cut k) ∧ match s.kind with
  | .Input j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ masked
  | .Note j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ s.ring = .Residue ∧ open'
  | .Kept => masked ∧ (s.form = none → s.ring ≠ .Bit)
  | .Open => open' ∧ (s.form = none → s.ring ≠ .Bit)
  | .Loose t => t.val ∈ allTargets P ∧ (s.ring = .K ∨ s.ring = .F) ∧ s.form = none ∧ s.mask.isSome ∧ s.out = none ∧ s.public = none
  | .Sum => s.ring = .Residue ∧ s.form = none ∧ open'
  | .Cut k => s.ring = .Residue ∧ s.form = none ∧ open' ∧ 0 < k.group.val ∧ k.group.val ∣ c ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧
      k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13 ∧ ∃ v ∈ s.voids, IsShown P v.val .Bit (c / k.group.val * (members s.senders.val).card)
theorem reads_plain {f : Form} (h : f.star = none) : reads f = formWires f := by simp [reads, starWires, h]
theorem FormOk.fields {f ring c} (h : FormOk P f ring c) (hr : PlainRing ring) : FormF P f ring c := ⟨Terms.no_star h hr, h.2⟩

namespace OnFields
variable (h : OnFields P) {w p r : ℕ}
include h
theorem node_ring (hw : w < P.nodes.val.length) : PlainRing (node P w).ring := h.fields.1 _ (node_eq hw ▸ List.getElem_mem hw)
theorem step_ring (hp : p < P.steps.val.length) : PlainRing (step P p).ring := h.fields.2.1 _ (step_eq hp ▸ List.getElem_mem hp)
theorem line_ring (hp : p < P.lines.val.length) : PlainRing (line P p).ring := h.fields.2.2.2.1 _ (line_eq hp ▸ List.getElem_mem hp)
theorem unit (hr : r < P.regions.val.length) : (region P r).unit = .Word ∨ (region P r).unit = .String :=
  h.fields.2.2.2.2.1 _ (region_eq hr ▸ List.getElem_mem hr)
theorem nodesF (w) (hw : w < P.nodes.val.length) : NodeF P w := by
  obtain ⟨-, a, b, c, d⟩ := h.toRegular.nodes w hw
  have ring := h.node_ring hw
  refine ⟨ring, a, b, c, ?_⟩
  cases e : (node P w).op <;> simp only [e] at d ⊢ <;> try exact d
  · refine ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1.resolve_right fun c => by rcases ring with q | q | q | q <;> simp [c] at q, ?_⟩
    have := d.2.2.2.2
    rcases ring with q | q | q | q <;> simpa only [q, FitsUnit] using this
  · have := h.unit d.1
    rcases d.2.2.2.2.2 with ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ <;> simp [q] at this
  · obtain ⟨k, q⟩ := d.2.2.1
    exact ((h.node_ring (d.2.1.trans hw)).narrow k).1 q
  · exact h.simple.picks.1 _ (node_eq hw ▸ List.getElem_mem hw) _ _ e
theorem bare (hp : p < P.steps.val.length) : (step P p).dot = none ∧ (step P p).inner = none ∧ (step P p).parts.val = [] ∧ (step P p).also.val = [] :=
  h.simple.steps _ (step_eq hp ▸ List.getElem_mem hp)
theorem also (p : ℕ) : (step P p).also.val = [] := by
  by_cases hp : p < P.steps.val.length
  · exact (h.bare hp).2.2.2
  · rw [step, getElem!_neg P.steps.val p hp]; rfl
theorem no_picks (hp : p < P.publics.val.length) : ¬ IsPicks (shown P p) := h.simple.picks.2 _ (shown_eq hp ▸ List.getElem_mem hp)
theorem stepsF (p) (hp : p < P.steps.val.length) : StepF P p := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, -, -, -, -, m, o, u, f, k, v, d⟩ := h.toRegular.steps p hp
  obtain ⟨a8, a9, a10, a11⟩ := h.bare hp
  have ring := h.step_ring hp
  have short : (step P p).ring ≠ .Short := fun e => by simp [e, PlainRing] at ring
  refine ⟨ring, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun a ha => ⟨(m a ha).1, (m a ha).2.resolve_right fun ⟨b, e⟩ => ?_⟩, o, u,
    fun g hg => ⟨(f g hg).1.fields ring, (f g hg).2.1 a8, fun w hw => (f g hg).2.2 w (List.mem_append_left _ (List.mem_append_left _ hw))⟩,
    fun s hs => ?_, v, by simp only [short, h.kind.1, Option.isSome_none, Bool.false_eq_true, and_false, or_false] at d; exact d⟩
  · simpa only [e] using (h.nodesF _ (m a ha).1.1).2.2.2.2
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := k s hs
    exact ⟨b1, b2, b3, b4, b5.imp_right (·.resolve_right (·.elim (fun ⟨n, e⟩ => (ring.narrow n).1 e) short)), b6⟩
theorem no_star (hp : p < P.steps.val.length) {f} (e : (step P p).form = some f) : f.star = none :=
  ((h.stepsF p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f e).1.1
theorem publicsF (p) (hp : p < P.publics.val.length) : PlainRing (shown P p).ring ∧ (shown P p).count.val < cap :=
  ⟨h.fields.2.2.1 _ (shown_eq hp ▸ List.getElem_mem hp), (h.toRegular.publics p hp).2⟩
theorem ringsF : P.folds.val ≠ [] ∧ (P.folds.val.map (·.ring)).Sublist [.K, .F] := ⟨(h.toRegular.in_batch h.simple.batch).2, h.fields.2.2.2.2.2⟩
theorem rings_whole {x : Ring} (hx : x ∈ checkRings P) : x = .K ∨ x = .F := by simpa using h.ringsF.2.subset hx
theorem rings_le : (checkRings P).length ≤ 2 := h.ringsF.2.length_le
theorem each : eachBytes (checkRings P) = 32 * (checkRings P).length := by
  rw [eachBytes, List.map_congr_left (g := fun _ => 32) fun x hx => by rcases h.rings_whole hx with rfl | rfl <;> rfl]; simp [mul_comm]
theorem packed (hp : p < P.steps.val.length) {k : Usize} (e : (step P p).packed = some k) :
    k = (step P p).slot ∧ k.val < P.terms.slots.val ∧ 1 < P.terms.slots.val ∧ ((step P p).ring = .Bit ∨ (step P p).ring = .Residue) :=
  let ⟨a, b, c, _⟩ := h.toRegular.packed hp e
  ⟨a, b, c, ((h.stepsF p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k e).2.2.2.2.1⟩
theorem no_short (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : bundle P r .Short = 0 :=
  h.toRegular.bundle_none fun p hp e => by simpa [e, PlainRing] using h.step_ring ((h.toRegular.mem_places h1 h2).1 hp).1
theorem pointsAt (hp : p < P.steps.val.length) (x f) : pointsAt x (step P p) f = evaluate x (step P p).ring (step P p).count.val f := by
  rw [Batch.pointsAt, (h.bare hp).1]; rfl
theorem dotWires (hp : p < P.steps.val.length) : dotWires (step P p) = [] := by simp [Batch.dotWires, (h.bare hp).1]
theorem ringBundles (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : ringBundles P r = [] := by
  rw [Batch.ringBundles, List.filter_eq_nil_iff.2 fun n _ => by
    rw [h.toRegular.bundle_none (ring := zRing n) fun p hp e => (((h.step_ring ((h.toRegular.mem_places h1 h2).1 hp).1).narrow _).1 e).elim]; simp]
  rfl
theorem bundled (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : bundled P r = bundledFirst P r := by simp [Batch.bundled, h.ringBundles h1 h2, ringBundled]
theorem ringBytes (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (k x g) : ringBundleBytes k P x r g = [] := by simp [ringBundleBytes, h.ringBundles h1 h2]
theorem packedStars (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (x) : packedStars P x r = [] := by simp [Batch.packedStars, h.ringBundles h1 h2]
theorem keptStar (hp : p < P.steps.val.length) (x) : keptStar x (step P p) = [] := by
  unfold Batch.keptStar; split
  · exact (((h.step_ring hp).narrow _).1 ‹_›).elim
  · rfl
end OnFields

end Refine.SeedEngine.Batch
