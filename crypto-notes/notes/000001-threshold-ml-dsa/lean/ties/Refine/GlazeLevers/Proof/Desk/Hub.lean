import Refine.GlazeLevers.Proof.Desk.Parts
import Refine.GlazeLevers.Proof.Use.Request
/-! # The coordinator opens a round and takes its messages -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open glaze_lasting (error.Abort)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Wire hiding Abort Holds due le
open GlazeLasting (Alike ChanIs chan_absorb outcome need due)
open GlazeLasting.Desk (check_eq' owned_get text_length)
open GlazeLasting.Pool (alike_either alike_err alike_ok check_need engine_err ex_bind rel_some word_at)
open GlazeLasting.Setup.Turns (need_pos need_neg)
open GlazeSamples (Beside.Laws frame spanned)
open GlazeSamples.Desk (rows Square)
open GlazeJoined.Coord (owned_length)
open GlazeLevers.Pool (Ask RequestIs Stage stageOf stage_eq twos_at two_at set_at' rel_set)
set_option linter.unusedSectionVars false

theorem owing_take {g g' : Gather} {j y} (e : g.take j y = .ok g') (few : (g.parties.places (senders g.fields)).Nodup) :
    g'.fields = g.fields ∧ g'.parties = g.parties ∧ g'.owing.length + 1 = g.owing.length := by
  unfold Gather.take check at e
  split at e <;> cases e
  rename_i c
  refine ⟨rfl, rfl, ?_⟩
  have : Gather.owing { g with came := Function.update g.came j (some y) } = g.owing.erase j := by
    rw [List.Nodup.erase_eq_filter (l := g.owing) (few.filter _), Gather.owing, Gather.owing, List.filter_filter]
    exact List.filter_congr fun i _ => by by_cases z : i = j <;> simp [z]
  rw [this, List.length_erase_of_mem c.1]; have := List.length_pos_of_mem c.1; omega
theorem take_ok {g : Gather} {j y} (a : j ∈ g.owing) (b : Fits (g.fields.flatMap (·.sent g.parties j)) y) : ∃ g', g.take j y = .ok g' := by
  unfold Gather.take check; rw [if_pos ⟨a, b⟩]; exact ⟨_, rfl⟩
theorem hands {a : Ask} (r : ℕ) (g : Gather) (hf : g.fields = a.fields r) : Hands g [] := by
  intro f m o held e
  rw [hf, Ask.fields] at m
  exfalso
  cases s : a.stage r <;> by_cases c : a.hashed <;>
    simp [s, c, Plan.fields, GlazeLasting.Plan.field, nonces, plain, commitments] at m <;>
    rcases m with rfl | rfl | rfl <;> cases e

variable [Ext] (w64 : Words64) [Pool.Requests] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Beside.Laws] {p : coordinator.Pool} {a : Ask} {h : Hub} (H : HubIs p a h)
include H
theorem HubIs.size : p.request.set.len.val = a.set.length := by rw [← H.request.set, nats_length]; simp
theorem HubIs.small : h.chain.steps.length ≤ 2 ^ 14 ∧ h.chain.round ≤ 2 ^ 18 ∧ h.round ≤ 2 ^ 19 ∧ h.chain.values a.L ≤ 2 ^ 23 := by
  have := H.chain.2.1.small H.request.layout.good; have := H.chain.2.2.1; have := Ask.multiply_le (a := a); have := H.chain.2.1.values_le H.request.layout.good; omega
theorem HubIs.owing {g} (e : h.gather = some g) : (g.parties.places (senders g.fields)).Nodup ∧ g.owing.length ≤ a.set.length ∧ ∀ j ∈ g.owing, j < a.set.length := by
  obtain ⟨f1, f2, -⟩ := H.gather.2 g e
  have : g.parties.places (senders g.fields) = List.range a.set.length := by rw [f1, Ask.senders_fields, f2, H.channel.2.1]; exact Ask.places_signers
  rw [Gather.owing, this]
  exact ⟨List.nodup_range, (List.length_filter_le ..).trans (by simp), fun j m => List.mem_range.1 (List.mem_filter.1 m).1⟩
include w64
theorem stage_is : p.request.stage p.round ⦃ s => stageOf s = a.stage h.round ⦄ := by
  have := H.small
  exact H.round ▸ Pool.Requests.stage p.round H.request (by rw [H.round]; omega)
theorem open_spec (e1 : h.gather = none) (e2 : h.closed = none) (first : h.round = 0 ∨ h.ch.task = none) (busy : ¬ h.Over) : p.open ⦃ r => HubIs r a (h.opened a) ⦄ := by
  have small := H.small; have q := H.request; have few := q.fits.size; have m := Ask.multiply_le (a := a)
  have s0 : h.sums = none := by by_contra z; exact (H.sums.2 z).1 e1
  have c0 : h.carries = none := by by_contra z; exact (H.carries.2.1 z).1 e1
  have all : heard a (h.opened a) = 0 := by
    simp [heard, Hub.opened, Gather.owing, Ask.senders_fields, H.channel.2.1, show Parties.places ⟨false, a.indices, 0⟩ .signers = _ from Ask.places_signers]
  unfold coordinator.Pool.open
  refine spec_bind (stage_is w64 H) fun s hs => spec_bind (Pool.Requests.fields p.round q (by rw [H.round]; omega)) fun fs hf => ?_
  rw [H.round, ← H.channel.2.1] at hf
  simp only [parties_clone, bind_tc_ok, stage_eq, hs]
  refine spec_bind (gather_new w64.max (p := p.channel.parties) ⟨H.channel.1.parties, H.channel.1.fine⟩ hf) fun G k => ?_
  refine spec_bind (Pₘ := fun x : pool.Request × Option session.Sums => x.1 = p.request ∧ Option.Rel (SumsAre · a.plan a.set.length · 0) x.2 (h.opened a).sums) ?_ ?_
  · split <;> rename_i c
    · have c : a.stage h.round = .upload := of_decide_eq_true c
      refine spec_bind (Plan.Laws.sums p.request.plan _ (q.plan ▸ q.fits.plan) (H.size ▸ few.1) (H.size ▸ few.2)) fun x hx => (spec_ok _).2 ⟨rfl, ?_⟩
      rw [q.plan, H.size] at hx
      simp only [Hub.opened, c, if_true]; exact .some hx
    · have c : a.stage h.round ≠ .upload := fun z => c (decide_eq_true z)
      have := H.sums.1
      exact (spec_ok _).2 ⟨rfl, by simp only [Hub.opened, if_neg c, s0] at this ⊢; cases e : p.sums <;> simp_all⟩
  rintro ⟨_, o⟩ ⟨rfl, ho⟩
  have task : (h.opened a).closed ≠ none ∨ (h.opened a).round ≠ 0 → (h.opened a).ch.task = none := fun z => first.resolve_left (z.resolve_left fun y => y e2)
  have sums : (h.opened a).sums ≠ none → (h.opened a).gather ≠ none ∧ (h.opened a).round = 1 := fun z => ⟨nofun, by
    by_contra n; simp [Hub.opened, mt (Ask.stage_upload (a := a) (r := h.round)).1 n, s0] at z⟩
  have car := H.carries.1
  simp only [Std.uncurry_apply_pair]
  split <;> rename_i c
  · have c : a.stage h.round = .chain := of_decide_eq_true c
    have late := Ask.stage_chain.1 c
    refine spec_bind (Chain.Laws.values H.chain.1 q.layout (by omega)) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ =>
      spec_bind (Chain.Laws.tests H.chain.1).1 fun b hb => ?_
    have vals : Holding v.val (h.opened a).values := by simp [Hub.opened, c, hv, hn, Holding, nats, moulin_core.field.Fp.ZERO]
    have gat : ∀ g ∈ (h.opened a).gather, g.fields = a.fields h.round ∧ g.parties = h.ch.parties ∧ h.closed = none ∧
        (a.stage h.round = .chain → (h.opened a).values.length = h.chain.values a.L) := by rintro _ ⟨⟩; exact ⟨rfl, rfl, e2, fun _ => by simp [Hub.opened, c]⟩
    split <;> rename_i d
    · refine spec_bind (Plan.Laws.carries p.request.plan _ (q.plan ▸ q.fits.plan) (H.size ▸ few.1) (H.size ▸ few.2)) fun x hx => (spec_ok _).2 ?_
      rw [q.plan, H.size] at hx
      have z := hb.1 d; have := H.chain.2.2.1
      exact ⟨q, ⟨H.channel.1, H.channel.2.1, H.channel.2.2.1, task⟩, H.round, H.chain, ⟨.some k, gat⟩, ⟨all ▸ ho, sums⟩,
        ⟨by rw [all]; simp only [Hub.opened, c, z, ne_eq, not_true, if_false, if_true]; exact .some hx, by simp [Hub.opened, c, z]; omega⟩, vals, H.frames, H.closed, fun _ => busy, H.last⟩
    · have z := mt hb.2 d
      exact (spec_ok _).2 ⟨q, ⟨H.channel.1, H.channel.2.1, H.channel.2.2.1, task⟩, H.round, H.chain, ⟨.some k, gat⟩, ⟨all ▸ ho, sums⟩,
        ⟨by simp [Hub.opened, c, z], by have := H.chain.2.2.1; simp [Hub.opened, c, z]; omega⟩, vals, H.frames, H.closed, fun _ => busy, H.last⟩
  · have c : a.stage h.round ≠ .chain := fun z => c (decide_eq_true z)
    exact (spec_ok _).2 ⟨q, ⟨H.channel.1, H.channel.2.1, H.channel.2.2.1, task⟩, H.round, H.chain, ⟨.some k, by rintro _ ⟨⟩; exact ⟨rfl, rfl, e2, fun z => absurd z c⟩⟩,
      ⟨all ▸ ho, sums⟩, ⟨by simp only [Hub.opened, if_pos c, c0] at car ⊢; cases e : p.carries <;> simp_all, by have := mt Ask.stage_chain.2 c; simp [Hub.opened, c, c0]; omega⟩, by simpa [Hub.opened, c] using H.values, H.frames, H.closed,
      fun _ => busy, H.last⟩
omit H in
theorem gathered_spec {G g} (k : GatherIs G g) (j : Usize) (y : Slice U8) : coordinator.gathered (some G) j y ⦃ r => match g.take j.val (bytes y.val) with
    | .ok g' => ∃ G', r = (.Ok (), some G') ∧ GatherIs G' g' | .error e => r = (.Err (.Engine e), some G) ⦄ := by
  unfold coordinator.gathered
  refine spec_bind (gather_take w64.max k j y) ?_
  rintro ⟨r, G'⟩ hr
  cases e : g.take j.val (bytes y.val) <;> rw [e] at hr
  · obtain ⟨rfl, rfl⟩ : r = .Err _ ∧ G' = G := hr
    simp only [plumb, branch_err, engine_err]; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, k'⟩ : r = .Ok () ∧ GatherIs G' _ := hr
    simp only [plumb, branch_ok]; exact (spec_ok _).2 ⟨_, rfl, k'⟩
/-- The state after a message, with the sums of one more list. -/
theorem HubIs.took {G' g g' j y} (e : h.gather = some g) (t : g.take j y = .ok g') (k : GatherIs G' g') {S s C c V v Fr fr}
    (hs : Option.Rel (SumsAre · a.plan a.set.length · (heard a h + 1)) S s ∧ (s ≠ none → h.sums ≠ none))
    (hc : Option.Rel (CarriesAre · a.plan a.set.length · (heard a h + 1)) C c ∧ (c ≠ none ↔ h.carries ≠ none)) (hv : Holding V.val v ∧ v.length = h.values.length)
    (hf : rows Fr.val = fr ∧ Square a.set.length fr) :
    HubIs { p with gather := some G', sums := S, carries := C, values := V, frames := Fr } a { h with gather := some g', sums := s, carries := c, values := v, frames := fr } := by
  obtain ⟨o1, o2, -⟩ := H.owing e
  obtain ⟨t1, t2, t3⟩ := owing_take t o1
  obtain ⟨f1, f2, f3, f4⟩ := H.gather.2 g e
  have more : heard a { h with gather := some g', sums := s, carries := c, values := v, frames := fr } = heard a h + 1 := by simp [heard, e]; omega
  exact ⟨H.request, ⟨H.channel.1, H.channel.2.1, H.channel.2.2.1, H.channel.2.2.2⟩, H.round, H.chain,
    ⟨.some k, by rintro _ ⟨⟩; exact ⟨t1.trans f1, t2.trans f2, f3, fun z => hv.2.trans (f4 z)⟩⟩, ⟨more ▸ hs.1, fun z => ⟨nofun, (H.sums.2 (hs.2 z)).2⟩⟩,
    ⟨more ▸ hc.1, hc.2.trans (H.carries.2.trans (by simp [e]))⟩, hv.1, hf, H.closed, fun _ => H.busy (.inl (by simp [e])), H.last⟩
omit H w64 in
/-- Both take the message, or both refuse it and nothing changes. -/
def Taken (p : coordinator.Pool) (a : Ask) (r : core.result.Result Unit error.Abort × coordinator.Pool) : Except error.Abort Hub → Prop
  | .ok h => r.1 = .Ok () ∧ HubIs r.2 a h | .error e => r = (.Err e, p)
theorem take_spec (j : Usize) (y : Slice U8) (ly : y.length < 2 ^ 32) : p.take j y ⦃ r => Taken p a r (h.taken a j.val (bytes y.val)) ⦄ := by
  have w : Wide := w64.max; have big := w64.max
  have q := H.request; have few := q.fits.size; have small := H.small; have mul := Ask.multiply_le (a := a)
  have ly : y.val.length < 2 ^ 32 := ly
  have g1 := H.gather.1
  have no (e : error.Abort) : (ok (.Err e, p) : Result (core.result.Result Unit error.Abort × coordinator.Pool)) ⦃ r => Taken p a r (.error e) ⦄ := (spec_ok _).2 rfl
  unfold coordinator.Pool.take Hub.taken
  generalize eG : p.gather = G at g1; generalize eg : h.gather = g at g1
  cases g1 with
  | none =>
    simp only [coordinator.owes, ite_self, check_eq', bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]
    exact no _
  | @some G g k =>
  obtain ⟨f1, f2, f3, f4⟩ := H.gather.2 g eg
  have hd : heard a h ≤ 32 := by unfold heard; omega
  simp only [due, Option.elim, ok_bind]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ j.val < a.set.length ∧ j.val ∈ g.owing) ?_ fun b hb => ?_
  · split <;> rename_i c
    · have c : j.val < a.set.length := by rw [← H.size]; exact c
      unfold coordinator.owes
      refine spec_bind (gather_owing w k) fun v hv => ?_
      rw [contains_eq _ (fun _ _ => by simp), ← hv]
      exact (spec_ok _).2 (by simp [c, nats]; exact ⟨fun m => ⟨j, m, rfl⟩, fun ⟨x, m, e⟩ => UScalar.eq_of_val_eq e ▸ m⟩)
    · exact (spec_ok _).2 ⟨nofun, fun z => absurd (show j < p.request.set.len by rw [← H.size] at z; exact z.1) c⟩
  rw [check_eq']
  cases b with
  | false => rw [need_neg (mt hb.2 nofun)]; simp only [bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]; exact no _
  | true =>
  obtain ⟨hj, owes⟩ := hb.1 rfl
  rw [need_pos ⟨hj, owes⟩]
  simp only [if_true, bind_tc_ok, branch_ok, ok_bind]
  have s1 := H.sums.1; have c1 := H.carries.1
  generalize eS : p.sums = S at s1; generalize es : h.sums = s at s1
  cases s1 with
  | @some S s hs =>
    have one := (H.sums.2 (by simp [es])).2
    have c0 : h.carries = none := by by_contra z; have := (H.carries.2.1 z).2; omega
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    unfold coordinator.Pool.take_upload
    refine spec_bind (Pool.Requests.fields p.round q (by rw [H.round]; omega)) fun fs hfs => ?_
    rw [H.round, ← f1, ← H.channel.2.1, ← f2] at hfs
    have hp : PartiesAre p.channel.parties g.parties := ⟨f2 ▸ H.channel.1.parties, k.fine⟩
    refine spec_bind (sent_by_spec hp (fs := fs.deref) (by simpa using hfs)) fun v hv => ?_
    have forms := fun f hf => Field.Fine.forms w k.fine (hfs.fine f hf) j.val
    have vl : len (formsOf v.deref.val) ≤ 2 ^ 60 := by rw [deref_val, hv, len_flatMap]; exact fields_sum hfs.few fun f m => (forms f m).2.1
    have fine : ∀ f ∈ formsOf v.deref.val, f.Fine := fun x hx => by
      obtain ⟨f, m, hx⟩ := List.mem_flatMap.1 (by simpa [hv] using hx); exact (forms f m).1 x (by simp [hx])
    refine spec_bind (len_ok w fine vl) fun n hn => ?_
    have sent := (Plan.Laws.lengths p.request.plan p.request.set.len 0#usize (q.plan ▸ q.fits.plan) (H.size ▸ few.1) (H.size ▸ few.2) (by rw [H.size]; simp; omega)).1
    rw [q.plan] at sent
    have most := (Plan.small q.fits.plan few.2 0).1
    refine spec_bind sent fun i hi => spec_bind (Usize.add_spec (by omega)) fun m hm => ?_
    rw [deref_val, hv] at hn
    rw [← hn, ← hi, ← hm]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ m.val ≤ (bytes y.val).length ∧ Fits (g.fields.flatMap (·.sent g.parties j.val)) ((bytes y.val).take n.val)) ?_ fun b hb => ?_
    · split <;> rename_i c
      · have c : m.val ≤ y.val.length := by simpa using c
        step as ⟨t, t1, t2⟩
        refine spec_mono (fits_spec fine (by omega) t) fun b hb => ?_
        rw [hb, deref_val, hv, t1]; simp [c, List.slice, bytes_take]
      · exact (spec_ok _).2 ⟨nofun, fun z => absurd (by simpa using z.1) c⟩
    rw [check_eq']
    cases b with
    | false => rw [need_neg (mt hb.2 nofun)]; simp only [bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]; exact no _
    | true =>
    obtain ⟨inside, fit⟩ := hb.1 rfl
    rw [need_pos ⟨inside, fit⟩]
    rw [bytes_length] at inside
    simp only [if_true, bind_tc_ok, branch_ok, ok_bind]
    step as ⟨t, t1, t2⟩
    refine spec_bind (Usize.sub_spec (by rw [H.size]; simp; omega)) fun u hu => spec_bind (Beside.Laws.spans t u (by simp at t2 ⊢; omega)) fun o ⟨o1, o2⟩ => ?_
    have hu : u.val = a.set.length - 1 := by rw [← H.size]; simpa using hu.1
    rw [← hu, ← bytes_drop, ← t1, ← o1]
    cases o with
    | none => simp only [core.option.Option.ok_or, branch_err, residual_err, bind_tc_ok]; exact no _
    | some x =>
    obtain ⟨lx, sp⟩ := o2 x rfl
    simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, eS, Option.map_some]
    step as ⟨z, z1, z2⟩
    refine spec_bind (Plan.Laws.takeSamples z hs (by omega)) ?_
    rintro ⟨b, S'⟩ took
    rw [show ((bytes y.val).take m.val).drop n.val = bytes z.val by rw [z1]; simp [List.slice, bytes_take, bytes_drop, List.drop_take]]
    cases et : s.take (bytes z.val) <;> rw [et] at took
    · cases took
      simp only [plumb, check_eq', Bool.false_eq_true, if_false, branch_err, residual_err, ← eS]; exact no _
    obtain ⟨rfl, hs'⟩ := took
    simp only [plumb, check_eq', if_true, branch_ok, eG]
    step as ⟨f, g1, g2⟩
    obtain ⟨g', eg'⟩ := take_ok owes fit
    have ef : bytes f.val = (bytes y.val).take n.val := by rw [g1]; simp [List.slice, bytes_take]
    refine spec_bind (gathered_spec w64 k j f) fun r hr => ?_
    rw [ef, eg'] at hr
    obtain ⟨G', rfl, k'⟩ := hr
    simp only [plumb, branch_ok, Hub.gathered, eg', Except.mapError, ok_bind]
    step as ⟨t', u1, u2⟩
    refine spec_bind (keep_frames_spec w64 p.frames.slice j t' x.deref (n := a.set.length) ((show rows p.frames.slice.val = _ from H.frames.1) ▸ H.frames.2) (fun _ => ⟨hj, by simp; omega⟩) (by simp at u2; omega)
      (by rw [u1, ← t1]; simpa using sp)) fun fr ⟨r1, r2⟩ => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [deref_val, u1, ← t1, show rows p.frames.slice.val = h.frames from H.frames.1] at r2
    exact H.took w64 eg eg' k' ⟨.some hs', fun _ => by simp [es]⟩ ⟨by rw [c0] at c1 ⊢; cases e : p.carries <;> simp_all, .rfl⟩ ⟨H.values, rfl⟩ ⟨r2, r2 ▸ r1⟩
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    refine spec_bind (stage_is w64 H) fun st hst => ?_
    have ne : core.cmp.PartialEq.ne.trait_default pool.Stage.Insts.CoreCmpPartialEqStage st pool.Stage.Chain = ok (decide (a.stage h.round ≠ .chain)) := by
      rw [← hst]; cases st <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, stage_eq, stageOf]
    rw [ne, bind_tc_ok]
    by_cases c : a.stage h.round = .chain
    swap
    · have c0 : h.carries = none := by by_contra z; exact c (Ask.stage_chain.2 (H.carries.2.1 z).2.ge)
      simp only [c, ne_eq, not_false_eq_true, decide_true, if_true, Hub.gathered]
      refine spec_bind (gathered_spec w64 k j y) fun r hr => ?_
      cases e : g.take j.val (bytes y.val) <;> rw [e] at hr
      · subst hr; simp only [plumb, ← eG, ← eS]; exact no _
      obtain ⟨G', rfl, k'⟩ := hr
      exact (spec_ok _).2 ⟨rfl, H.took w64 eg e k' ⟨.none, nofun⟩ ⟨by rw [c0] at c1 ⊢; cases e : p.carries <;> simp_all, .rfl⟩ ⟨H.values, rfl⟩ H.frames⟩
    simp only [c, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
    have lv := f4 c; have lp := H.values.size_eq
    unfold coordinator.Pool.take_values
    refine spec_bind (vector_values _) fun form hform => ?_
    rw [show p.values.len.val = h.values.length by simp [lp]] at hform
    have forms : formsOf (Array.make 1#usize [form]).to_slice.val = [.mod Moulin.P h.values.length] := by simp [formsOf, hform]
    have el : len [Form.mod Moulin.P h.values.length] = (44 * h.values.length + 7) / 8 := by simp [len, Form.len, Form.mod, bitsOf_P, mul_comm]
    have some' : p.carries.isSome = h.carries.isSome := by generalize p.carries = u, h.carries = v at c1; cases c1 <;> rfl
    refine spec_bind (Pₘ := fun n : Usize => n.val = (if h.carries.isSome then a.plan.sentBits a.set.length else 0) ∧ n.val ≤ 2 ^ 30) ?_ fun n ⟨hn, ln⟩ => ?_
    · rw [show core.option.Option.is_some p.carries = h.carries.isSome from some']
      split
      · have := (Plan.Laws.lengths p.request.plan p.request.set.len 0#usize (q.plan ▸ q.fits.plan) (H.size ▸ few.1) (H.size ▸ few.2) (by rw [H.size]; simp; omega)).2.2.2.1
        rw [q.plan, H.size] at this
        exact spec_mono this fun n hn => ⟨hn, hn ▸ (Plan.small q.fits.plan few.2 0).2.2.2.1⟩
      · exact (spec_ok _).2 (by simp)
    simp only [plumb]
    refine spec_bind (len_spec (by rw [forms]; simp [Form.mod, bitsOf_P]; omega) (by rw [forms, el]; omega)) fun i hi => spec_bind (Usize.add_spec (by rw [hi, forms, el]; omega)) fun m hm => ?_
    rw [forms, el] at hi
    rw [← hn, ← hi]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (bytes y.val).length = n.val + i.val ∧ Fits [.mod Moulin.P h.values.length] ((bytes y.val).drop n.val)) ?_ fun b hb => ?_
    · split <;> rename_i d
      · have d : y.val.length = n.val + i.val := by rw [← hm, ← d]; simp
        step as ⟨t, t1, t2⟩
        refine spec_mono (fits_spec (by rw [forms]; simpa using Pool.mod_fine (by omega)) (by rw [forms, el]; omega) t) fun b hb => ?_
        rw [hb, forms, t1, bytes_drop]; simp [d]
      · exact (spec_ok _).2 ⟨nofun, fun z => absurd (UScalar.eq_of_val_eq (by simpa [hm] using z.1)) d⟩
    rw [check_eq']
    cases b with
    | false => rw [need_neg (mt hb.2 nofun)]; simp only [bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]; exact no _
    | true =>
    obtain ⟨ey, fit⟩ := hb.1 rfl
    rw [need_pos ⟨ey, fit⟩]
    rw [bytes_length] at ey
    simp only [if_true, bind_tc_ok, branch_ok, ok_bind]
    step as ⟨t, t1, t2⟩
    rw [show (bytes y.val).take n.val = bytes t.val by rw [t1]; simp [List.slice, bytes_take]]
    refine spec_bind (Pₘ := fun r : Bool × coordinator.Pool => match h.carries.mapM (·.take (bytes t.val)) with
      | none => r = (false, p)
      | some c => ∃ C, r = (true, { p with carries := C }) ∧ Option.Rel (CarriesAre · a.plan a.set.length · (heard a h + 1)) C c ∧ (c ≠ none ↔ h.carries ≠ none)) ?_ fun r hr => ?_
    · unfold coordinator.Pool.take_bits
      generalize eC : p.carries = C at c1; generalize h.carries = x at c1
      cases c1 with
      | none => exact (spec_ok _).2 ⟨none, by rw [← eC], .none, .rfl⟩
      | @some C x hc =>
        refine spec_bind (Plan.Laws.takeBits t hc (by omega)) ?_
        rintro ⟨b, C'⟩ took
        cases et : x.take (bytes t.val) <;> rw [et] at took
        · cases took; exact (spec_ok _).2 (by simp [Option.mapM, et, ← eC])
        · obtain ⟨rfl, hc'⟩ := took; exact (spec_ok _).2 (by simp only [Option.mapM, et]; exact ⟨_, rfl, .some hc', by simp⟩)
    cases ec : h.carries.mapM (·.take (bytes t.val)) <;> rw [ec] at hr
    · subst hr; simp only [plumb, check_eq', Bool.false_eq_true, if_false, branch_err, residual_err]; exact no _
    obtain ⟨C, rfl, hc⟩ := hr
    obtain ⟨g', eg'⟩ := take_ok (y := []) owes (by rw [f1, Ask.fields_chain (Ask.stage_chain.1 c)]; exact ⟨rfl, .nil⟩)
    simp only [plumb, check_eq', if_true, branch_ok, eG]
    refine spec_bind (gathered_spec w64 k j _) fun r hr => ?_
    rw [show bytes (Std.Array.empty U8).to_slice.val = [] from rfl, eg'] at hr
    obtain ⟨G', rfl, k'⟩ := hr
    simp only [plumb, branch_ok, Hub.gathered, eg', Except.mapError, ok_bind]
    step as ⟨t', u1, u2⟩
    refine spec_bind (read_into_p t' (v := []) rfl (by simp at u2; omega) (by simp)) fun u hu => ?_
    rw [u1, bytes_drop, List.nil_append] at hu
    have lu := (pack_read count_P fit).1
    exact spec_bind (add_values_spec w64 p.values u H.values hu lu.symm) fun v hv => (spec_ok _).2
      ⟨rfl, eS ▸ H.took w64 eg eg' k' ⟨.none, nofun⟩ hc ⟨hv, by simp [lu]⟩ H.frames⟩

end Refine.GlazeLevers.Desk
