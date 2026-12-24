import Refine.MoulinHelped.Proof.Coordinator.Consistent
import Refine.MoulinHelped.Proof.Coordinator.OnlineModel
open Common MoulinMajority MoulinHelped
/-! # One turn of the coordinator in an online phase, up to the follower's round -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Helped.Sign
variable {G : Setup} (X : Tables) {l : Link G} {f : MoulinHelped.Field G} {F : Form} {S : List (Party G)} {w : Words G} {ms : Messages}
  {s : coordinator.Online} {b : sign.Batch} {c : Outgoing G OutputShares} {due : Option Vals}

/-- The coordinator's link l and the follower's link l' agree in all that a round reads. -/
structure Near (l l' : Link G) : Prop where
  (t : l.task = l'.task) (party : l.party = l'.party) (n : l.n = l'.n) (start : l.start = l'.start) (attempts : l.attempts = l'.attempts)
  (fields : l.fields = l'.fields)
theorem Near.ok {l' : Link G} (h : Near l l') (u : RoundOk l') : RoundOk l := by
  obtain ⟨a, -, e, d, -, g⟩ := h
  exact { sound := a ▸ u.sound, few := g ▸ u.few, nodup := g ▸ u.nodup, senders := by rw [a, g]; exact u.senders
          targets := by rw [a, g]; exact u.targets, once := g ▸ u.once, small := by rw [a, g, e]; exact u.small
          spread := by rw [a, g]; exact u.spread, sums := by rw [a, g]; exact u.sums, rounds := by rw [g, e, d]; exact u.rounds }
theorem Near.cut {l' : Link G} (h : Near l l') (x y : Bytes) : l.cut x y = l'.cut x y := by rw [cut_eq, cut_eq, h.t, h.fields, h.party]
/-- The steps of a turn after its tests, on the first field c, the cuts, the opened values and the bytes to keep. -/
def rest [X : moulin_majority.Ext] (s : coordinator.Online) (b : sign.Batch) (c : wire.Field) (fields : alloc.vec.Vec wire.Field) (cuts : alloc.vec.Vec wire.Cut)
    (values kept : alloc.vec.Vec U8) : Result (Turned coordinator.Online (alloc.vec.Vec (alloc.vec.Vec U8))) := do
  let tell ← wire.Route.Insts.CoreCmpPartialEqRoute.eq c.route .Tell
  if tell then
    let ch ← channel.Channel.close s.follower.ch
    let z ← pack.read_values field.Fq.Insts.Moulin_coreFieldScalar values.deref
    let v ← sign.Signing.signatures { s.follower with ch := ch } b z.deref
    let out ← wire.Reply.Insts.CoreDefaultDefault.default
    ok (.Ok (.Done v out), { s with follower := { s.follower with ch := ch }, due := kept })
  else
    let none₁ ← Std.lift (Array.to_slice (Std.Array.empty _))
    let none₂ ← Std.lift (Array.to_slice (Std.Array.empty _))
    let out ← wire.reply fields.deref s.follower.ch.group cuts.deref none₁ none₂
    let y ← out.shared
    let (r, s') ← sign.Signing.round s.follower b y.deref
    match r with
    | .Ok _ =>
      let n ← coordinator.Online.live { s with follower := s', due := kept }
      if n = 0#usize then ok (.Ok (.Done (alloc.vec.Vec.new _) out), { s with follower := s', due := kept })
      else ok (.Ok (.Reply out), { s with follower := s', due := kept })
    | .Err a => ok (.Err (.Abort a), { s with follower := s', due := kept })
/-- What the tests of a turn need of the state s, which waits on the link l for the one field f. -/
structure Front (s : coordinator.Online) (S : List (Party G)) (l : Link G) (f : MoulinHelped.Field G) (F : Form) (c : Outgoing G OutputShares) (due : Option Vals)
    (y : Bytes) : Prop where
  (ok : RoundOk l) (single : Single l f F c) (group : GroupIs s.follower.ch.group l.task) (fields : FieldsAre { l with picks := y } s.follower.ch.fields.val)
  (set : SetIs s.set.deref l.task S) (due : DueIs l.task F (bytes s.due.val) due)
theorem Front.turn {y₀} (h : Front s S l f F c due y₀) (hw : Hears l.task ms w) {Q} (found : ∀ y Y s', Tells l.task y Y →
      (if (formal l w S).Nonempty then Y = formal l w S else lateRound X l c due (cutAll l w) = .found Y) → Q (.Err (.Found y), s'))
    (passed : ¬ (formal l w S).Nonempty → ∀ c₀ fields cuts values kept a, FieldIs { l with picks := y₀ } c₀ f → fields.val = s.follower.ch.fields.val →
      CutsAre l cuts.val (cutAll l w) → (¬ ∃ j ∈ l.task.partyList, ∃ e ∈ due, MoulinHelped.unpack F (entryOf (cutAll l w j) 0) ≠ codeword l.task.f e (G.point j)) →
      fit G.point l.task.parties l.task.f (fun j => MoulinHelped.unpack F (entryOf (cutAll l w j) 0)) = some a → bytes values.val = MoulinHelped.pack F (a 0) →
      cut (Form.span F) (a 0) = a 0 → bytes kept.val = keptOf l.task f (a 0) → rest (X := X.ext) s b c₀ fields cuts values kept ⦃ Q ⦄) :
    coordinator.Online.turn (X := X.ext) s b ms ⦃ Q ⦄ := by
  have h0 : l.fields[0]? = some f := by rw [h.single.fields]; rfl
  have ok' : RoundOk { l with picks := y₀ } := Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h.ok
  unfold coordinator.Online.turn channel.Channel.impl.fields
  rw [bind_tc_ok]
  refine spec_bind (to_vec_any _ field_clone _) fun fields ef => ?_
  rw [deref_val] at ef
  rw [group_clone, bind_tc_ok]
  refine spec_bind (take_spec ok' h.single.caps (by rw [deref_val, ef]; exact h.fields) h.group h.set hw) fun r hr => ?_
  change if (formal l w S).Nonempty then ∃ f, r = .Err (.Found f) ∧ Tells l.task f (formal l w S)
    else ∃ cuts : alloc.vec.Vec wire.Cut, r = .Ok cuts ∧ CutsAre l cuts.val (cutAll l w) at hr
  split_ifs at hr with e
  · obtain ⟨y, rfl, hy⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 (found y _ _ hy (if_pos e ▸ rfl))
  obtain ⟨cuts, rfl, hc⟩ := hr
  obtain ⟨n0, hf⟩ := forall₂_at (ef ▸ h.fields) h0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨c₀, e₀⟩
  rw [← e₀] at hf
  refine spec_bind (consistent_spec ok' h.set.plain h0 hf h.group h.single.valued h.single.senders h.single.form h.single.one
    h.single.small (m := cutAll l w) (by rwa [deref_val]) h.due) ?_
  rintro ⟨r, kept⟩ hr
  have lr := h.single.round X due w
  dsimp only at hr lr
  have bad {y Y} (a : r = .Err (.Found y)) (u : Tells l.task y Y) (v : lateRound X l c due (cutAll l w) = .found Y) :
      Q (.Err (.Found y), { s with due := kept }) := found y Y _ u (if_neg e ▸ v)
  by_cases names : (l.task.partyList.filter fun j => ∃ e ∈ due, MoulinHelped.unpack F (entryOf (cutAll l w j) 0) ≠ codeword l.task.f e (G.point j)) ≠ []
  · rw [if_pos names] at hr lr
    obtain ⟨y, rfl, hy⟩ := hr
    simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact (spec_ok _).2 (bad rfl hy lr)
  rw [if_neg names] at hr lr
  revert hr lr
  cases ea : fit G.point l.task.parties l.task.f fun j => MoulinHelped.unpack F (entryOf (cutAll l w j) 0) with
  | none =>
    rintro ⟨y, rfl, hy⟩ lr
    simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact (spec_ok _).2 (bad rfl hy lr)
  | some a =>
    rintro ⟨values, rfl, h1, h2, h3⟩ -
    simp only [uncurry_apply_pair, bind_tc_ok]
    step as ⟨c₁, e₁⟩
    obtain rfl : c₁ = c₀ := e₁.trans e₀.symm
    exact passed e _ fields cuts values kept a hf ef hc (fun ⟨j, hj, u⟩ => names (List.ne_nil_of_mem (List.mem_filter.2 ⟨hj, decide_eq_true u⟩)))
      ea h1 h2 h3
end Refine.Helped.Coordinator
