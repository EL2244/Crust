import Gyre.Party.Many.Proof.DeliverEnterMore
/-! # Tools for a message to a member that runs its program -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x : Member} {wl : Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
/-- A refusal on both sides leaves both worlds as they are. -/
theorem Follows.refuse (A : Here gt gp z H E sign v c sl l₀ n x wl w y t) {m : Tr p κ K (Except Abort Bytes)} {e e'}
    (g : Gives gt gp z H E sign m w (.error e') w) (he : e' = e ∨ (e = .notApproved ∧ e' = .tooFew)) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (.error e) m :=
  ⟨_, w, g, fun _ => he, rfl, ⟨⟨rfl, rfl, rfl, id, y, (Records.Typed.set_same A.shade).symm⟩,
    ⟨rfl, rfl, t, (Records.Typed.set_same A.proc).symm, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩, .inl rfl,
    .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩, y, t, A⟩
theorem Follows.of {left} {m m' : Tr p κ K (Except Abort Bytes)} (F : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t left m)
    (h : ∀ a w', Gives gt gp z H E sign m w a w' → Gives gt gp z H E sign m' w a w') :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t left m' :=
  let ⟨a, w', g, k⟩ := F; ⟨a, w', h a w' g, k⟩
variable (gt gp z H E sign v c sl l₀ n x wl w y t B D r u) in
/-- A member that runs and has not voted, with its batch, its dealers and its shade. -/
structure Runner : Prop extends Here gt gp z H E sign v c sl l₀ n x wl w y t where
  phase : x.phase = .running r
  vote : r.vote = .none
  dealt : Dealt gt x wl t B
  live : Live gt H E x r t B D
  pub : y.phase = .running u ∧ y.batch = x.batch ∧ y.seed = List.ofFn wl.seed ∧ u.D = r.members ∧ u.locked = r.locked ∧
    u.shown = r.shown ∧ u.vote = r.vote ∧ u.stated = x.stated ∧ u.earlier = x.earlier ∧ u.halted = t.halted ∧
    (∀ a ∈ u.stated, a = (seen κ gt gp).digest 17 u.text ∧ u.text.length = 193) ∧
    (∀ a ∈ u.earlier, a = (seen κ gt gp).digest 17 u.earlierText ∧ u.earlierText.length = 193) ∧
    (t.halted = false → u.view = r.view ∧ (∀ V ∈ t.seen, u.events = V.rest) ∧ ∀ v note k, r.plan = .show v note k → u.own = v)
theorem Here.runner (A : Here gt gp z H E sign v c sl l₀ n x wl w y t) (hp : x.phase = .running r) (hv : r.vote = .none) :
    ∃ B D u, Runner gt gp z H E sign w n t B v c sl x wl D r y u l₀ := by
  have a := A.phased; have b := A.shaded.phase
  simp only [Phased, hp] at a b
  obtain ⟨B, D, a₁, a₂⟩ := a; obtain ⟨b₁, b₂, u, b₃, b₄⟩ := b
  exact ⟨B, D, u, A, hp, hv, a₁, a₂, b₃, b₁, b₂, b₄⟩
namespace Runner
variable (A : Runner gt gp z H E sign w n t B v c sl x wl D r y u l₀)
include A
/-- Both sides pass the message to the code of a member that runs. -/
theorem handle {kind b}
    (F : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r kind b)
      (runT κ K wd H E Ends y x.last u kind b)) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (x.handle (ora κ gt gp v c sl wl sign) H E Ends (some id) kind b)
      (handleT κ K wd H E Ends y x.last kind b) := by
  have e : x.handle (ora κ gt gp v c sl wl sign) H E Ends (some id) kind b = x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r kind b := by
    have hv := A.vote
    unfold Member.handle; rw [A.phase]; split
    all_goals first | contradiction | (rename_i h; injection h with h; subst h; simp only [hv]) | exact (‹∀ r', Phase.running r = .running r' → False› _ rfl).elim
  rw [e]
  refine F.of fun a w' g => ?_
  unfold handleT
  rw [A.pub.1]
  dsimp only
  have hv := A.pub.2.2.2.2.2.2.1.trans A.vote
  split
  all_goals first | contradiction | (rename_i h; injection h with h; subst h; simpa only [hv] using g) | exact (‹∀ r', Gyre.Party.Bridge.Stage.running u = .running r' → False› _ rfl).elim
theorem setting (hc : Coded wd p) (hs : Sizes κ) : Setting gt gp z w t B v c sl x wl r D :=
  ⟨hc, hs, A.ground, A.slot, A.base, A.dealt, A.live.toHolds⟩
/-- The member has left its program on both sides, or both stand at one node, whose form the translator finds. -/
theorem node : (r.plan = .stop ∧ (skeleton H E y u).1 = .stop) ∨ ∃ rest V, At H E r t B D rest V ∧
    (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) ∧ u.events = rest ∧
    let m := marks (code su H E t B ⟨D, rest, V⟩) rest
    Placed H E t m.1 r.locked ∧ r.plan = kept m.1 ∧ r.locked = m.2.1 ∧ r.shown = m.2.2 ∧
    (skeleton H E y u).1.front.1 = m.1.front.1 ∧ (m.1.front.1 ≠ 4 → (skeleton H E y u).1.front.2.1.length = m.1.front.2.1.length) ∧
    (r.plan.front.1 = 2 → gt (.hash (.statement (Member.echoKind r) B.sid V 0)) ∈ t.said) ∧
    ∀ v note k, r.plan = .show v note k → u.own = v ∧ gt (.hash (.statement (Member.showKind r) B.sid V (gt (.hash (.body v))))) ∈ t.said := by
  obtain ⟨-, hb, -, hD, -, -, -, -, -, hh, -, -, hl⟩ := A.pub
  have who : y.task = x.task ∧ y.batch = x.batch ∧ y.com = t.com ∧ y.next = t.duty.next.com :=
    ⟨A.shaded.who.2.2.2.1, hb, A.shaded.who.2.2.2.2.2.2.1, A.shaded.who.2.2.2.2.2.2.2.1⟩
  rcases A.live.place with ⟨h, l, s, -⟩ | ⟨rest, V, at', -, keys, plan, lock, shown, s₁, s₂⟩ | ⟨live, ⟨rest, V, seen⟩, -, s, -, pl⟩
  · exact .inl ⟨s.resolve_right (not_not.2 A.vote), by simp [skeleton, hh, h]⟩
  swap
  · obtain ⟨sk, -⟩ := skeleton_spec (H := H) (E := E) A.base A.dealt who (hD.trans A.live.members.1) (hh.trans live) 
      ((show u.events = rest from (hl live).2.1 _ seen) ▸ seen)
    rw [pl] at sk
    exact .inl ⟨s, by revert sk; cases (skeleton H E y u).1 <;> simp [Plan.map]⟩
  obtain ⟨-, ev, own⟩ := hl at'.live
  have ev : u.events = rest := ev _ at'.seen
  obtain ⟨k, pl, hk⟩ := place_marks (H := H) (E := E) A.dealt.batch at'.seen
  obtain ⟨sk, -⟩ := skeleton_spec (H := H) (E := E) A.base A.dealt who (hD.trans A.live.members.1) (hh.trans at'.live) (ev ▸ at'.seen)
  have front (c : Plan Fq) : ((c.map fun _ => PUnit.unit).front.1, (c.map fun _ => PUnit.unit).front.2.1.length) = (c.front.1, c.front.2.1.length) := by
    cases c <;> simp [Plan.map, Plan.front]
  have := (front _).symm.trans ((congrArg (fun c => (c.front.1, c.front.2.1.length)) sk).trans (front _))
  rw [pl] at this
  refine .inr ⟨rest, V, at', keys, ev, ⟨k, lock ▸ pl, hk⟩, plan, lock, shown, ?_, fun q => ?_, s₁, fun v note k e => ⟨own v note k e, s₂ v note k e⟩⟩
  · rw [← hk, relay_front]; exact (Prod.mk.inj this).1
  · rw [← hk, relay_front] at q; rw [← hk, relay_front' q]; exact (Prod.mk.inj this).2
theorem going {rest V} (at' : At H E r t B D rest V) : Going w n t B ⟨D, rest, V⟩ := ⟨⟨A.proc, A.dealt.batch⟩, at'.live, at'.seen⟩
/-- The translator sees that the typed process stands still. -/
theorem still {rest V} (at' : At H E r t B D rest V) (ev : u.events = rest) :
    Gives gt gp z H E sign (do let (r', _) ← refresh κ K y u; pure (decide (u.events.length < r'.events.length))) w false w := by
  refine (Gives.refresh A.shaded.who.1 A.proc).bind ?_
  rw [at'.seen, ev]
  simpa using Gives.pure false
/-- The world after the event `e`, which leads to the node `k`. -/
def taking (w : World p κ K) (n : ℕ) (t : TProc p κ K) (B : TBatch p κ K) (V : Records.Typed.Seen p) (e : Event p) (k : Plan Fq) : World p κ K :=
  { w with s := { (w.put n (after gt t V e)).s with disk := w.s.disk ++ storing gt t B.sid (gt (.hash (.next V.V e))) k } }
/-- The translator sees that the typed process has taken the event. -/
theorem moved {rest V e k a'} (ev : u.events = rest) :
    Gives gt gp z H E sign (do let (r', _) ← refresh κ K y u; pure (decide (u.events.length < r'.events.length)))
      (taking (gt := gt) w n { t with approved := a' } B ⟨D, rest, V⟩ e k) true (taking (gt := gt) w n { t with approved := a' } B ⟨D, rest, V⟩ e k) := by
  refine (Gives.refresh (t := after gt { t with approved := a' } ⟨D, rest, V⟩ e) A.shaded.who.1
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1)).bind ?_
  rw [ev]
  simpa [after] using Gives.pure true
/-- The typed process has taken the event `e`, and both sides enter the next node. The approved digest may have been spent. -/
theorem took (hE : Enters) (hc : Coded wd p) (hs : Sizes κ) (own : Owns z id t) {rest V} (at' : At H E r t B D rest V)
    (keys : ∀ l ∈ D, l ≠ t.party → (t.keys l).isSome)
    (plan : r.plan = (marks (code su H E t B ⟨D, rest, V⟩) rest).1 ∧ r.locked = (marks (code su H E t B ⟨D, rest, V⟩) rest).2.1 ∧
      r.shown = (marks (code su H E t B ⟨D, rest, V⟩) rest).2.2) (going : r.plan ≠ .stop)
    {e : Event p} {mark taken} (he : events e = some (mark, taken)) (len : taken.length < 2 ^ 63) {k} (hk : k = r.plan.pre e)
    {a a'} (ha : ∀ d ∈ a, ∃ e ∈ a', d = digestBytes e) {y₁} (hy : y₁ = { y with approved := a }) {req b i}
    (hq : req = ⟨[], []⟩ ∨ request b i r.members t.com.f = some req) {m : Tr p κ K (Except Abort Bytes)}
    (hm : ∀ o w', Gives gt gp z H E sign (enterT κ K wd H E Ends y₁ x.last req 64 u)
      (taking (gt := gt) w n { t with approved := a' } B ⟨D, rest, V⟩ e k) o w' → Gives gt gp z H E sign m w (.ok o) w') :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (pure (({ x with approved := a } : Member).enter (ora κ gt gp v c sl wl sign) E Ends (some id) req
      { r with view := (ora κ gt gp v c sl wl sign).view r.view mark taken } k)) m := by
  obtain ⟨-, hb, hs', hD, hl, hsh, hv, hst, hea, -, t₁, t₂, -⟩ := A.pub
  have view : (ora κ gt gp v c sl wl sign).view r.view mark taken = digestBytes (gt (.hash (.next V e))) := at'.view ▸ seen_next V he len
  have next : marks (code su H E t B ⟨D, rest, V⟩) (rest ++ [e]) = arrive k r.locked r.shown := by
    rw [marks_append, hk, plan.1, plan.2.1, plan.2.2]; rfl
  have past := A.noted.past
  simp only [A.phase] at past
  subst hy
  obtain ⟨o, w', g, fit, head, eff, y', t', here⟩ := hE p κ K gt gp z H E Ends sign v c sl l₀ n { x with approved := a } wl
    (taking (gt := gt) w n { t with approved := a' } B ⟨D, rest, V⟩ e k) { y with approved := a } (after gt { t with approved := a' } ⟨D, rest, V⟩ e) id B D
    { r with view := (ora κ gt gp v c sl wl sign).view r.view mark taken } u k req b i w.s.disk hc hs A.ground A.slot
    (List.getElem?_eq_some_iff.1 A.shade).1 (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1)
    (A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ha) A.dealt.congr own
    (fun ⟨_, a, b⟩ => by cases A.phase.symm.trans a; exact going b)
    ⟨fun e he => ⟨(past e he).1, (past e he).2.imp_right fun h => h.imp_right fun h => (going h.2.2).elim⟩, A.noted.apart, A.noted.log⟩
    ⟨A.shaded.who, ⟨A.shaded.same.1, rfl, A.shaded.same.2.2⟩, hb, hs', _, rfl, hD, hl, hsh, hv, hst, hea, rfl, t₁, t₂,
      fun _ => ⟨rfl, fun V h => by cases h; rfl, fun _ _ _ h => by cases h⟩⟩ hq
    ⟨A.live.members, A.live.got⟩ A.live.said (by rw [view]; simp) A.vote
    (.inr ⟨rest ++ [e], _, ⟨at'.live, rfl, view, at'.tame⟩, keys, hk ▸ plan.1 ▸ (at'.tame.marks rest).pre e, next⟩)
    (fun h => by
      have := (neat_at A.base ⟨D, rest, V⟩ rest).2.2.1 e (by rw [hk, plan.1] at h; exact h)
      exact ⟨hk ▸ plan.1 ▸ this.2.1, plan.2.1.trans this.2.2⟩) rfl
  have eff := Effect.put (t := t) eff
  exact ⟨_, w', hm _ _ g, fun q => (fit q).trans (if_neg fun h => head (congrArg List.head? h)).symm, rfl,
    ⟨eff.desk, eff.state, eff.book, eff.fixed, eff.first, eff.disk, eff.opened⟩, y', t', here⟩
end Runner
end Gyre.Party.Many
