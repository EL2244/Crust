import Refine.MoulinHelped.Proof.Coordinator.ReplayStep
import Refine.MoulinHelped.Proof.Coordinator.Take
import Refine.MoulinHelped.Proof.Prepare.Follows
open MoulinHelped
/-! # The follower takes a reply as the coordinator does -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {l l' : Link G} {H : Here G} {v : ByteBlame.View G} {x : Cut G}

theorem Alike.ok (h : Alike l l') (u : RoundOk l') : RoundOk l := by
  have a := h.t.symm; have g := h.fields.symm
  exact { sound := a ▸ u.sound, few := g ▸ u.few, nodup := g ▸ u.nodup, senders := by rw [a, g]; exact u.senders
          targets := by rw [a, g]; exact u.targets, once := g ▸ u.once, small := by rw [a, g, ← h.n]; exact u.small
          spread := by rw [a, g]; exact u.spread, sums := by rw [a, g]; exact u.sums, rounds := by rw [g, ← h.n, ← h.start]; exact u.rounds }
/-- The code's fields depend on the challenges by their names alone, which the coordinator does not read. -/
theorem Alike.picked (h : Alike l l') : Alike { l with picks := l'.picks } l' :=
  ⟨h.party, h.t, h.parts, h.n, h.start, h.attempts, h.rid, h.dg, h.nu, h.audited, h.fields⟩
theorem Alike.fieldsAre (h : Alike l l') (hp : l'.picks = l.picks) {cs} (u : FieldsAre l' cs) : FieldsAre l cs := by
  unfold FieldsAre at *
  rw [← h.fields]
  exact u.imp fun _ _ a => a.congr h.t.symm hp.symm (.inl h.n.symm)
theorem session_fields (ht : l'.task = l.task) (hn : l'.n = l.n) (h0 : l.attempts = 0) (h1 : l'.attempts = 0) : l'.fields = l.fields := by
  simp only [Link.fields, h0, h1, ht, hn, if_true]
/-- The link and the values after a reply, at the follower and at the coordinator. -/
theorem took_alike (h : Alike l H.l) (hn : l.task.receivers = ∅) (ht : l.task.attempts ≠ 0) (hx : l.cut v.common (v.own l.party) = some x) :
    let y := tookAt X l v; let l' := H.linkAt X x v.common
    H.l.cut v.common (v.own l.party) = some x ∧ y.2.2 = x ∧ (H.landingAt X x v.common).r = y.2.1 ∧
      (l.n = 2 → H.auditAt X x = X.gOf "audit" [y.1.sid, x.word]) ∧ (l'.attempts = 0 → Alike y.1 l') ∧
      l'.party = y.1.party ∧ l'.task = y.1.task ∧ l'.parts = y.1.parts ∧ l'.n = y.1.n ∧ l'.start = y.1.start ∧ l'.attempts = y.1.attempts ∧
      l'.sid = y.1.sid ∧ l'.digest = y.1.digest ∧ l'.ditherSalt = y.1.ditherSalt ∧ l'.audited = y.1.audited := by
  have ty : (tookAt X l v).2.2 = x := by simp only [tookAt, hx, Option.getD_some]
  have sid : H.ridAt X x = (tookAt X l v).1.sid := by
    simp only [Here.ridAt, tookAt, hx, Option.getD_some, h.n, h.t, h.rid, h.parts, hashed]
    rw [show l.task.partyList ++ l.task.receiverList = l.task.partyList from parties_olds hn]
  have au : H.auditAt X x = if l.n + 1 = 3 then X.gOf "audit" [(tookAt X l v).1.sid, x.word] else 0 := by
    rw [Here.auditAt, sid, h.n, h.t]; exact if_congr ⟨fun p => by omega, fun p => ⟨by omega, ht⟩⟩ rfl rfl
  have same (l₁ : Link G) (h1 : l₁.task = l.task) (h2 : l₁.n = l.n + 1) (h3 : l₁.sid = H.ridAt X x) :
      l₁.common x { pk := fun _ => [] } (H.auditAt X x) v.common = (tookAt X l v).2.1 := by
    rw [au]
    have d : (tookAt X l v).2.1 = (tookAt X l v).1.common x { pk := fun _ => [] }
        (if l.n + 1 = 3 then X.gOf "audit" [(tookAt X l v).1.sid, x.word] else 0) v.common := by rw [← ty]; rfl
    exact (common_congr (l := (tookAt X l v).1) h1 h2 (h3.trans sid) ..).trans d.symm
  have r := same (H.linkAt X x v.common) h.t (congrArg (· + 1) h.n) rfl
  have dg : (H.linkAt X x v.common).digest = (tookAt X l v).1.digest := by
    show hashed X "view" [if H.l.n = 0 then H.ridAt X x else H.l.digest, v.common] = _
    rw [sid, h.n, h.dg]; rfl
  have nu : (H.linkAt X x v.common).ditherSalt = (tookAt X l v).1.ditherSalt := by
    simp only [Here.linkAt, tookAt, hx, Option.getD_some, h.n, h.nu, Nat.reduceEqDiff]
  have ad : (H.linkAt X x v.common).audited = (tookAt X l v).1.audited := by
    show (if H.l.n = 2 then (H.landingAt X x v.common).r.audited else H.l.audited) = if l.n + 1 = 3 then (tookAt X l v).2.1.audited else l.audited
    rw [show (H.landingAt X x v.common).r = _ from r, h.n, h.audited]; simp only [Nat.reduceEqDiff]
  have n' : (H.linkAt X x v.common).n = (tookAt X l v).1.n := congrArg (· + 1) h.n
  exact ⟨by rw [cut_congr h.t h.party h.fields, hx], ty, r, fun e => by rw [au, if_pos (by omega)],
    fun z => ⟨h.party, h.t, h.parts, n', h.start, h.attempts, sid, dg, nu, ad, session_fields h.t n' (h.attempts.symm.trans z) z⟩,
    h.party, h.t, h.parts, n', h.start, h.attempts, sid, dg, nu, ad⟩
/-- A state whose link differs in the last message, the counts and the challenges stands beside the same link. -/
theorem Alike.same {l'' : Link G} (h : Alike l l') (s : SameLink l' l'') (h0 : l'.attempts = 0) : Alike l l'' := by
  have e : Alike l' l'' := by rw [s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, session_fields rfl rfl h0 h0⟩
  exact ⟨e.party.trans h.party, e.t.trans h.t, e.parts.trans h.parts, e.n.trans h.n, e.start.trans h.start, e.attempts.trans h.attempts,
    e.rid.trans h.rid, e.dg.trans h.dg, e.nu.trans h.nu, e.audited.trans h.audited, e.fields.trans h.fields⟩
theorem Took.same {H' : Here G} {c} (h : Took X H x c H') (s) : SameLink (H.linkAt X x c) (H'.sent' s).l := by
  unfold SameLink Here.sent' Here.sending Here.staged
  dsimp only
  rw [h.link]
end Refine.Helped.Coordinator
