import Refine.MoulinHelped.Join.MsgRun
import Refine.MoulinHelped.Join.SettleCore
import Refine.MoulinHelped.Join.TakeSplit
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def liveStep (st : Option Step) (live : ℕ) : ℕ := match st with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => live
def picksStep (st : Option Step) : Bytes := match st with | some (.testValue y) => Here.picksOf y | _ => []

theorem vaultAt_look (b : GameState G × Safe G × KemState G) (f : Feed) :
    vaultAt k X ch .look b f = ((b.1.2.runs.map (·.log.head?.elim .other (·.1.step)), b.1.2.stored.map fun y => (y.1, y.2.1)), b, f) := rfl

theorem runC_map_ev (ans : (q : Ora) → q.Ans) {α β : Type} {p : Prog Ora Ora.Ans α} (hp : NoDraw p) (g : α → β) (f : Feed) :
    runC ch (fun q (_ : Unit) f => (ans q, (), f)) (g <$> p) () f = (g (Tables.valueOf ans p), (), f) := by
  rw [runC_ev ch ans (hp.map g), ev_map']

theorem vaultAt_step_late (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) (he : l.runBelow = .inr e) (hs : l.fast = false)
    (b : GameState G × Safe G × KemState G) (f : Feed) :
    vaultAt k X ch (.step l r p) b f = (let w := coreAt X ch (.next e r p) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) := by
  simp only [vaultAt, Vault.answer, he, hs, Sum.elim_inr]; rfl

theorem coreAt_next (e : ℕ) (r : Broadcast G) (p : Private G) (z : GameState G) (f : Feed) (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch))
    (ha : z.2.runs[e]? = some a) (hF : a.heard r p = some (.inr F)) :
    coreAt X ch (.next e r p) z f = (let s := { z.2 with runs := z.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
      let g := Tables.valueOf X.ora (State.settle realHooks e F s); (g.1, (z.1, g.2), f)) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  simp only [coreAt, StepCall.answer, ha, hF, Sum.elim_inr]
  rw [runC_map_ev ch X.ora (settle_noDraw e F _)]

theorem runW_down (x : Vault G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (MoulinHelped.down x) w b f = ((some (vaultAt k X ch x b f).1, w), (vaultAt k X ch x b f).2.1, (vaultAt k X ch x b f).2.2) := rfl

theorem settle_runs_length (e : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) :
    (Tables.valueOf X.ora (State.settle realHooks e F s)).2.runs.length = s.runs.length := by
  induction F generalizing s with
  | done b => simp [State.settle, ev_pure']
  | fail => rfl
  | send m k' _ =>
    simp only [State.settle]
    cases s.runs[e]? with
    | none => rfl
    | some a => simp [Option.elim, ev_pure', realHooks]
  | ask x k' ih =>
    simp only [State.settle]
    cases h : s.runs[e]? with
    | none => rfl
    | some a =>
      simp only [Option.elim]; rw [ev_bind]
      rw [ih]; exact congrArg List.length (serve_runs X s a x)

theorem post_late (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (e : ℕ) (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch)) (he : l.runBelow = .inr e) (hs : l.fast = false)
    (ha : b.1.2.runs[e]? = some a) (hF : a.heard r ⟨fun _ => none, l.received x, bad⟩ = some (.inr F)) :
    Msg.runW k X ch (replyPost c t l x r bad) w b f =
      (let s := { b.1.2 with runs := b.1.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
       let g := Tables.valueOf X.ora (State.settle realHooks e F s)
       let w' := if b.1.2.stored.length < g.2.stored.length then
         { w with stored := ((g.2.stored.map fun y => (y.1, y.2.1)).take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ w.stored } else w
       let live := liveStep (g.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]? l.live
       let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
       let picks := picksStep (g.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]?
       Msg.runW k X ch (Link.put { l with live := live, taken := taken, picks := picks } c (l.deposits g.1)) w' ((b.1.1, g.2), b.2) f) := by
  have hlen : ∀ s' : State G, s'.runs.length = b.1.2.runs.length →
      (Tables.valueOf X.ora (State.settle realHooks e F s')).2.runs.length = b.1.2.runs.length := fun s' h => (settle_runs_length X e F s').trans h
  unfold replyPost
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_step_late k X ch l r _ e he hs]
  dsimp only
  rw [coreAt_next X ch e r _ b.1 f a F ha hF]
  dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  dsimp only
  simp only [List.length_map]
  rw [hlen _ (by simp)]
  simp only [lt_self_iff_false, false_and, if_false]
  simp only [he, Sum.getRight?_inr, Option.bind_some]
  split_ifs with hrec
  · rw [Msg.runW_bind]; rfl
  · rfl

theorem post_any (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (e : ℕ) (he : l.runBelow = .inr e) (said : Response G) (z : GameState G) (sf : Safe G × KemState G)
    (hcore : vaultAt k X ch (.step l r ⟨fun _ => none, l.received x, bad⟩) b f = (said, (z, sf), f))
    (hlen : z.2.runs.length = b.1.2.runs.length) :
    Msg.runW k X ch (replyPost c t l x r bad) w b f =
      (let w' := if b.1.2.stored.length < z.2.stored.length then
         { w with stored := ((z.2.stored.map fun y => (y.1, y.2.1)).take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ w.stored } else w
       let live := liveStep (z.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]? l.live
       let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
       let picks := picksStep (z.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]?
       Msg.runW k X ch (Link.put { l with live := live, taken := taken, picks := picks } c (l.deposits said)) w' (z, sf) f) := by
  unfold replyPost
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  dsimp only
  rw [Msg.runW_bind, runW_down, hcore]
  dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  dsimp only
  simp only [List.length_map, hlen, lt_self_iff_false, false_and, if_false]
  simp only [he, Sum.getRight?_inr, Option.bind_some]
  split_ifs with hrec
  · rw [Msg.runW_bind]; rfl
  · rfl
theorem post_gen (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (e : ℕ) (he : l.runBelow = .inr e) (hs : l.fast = false) (said : Response G) (z : GameState G)
    (hcore : coreAt X ch (.next e r ⟨fun _ => none, l.received x, bad⟩) b.1 f = (said, z, f))
    (hlen : z.2.runs.length = b.1.2.runs.length) :
    Msg.runW k X ch (replyPost c t l x r bad) w b f =
      (let w' := if b.1.2.stored.length < z.2.stored.length then
         { w with stored := ((z.2.stored.map fun y => (y.1, y.2.1)).take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ w.stored } else w
       let live := liveStep (z.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]? l.live
       let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
       let picks := picksStep (z.2.runs.map (·.log.head?.elim .other (·.1.step)))[e]?
       Msg.runW k X ch (Link.put { l with live := live, taken := taken, picks := picks } c (l.deposits said)) w' (z, b.2) f) :=
  post_any k X ch c t l x r bad w b f e he said z b.2 (by rw [vaultAt_step_late k X ch l r _ e he hs, hcore]) hlen

end Refine.Helped
