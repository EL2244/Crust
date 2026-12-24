import Refine.MoulinHelpedSealed.Proof.BatchDefs
import Refine.MoulinHelpedSealed.Proof.ValuesAlike
/-! # The start, the end and the state after a reply -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Refine.Helped (Sound RoundOk Flies isTagged partyList afterFirst)
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G}
theorem runs_stop (F : Fixed G V) (a : Proc G) : F.runs (a.stop F.i) = if (a.memory.phases 0).isSome ∨ commits a.memory then none else
    some (.sealed (F.asks (.close .failed a.rid a.t.parties true (disclosure ((places a.t F.i).map (F.asks (.seeds a.source a.first)))
      ((partners a.t F.i).map fun j => F.runKey j a.rid)))), { a with live := false }) := by
  unfold Proc.stop
  rw [runs_ite]
  have e : F.runs ((partners a.t F.i).mapM fun j => want (.runKey j a.rid)) = (partners a.t F.i).map fun j => F.runKey j a.rid := F.runs_mapM ..
  simp only [runs_pure, runs_bind, runs_want, runs_drop]
  rw [e]
theorem runs_start (F : Fixed G V) (d : Desk G V) (l : Shares G) (p t s parts) : F.runs (d.step F.i F.D l (.inr (.start p t s parts))) =
    if d.procs p = none ∧ Admits F.i l t ∧ F.N.task (l.map (·.2.1)) parts = some t then ((.nonce (F.asks (.nonce s)), none),
      { d with procs := update d.procs p (some { t := t, source := s, nonce := F.asks (.nonce s), parts := parts }) }) else ((.nothing, none), d) := by
  rw [Desk.step, runs_ite, runs_map]; rfl
theorem runs_self (F : Fixed G V) (d : Desk G V) (l : Shares G) (p) : F.runs (d.step F.i F.D l (.inr (.copy p p))) = ((.nothing, none), d) := by
  rw [Desk.step, runs_pure, update_eq_self]; split <;> rfl
theorem eval_keyHash (F : Fixed G V) (key : KeyInfo) : Hop.eval F.octet (Sealed.OnBytes.keyHash key) = Refine.Helped.keyHashAt F.X key := by
  unfold Sealed.OnBytes.keyHash
  simp only [Hop.eval_bind]; rfl
/-- The order that the bytes of a task give. -/
theorem eval_order (F : Fixed G V) (pub p task period seed) : Hop.eval F.octet (F.N.order pub (.open p task period seed)) =
    match (decodeParts task).bind fun parts => (F.N.task pub parts).map (parts, ·) with
    | some (ps, t@(.batch _ key _)) =>
      if ps.getD 3 [] = List.ofFn (F.X.hashOf "cohort" [F.N.committee]) ∧ ps.getD (ps.length - 2) [] = Refine.Helped.keyHashAt F.X key then
        .start p t (period + 2 ^ 64 * (if t.slots = 0 then 2 else 4), seed) ps else .copy p p
    | _ => .copy p p := by
  rw [Setting.order]
  rcases (decodeParts task).bind fun parts => (F.N.task pub parts).map (parts, ·) with _ | ⟨ps, _ | _ | _⟩ <;> rfl
/-- The bytes of a disclosure. -/
theorem disclosure_eq {b commit S key K} (e : F.Early a H b commit) (ht : a.t = .batch S key K) (hp : H.l.party = F.i) :
    disclosure ((places a.t F.i).map (F.asks (.seeds a.source a.first))) ((partners a.t F.i).map fun j => F.runKey j a.rid) =
      H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs := by
  rw [disclosure, List.flatMap_append, e.begun.seeds, e.task, hp, partners_eq ht, List.flatMap_map, List.flatMap_map]
  exact congrArg₂ _ rfl (List.flatMap_congr fun j m => (e.runs j m).symm)
theorem Early.depth {b commit} (e : F.Early a H b commit) : a.depth = H.l.n := by rw [Proc.depth, e.batch, e.count]; rfl
/-- The holdings stay alike over a reply after the first. -/
theorem alike_after {b commit} (e : F.Early a H b commit) (so : Sound a.t) (new : a.t.receivers = ∅) (att : a.t.attempts ≠ 0) (hp : H.l.party = F.i)
    (hi : F.In F.i) (home : a.t.committee = G.committee F.i) {x : Cut G} (c tail : Bytes) {r : Broadcast G} (salt : a.depth = 1 → List.ofFn r.sid = x.word) :
    Alike a.t F.i (Ev.tookEarly F.i (F.runs (a.coins F.i r.sid)) b r ((H.linkAt F.X x c).received x)).own (shutAfter F.X H [] x c tail).own := by
  have n0 : H.l.n ≠ 0 := by rw [e.count]; omega
  have len : b.transcript.past.length = H.l.n := by rw [e.transcript, e.count]; simp
  have tk : b.transcript.task = a.t := by rw [e.transcript]
  have o : (shutAfter F.X H [] x c tail).own = ⟨H.own.streams, H.l.task.receives H.l.n H.handed ((H.linkAt F.X x c).received x),
      if H.l.n = 1 then fun k => H.seeds[k]?.elim 0 fun s => ditherOf H.l.task.roundingRow
        (nth fun j : Fin 8 => F.X.gOf "dither" (s :: (H.linkAt F.X x c).dither k ++ [le 2 j])) else H.dith⟩ := by
    simp only [shutAfter, Here.afterAt, Here.tailAt, Here.landingAt, eq_false n0, if_false, Here.own]; rfl
  rw [o]
  refine ⟨e.own.keys, ?_, fun k hk => ?_⟩
  · show b.transcript.task.receives _ b.own.received _ = _
    rw [tk, len, e.own.handed, e.task]; rfl
  · show (if b.transcript.past.length = 1 ∧ F.i ∈ b.transcript.task.rounders ∧ b.transcript.task.attempts ≠ 0 then _ else b.own.dither) k = _
    have rd : F.i ∈ a.t.rounders := by unfold Linking.Step.seedCount at hk; split_ifs at hk with u; exacts [u, absurd hk (Nat.not_lt_zero _)]
    rw [len, tk]
    by_cases n1 : H.l.n = 1
    · have d1 := e.depth.trans n1
      rw [if_pos ⟨n1, rd, att⟩, runs_coins, if_pos ⟨d1, rd⟩]
      dsimp only
      rw [if_pos n1]
      exact dith_eq (H := { H with l := H.linkAt F.X x c }) (rid := a.rid) (salt := r.sid) (e.task ▸ new) hp hi (e.task ▸ candidates_le so)
        (e.task ▸ e.begun.seeds) (e.task ▸ home) ((if_neg n0).trans e.begun.rid) ((if_pos n1).trans (salt d1).symm) k (e.task ▸ hk)
    · rw [if_neg fun u => n1 u.1]
      dsimp only
      rw [if_neg n1]; exact e.own.dith k hk
end Fixed
end Refine.MoulinHelpedSealed
