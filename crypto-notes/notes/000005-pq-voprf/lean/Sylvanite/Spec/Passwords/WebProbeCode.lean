import Sylvanite.Spec.Passwords.PorterCode
import Sylvanite.Spec.Passwords.WebProbe
/-! The game of Spec/Passwords/WebProbe with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.ProbePlay
open Sylvanite.Pw Sylvanite.Pw.Probe Harden HardenPlay AccountPlay
open Web (Desk)
open WebPlay (flaky ledger Shelf Lim answerC okDesk)

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

structure Box (K St : Type) where
  decoy : Bytes
  keys : List (Key K) := []
  records : Bytes → Option Buf := fun _ => none
  jobs : List (Option (porter.Errand St)) := []
  renewals : List (Option porter.Renewal) := []

/-- The state as the game's rules read it. -/
def Box.view (s : Box K St) : Probe.Box K St :=
  ⟨s.decoy, s.keys, fun a => (s.records a).map bV, s.jobs.map (·.map errandV), s.renewals.map (·.map renewalV)⟩

def Box.run (s : Box K St) (c : Cfg) (d : Desk) (x : η × List Bool → harden.Web K → Lim → Shelf →
    Result (porter.Next St × (η × List Bool) × Lim × Shelf)) : Run η (Out × Box K St) := do
  let .ok w ← (web { c with decoy := s.decoy } s.keys).run | pure (none, s)
  fun h => (Code.value (x (h, d.faults) w ⟨(d.ledger.map (·.map u64), []), ⟨u64 d.rate.burst, u64 d.rate.every⟩, u64 d.now⟩
    ⟨d.get, d.swap, s.records, false⟩)).map fun (a, h, l, r) =>
      let s := { s with records := r.records }
      let out (y : Except Web.Why Seen) : Out := some (y, l.ledger.2.map (·.val), r.stored)
      (match a with
        | .Send m j => (out (.ok (.send (bV m))), { s with jobs := s.jobs ++ [some j] })
        | .Passed n => (out (.ok .passed), { s with renewals := s.renewals ++ [some n] })
        | .Done y => (out (failV (.done <| bV ·) y), s)
        | .Retired => (out (.error (some .denied)), s), h.1)

def visitC : Web.Ask → porter.Visit
  | .enrol a p => .Enrol (buf a) (buf p)
  | .check a p => .Check (buf a) (buf p)
  | .change a p n => .Change (buf a) (buf p) (buf n)

def serve (c : Cfg) (d : Desk) (e : Event) (s : Box K St) : Run η (Out × Box K St) := match e with
  | .visit v => s.run c d (porter.begin (flaky I) ledger shelf · · · · (visitC v))
  | .renew j => s.renewals[j]?.join.elim (pure (none, s)) fun n =>
    Box.run { s with renewals := s.renewals.set j none } c d fun h w l r => do
      let (y, h, l) ← porter.renew (flaky I) ledger h w l n
      .ok (y, h, l, r)
  | .answer j r => s.jobs[j]?.join.elim (pure (none, s)) fun job =>
    Box.run { s with jobs := s.jobs.set j none } c d fun h _ l x => porter.resume (flaky I) ledger shelf h l x job (answerC r)
  | .lose a => pure (none, { s with records := Function.update s.records a none })
  | .load pk kref => (fun k => (k.map fun _ => (.ok (.done kref), [], false),
      { s with keys := s.keys ++ k.toList.map (kref, ·) })) <$> Run.ask ans (.validate pk kref)

/-- Strings below 2^32 bytes, key references below 2^20, numbers below 2^64. -/
def okEvent : Event → Prop
  | .visit (.enrol a p) | .visit (.check a p) => a.length < 2 ^ 32 ∧ p.length < 2 ^ 32
  | .visit (.change a p n) => a.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧ n.length < 2 ^ 32
  | .answer _ r => (∀ b, r = .ok b → b.length < 2 ^ 32) ∧ ∀ s, r = .error (some (.limited s)) → s < 2 ^ 64
  | .load _ kref => kref.length < 2 ^ 20
  | _ => True

noncomputable def game (b : Bool) (judge : Bool → Watch → Bool) : CodeGame η (Op (Bytes × Bytes)) Op.Ans Bool where
  σ := Watch × Box K St
  init := (fun r => ({}, { decoy := (r.toOption.map bV).getD [] })) <$> Run.call (I.rand · 32#usize)
  step
    | .step c d e, (w, s) => .pure <| if !w.lets s.view c d e then pure (none, w, s) else
      (fun o => (o.1, { w with used := e.name.toList ++ w.used, passed := w.passed || ours w s.view e && o.1.any (opens ·.1) }, o.2)) <$>
        serve I ans c d e s
    | .seed c a x, (w, s) => .pure <| pure <| match s.view.ref c.key with
      | some k => match (Record.bytes ⟨k, x.1.take 32, c.stretch, (x.2 ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes)⟩).toOption with
        | some r => if a ∈ w.used ∨ !c.stretch.ok then ((), w, s) else
          ((), { w with used := a :: w.used, asked := Function.update w.asked a (some k) },
            if b then s else { s with records := Function.update s.records a (some (buf r)) })
        | none => ((), w, s)
      | none => ((), w, s)
  tick _ s := s
  judge x s := judge x s.1
  small
    | .step c d e => okCfg c ∧ okDesk d ∧ okEvent e
    | .seed .. => True
  refuse
    | .step .. => none
    | .seed .. => ()

end Sylvanite.Impl.Pw.ProbePlay
