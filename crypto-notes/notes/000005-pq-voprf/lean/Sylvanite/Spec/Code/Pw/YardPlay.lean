import Sylvanite.Spec.Code.Pw.RaidPlay
import Sylvanite.Spec.Passwords.PorterCode
import Sylvanite.Spec.Passwords.Yard
/-! The game of Spec/Passwords/Yard, line by line, with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Harden
open Web (Desk Why)
open HardenPlay (long okCfg okNet)
open WebPlay (flaky ledger Lim Shelf answerC)
open AccountPlay (shelf nextV)
variable [Pw.Raid.Channel]

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

/-- The service, the records and the waiting calls are machine values. -/
structure State (K St SK : Type) where
  site : RaidPlay.Site K St SK := {}
  records : Bytes → Option Buf := fun _ => none
  jobs : List (Option (porter.Errand St × Slip)) := []
  renewals : List (Option (porter.Renewal × Bool)) := []
  held : Bytes → Option Bool := fun _ => none
  past : List (Bytes × Option Buf × Bool) := []
  first : Option (Raid.Site K St SK) := none

def waiting : porter.Errand St → harden.Waiting St | .Check p .. | .Set p .. => p
def record : porter.Errand St → Option Buf | .Check _ r .. | .Set _ _ r => r

/-- A call of porter.rs on host, ledger and store. -/
abbrev Entry (η St : Type) := η × List Bool → Lim → Shelf → Result (porter.Next St × (η × List Bool) × Lim × Shelf)

namespace State
variable (rates : Array quota.Rate 2#usize) (tenant : Bytes) (s : State K St SK)

def run (d : Desk) (p : Entry η St) (mark : porter.Errand St → Mark) (next : Bool) : Run η (Out × State K St SK) := fun h =>
  (Code.value (p (h, d.faults) ⟨(d.ledger.map (·.map u64), []), ⟨u64 d.rate.burst, u64 d.rate.every⟩, u64 d.now⟩
    ⟨d.get, d.swap, s.records, false⟩)).map fun (a, h, l, r) =>
    ((some ((nextV a).map seen, l.ledger.2.map (·.val), r.stored), let s := { s with records := r.records }
      match a with
      | .Send m job =>
        let x := (bV (waiting job).record.kref, bV (waiting job).tag)
        let reqs := ((readMsg.all (bV m)).toOption.map (·.2.2)).getD []
        { s with
          jobs := s.jobs ++ [some (job, ⟨bV m, mark job, next⟩)]
          site.book.mine := (if mark job = .other then [] else reqs.map (x.1, x.2, ·)) ++ s.site.book.mine
          site.book.exposed := (if mark job = .named then [x] else []) ++ s.site.book.exposed }
      | .Passed n => { s with renewals := s.renewals ++ [some (n, next)] }
      | .Done _ | .Retired => s), h.1)

def start (c : Cfg) (d : Desk) (p : harden.Web K → Entry η St) (mark : porter.Errand St → Mark) (next : Bool) :
    Run η (Out × State K St SK) := do
  let .ok w ← (HardenPlay.web { c with tenant } s.site.book.keys).run | pure (none, s)
  s.run d (p w) mark next

def visit (v : porter.Visit) (w : harden.Web K) : Entry η St := (porter.begin (flaky I) ledger shelf · w · · v)
def renew (n : porter.Renewal) (w : harden.Web K) : Entry η St := fun h l r => do
  let (a, h, l) ← porter.renew (flaky I) ledger h w l n
  .ok (a, h, l, r)

def word (pw : Option Bytes) : Option Bytes := pw.or (s.site.book.pw.map Prod.snd)

def tries (a : Bytes) (pw : Option Bytes) (job : porter.Errand St) : Mark :=
  if (s.held a).isSome ∧ (record job).isSome then (if pw = none then .right else .guess)
  else if pw ≠ none then .other else if s.records a = none then .decoy else .named

def reply (d : Desk) (j : ℕ) (job : porter.Errand St) (x : Slip) (r : Except Why Bytes) (rogue clash : Bool) :
    Run η (Out × State K St SK) := do
  let a := bV (waiting job).account
  let found := if clash then (record job).elim (some (.new U8)) fun _ => none else record job
  let t := { s with records := Function.update s.records a found, jobs := s.jobs.set j none }
  let (o, t) ← t.run d (porter.resume (flaky I) ledger shelf · · · job (answerC r)) (fun _ => .other) x.next
  let ran := r.toOption.any (·.length < 2 ^ 23) && gives d
  let stored := o.any (·.2.2)
  let site := { t.site with
    book.tried := t.site.book.tried +
      if ran ∧ x.mark = .guess ∧ o.map (·.1) ≠ some (.error (some .badServer)) then 1 else 0
    book.lost := t.site.book.lost || (ran && rogue && x.mark = .named) }
  let forged := x.mark = .named && o.any (·.1.isOk) && (record job).all fun y => (tenant, a, bV y) ∉ site.book.stolen
  pure (o, { t with
    site
    records := if stored then t.records else s.records
    held := if stored then Function.update s.held a (if x.mark = .sets then some rogue else none) else s.held
    past := s.past ++ if stored ∧ x.mark = .sets then [(a, t.records a, rogue)] else []
    first := s.first.or (if forged then some site.view else none) })

noncomputable def raid (q : Raid.Op) : PMF (Run η (q.Ans × State K St SK)) :=
  (RaidPlay.Site.step I ans rates false q s.site).map (Functor.map (Prod.map id ({ s with site := · })))

open Classical in
noncomputable def step : ∀ q : Op, State K St SK → PMF (Run η (q.Ans × State K St SK))
  | .key, s => s.raid I ans rates .key
  | .load pk kref, s => s.raid I ans rates (.load pk kref)
  | .corrupt i, s => s.raid I ans rates (.corrupt i)
  | .draw D, s => if ∀ x ∈ D.support, x.length < 2 ^ 20 then s.raid I ans rates (.draw D) else .pure (pure ((), s))
  | .send t m n, s => s.raid I ans rates (.send t m n)
  | .enrol c d a pw, s => .pure <| (s.word pw).elim (pure (none, s)) fun x =>
    s.start tenant c d (visit I (.Enrol (buf a) (buf x))) (fun _ => if pw = none then .sets else .other) false
  | .check c d a pw, s => .pure <| (s.word pw).elim (pure (none, s)) fun x =>
    s.start tenant c d (visit I (.Check (buf a) (buf x))) (s.tries a pw) (pw = none ∨ (s.held a).isSome)
  | .change c d a pw new, s => .pure <| ((s.word pw).bind fun x => (x, ·) <$> s.word new).elim (pure (none, s)) fun x =>
    s.start tenant c d (visit I (.Change (buf a) (buf x.1) (buf x.2))) (s.tries a pw) (new = none)
  | .renew c d i, s => .pure <| s.renewals[i]?.join.elim (pure (none, s)) fun n =>
    start tenant { s with renewals := s.renewals.set i none } c d (renew I n.1) (fun _ => if n.2 then .sets else .other) false
  | .answer d j src clash, s => .pure <| s.jobs[j]?.join.elim (pure ((none, none), s)) fun (job, x) =>
    let kref := bV (waiting job).record.kref
    match src with
    | .service n => do
      let (r, site) ← s.site.send I rates tenant x.msg n
      Prod.map (some (r.mapError some), ·) id <$> reply I tenant { s with site } d j job x (r.mapError some) false clash
    | .given resp => do
      let shape ← fun h => Run.val (I.shape h (waiting job).record.kref.deref) h
      let lets := shape.any (Raid.Channel.isOpen && ·.verifiable)
      if s.site.book.holds kref ∨ lets then
        Prod.map (none, ·) id <$> s.reply I tenant d j job x (.ok resp)
          (s.site.book.holds kref && !(lets && kref ∈ s.site.book.secrets.map Prod.fst)) clash
      else pure ((none, none), s)
    | .fails e => Prod.map (none, ·) id <$> s.reply I tenant d j job x (.error e) false clash
  | .steal a, s => .pure <| pure ((s.records a).map bV, match s.held a, (s.records a).map bV with
    | some rogue, some y =>
      let place := (Record.read.all y).toOption.bind fun r => (r.kref, ·) <$> (tag "harden" tenant r.handle).toOption
      { s with
        site.book.stolen := (tenant, a, y) :: s.site.book.stolen
        site.book.exposed := place.toList ++ s.site.book.exposed
        site.book.lost := s.site.book.lost || rogue }
    | _, _ => s)
  | .plant a y, s => .pure <| pure ((), { s with
      records := Function.update s.records a (y.map buf), held := Function.update s.held a none })
  | .restore i, s => .pure <| pure ((), s.past[i]?.elim s fun x => { s with
      records := Function.update s.records x.1 x.2.1, held := Function.update s.held x.1 (some x.2.2) })
end State

/-- Strings that fit a buffer. -/
def fits (l : List Bytes) : Prop := ∀ b ∈ l, b.length < 2 ^ 32
def okSrc : Src → Prop
  | .service n => okNet n
  | .given resp => fits [resp]
  | .fails e => ∀ s, e = some (.limited s) → s < 2 ^ 64

/-- The verdict reads the book and `first`. -/
noncomputable def yard {α} (rates : Array quota.Rate 2#usize) (tenant : Bytes)
    (judge : α → Raid.Site K St SK → Option (Raid.Site K St SK) → Bool) : CodeGame η Op Op.Ans α where
  σ := State K St SK
  init := pure {}
  step := State.step I ans rates tenant
  tick _ s := s
  judge a s := judge a s.site.view s.first
  small
    | .load _ kref => HardenPlay.short [kref]
    | .send tenant msg n => HardenPlay.short [tenant] ∧ long msg ∧ okNet n
    | .enrol c d a pw | .check c d a pw => okCfg c ∧ WebPlay.okDesk d ∧ fits (a :: pw.toList)
    | .change c d a pw new => okCfg c ∧ WebPlay.okDesk d ∧ fits (a :: pw.toList ++ new.toList)
    | .renew c d _ => okCfg c ∧ WebPlay.okDesk d
    | .answer d _ src _ => WebPlay.okDesk d ∧ okSrc src
    | .plant _ y => HardenPlay.short y.toList
    | _ => True
  refuse
    | .key | .corrupt _ | .steal _ | .enrol .. | .check .. | .change .. | .renew .. => none
    | .load .. => false
    | .draw _ | .plant .. | .restore _ => ()
    | .send .. => .error .malformed
    | .answer .. => (none, none)

end Sylvanite.Impl.Pw.YardPlay
