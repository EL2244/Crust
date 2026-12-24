import Sylvanite.Spec.Code.Pw.HardenPlay
import Sylvanite.Spec.Passwords.HardenRaid
/-! The game of Spec/Passwords/HardenRaid, line by line, with the functions of code/pw as the parties. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.RaidPlay
open Sylvanite.Pw Sylvanite.Pw.Harden Sylvanite.Pw.Raid HardenPlay
variable [Pw.Raid.Channel]

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

structure Job (St : Type) where
  (tenant msg : Bytes)
  p : harden.Waiting St
  kind : Kind

/-- Calls in progress, the records that opened and the quota table are machine values; `book` has the rest. -/
structure Site (K St SK : Type) where
  book : Raid.Site K St SK := {}
  jobs : List (Option (Job St)) := []
  opened : List harden.Opened := []
  table : Bytes → Array U64 2#usize := fun _ => Array.repeat 2#usize 0#u64

def Job.view (j : Job St) : Raid.Job St := ⟨j.tenant, j.msg, waitingV j.p, j.kind⟩

namespace Site
variable (rates : Array quota.Rate 2#usize) (s : Site K St SK)

def view : Raid.Site K St SK :=
  { s.book with
    jobs := s.jobs.map (·.map Job.view), opened := s.opened.map openedV
    quota := mapTable_spec.view (s.table, false) }

def send (tenant msg : Bytes) (n : Net) : Run η (Except Err Bytes × Site K St SK) := do
  let live := (n.live.filterMap (s.book.secrets[·]?)).map fun k => (k.1, k)
  let seen id := if n.hit id then s.book.cache.lookup id else none
  let (r, asked) ← (Run.call fun h => harden.serve (logging I) mapCache mapTable h (vecOf (live.map named)).deref seen
    rates (str tenant) (str msg) (u64 n.now) (s.table, n.full)).logs s.book.asked
  let s := { s with book.asked := asked, book.calls := (asked.take (asked.length - s.book.asked.length)).map (·, n.now) ++ s.book.calls }
  pure <| match r with
    | .error e => (.error e, s)
    | .ok (out, fresh, table) => ((out.map bV).elim (.error .oprf) .ok,
      { s with table := table.1, book.cache := entriesV fresh.val ++ s.book.cache })

def begin (c : Cfg) (first : harden.Web K → Try η (Buf × harden.Waiting St × Kind)) :
    Run η (Except Err Bytes × Site K St SK) := do
  match ← (web c s.book.keys >>= first).run with
  | .error e => pure (.error e, { s with jobs := s.jobs ++ [none] })
  | .ok (m, p, kind) =>
  let reqs := ((readMsg.all (bV m)).toOption.map (·.2.2)).getD []
  pure (.ok (bV m), { s with
    jobs := s.jobs ++ [some ⟨c.tenant, bV m, p, kind⟩]
    book.mine := reqs.map (bV p.record.kref, bV p.tag, ·) ++ s.book.mine
    book.exposed := if kind matches .named (some _) _ then (bV p.record.kref, bV p.tag) :: s.book.exposed else s.book.exposed })

def finish (j : Job St) (resp : Bytes) (rogue : Bool) : Run η (Except Err Unit × Site K St SK) :=
  match j.kind with
  | .set secret => (fun r => (r.map fun _ => (), { s with
      book.made := s.book.made ++ r.toOption.toList.map
        (⟨j.tenant, bV j.p.account, bV j.p.record.kref, bV j.p.tag, ·, secret, rogue⟩)
      book.failed := s.book.failed || (!rogue && !r.isOk) })) <$> (enrolled I j.p (buf secret) resp).run
  | .named record stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      book.lost := s.book.lost || (rogue && record.isSome)
      book.forged := s.book.forged ||
        (r.isOk && !record.any fun x => (j.tenant, bV j.p.account, x) ∈ s.book.stolen) })) <$>
      (verified I j.p stale resp).run
  | .own i hid stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      book.tried := s.book.tried + Raid.Site.tries hid r
      book.failed := s.book.failed || (hid && !rogue && s.book.made[i]?.any fun m =>
        !m.rogue && r.toOption.map (bV ·.secret) ≠ some m.secret) })) <$> (verified I j.p stale resp).run

def close (j : ℕ) : Site K St SK := { s with jobs := s.jobs.set j none }

noncomputable def step (b : Bool) : ∀ q : Op, Site K St SK → PMF (Run η (q.Ans × Site K St SK))
  | .key, s => .pure do
    let some (sk, pk, kref) ← Run.ask ans .gen | pure (none, s)
    let k ← Run.ask ans (.validate pk kref)
    pure (some (pk, kref), { s with
      book.secrets := s.book.secrets ++ [(kref, sk)], book.keys := s.book.keys ++ k.toList.map (kref, ·) })
  | .load pk kref, s => .pure <| (fun k => (k.isSome, { s with book.keys := s.book.keys ++ k.toList.map (kref, ·) })) <$>
      Run.ask ans (.validate pk kref)
  | .corrupt i, s => .pure <| s.book.secrets[i]?.elim (pure (none, s)) fun k =>
    (fun e => (some e, { s with book.corrupt := (k.1, 0) :: s.book.corrupt })) <$> Run.ask ans (.corrupt k.2)
  | .draw D, s => if s.book.pw.isSome then .pure (pure ((), s)) else
    D.map fun pw => pure ((), { s with book.pw := some (D, pw) })
  | .send tenant msg n, s => .pure (s.send I rates tenant msg n)
  | .enrol c account s₀ s₁, s => .pure <| s.begin c fun w => do
    if ¬(s₀.length = 32 ∧ s₁.length = 32) then throw .malformed
    Prod.map id (Prod.map id (.set <| bV ·)) <$>
      enrol I w account (← s.book.pw.elim (throw .malformed) pure).2 (if b then s₁ else s₀)
  | .verify c account record, s => .pure <| s.begin c fun w => do
    Prod.map id (Prod.map id (.named record)) <$> verify I w account (← s.book.pw.elim (throw .malformed) pure).2 record
  | .rekey c i, s => .pure <| s.begin c fun w => do
    Prod.map id (Prod.map id (.set <| bV ·)) <$> rekey I w (← s.opened[i]?.elim (throw .malformed) pure)
  | .again c i guess, s => .pure <| s.book.made[i]?.elim (pure (.error .malformed, s)) fun m =>
    s.begin { c with tenant := m.tenant } fun w => do
      Prod.map id (Prod.map id (.own i guess.isNone)) <$>
        verify I w m.account (guess.getD (← s.book.pw.elim (throw .malformed) pure).2) (some m.record)
  | .deliver j n, s => .pure <| s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job => do
    let (r, s) ← s.send I rates job.tenant job.msg n
    match r with
    | .error e => pure (.error e, s)
    | .ok resp =>
      Prod.map (fun r => Except.ok (resp, r)) id <$> (s.close j).finish I job resp false
  | .reply j resp, s => .pure <| s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job => do
    let shape ← fun h => Run.val (I.shape h job.p.record.kref.deref) h
    if s.book.holds (bV job.p.record.kref) ∨ shape.any (Channel.isOpen && ·.verifiable) then
      Prod.map id ({ · with book.failed := s.book.failed }) <$>
        (s.close j).finish I job resp (s.book.holds (bV job.p.record.kref) &&
          !(shape.any (Channel.isOpen && ·.verifiable) && bV job.p.record.kref ∈ s.book.secrets.map Prod.fst))
    else pure (.error .malformed, s)
  | .steal i, s => .pure <| pure <| s.book.made[i]?.elim (none, s) fun m => (some m.record, { s with
      book.stolen := (m.tenant, m.account, m.record) :: s.book.stolen
      book.exposed := (m.kref, m.tag) :: s.book.exposed
      book.lost := s.book.lost || m.rogue })
end Site

noncomputable def raid {α} (rates : Array quota.Rate 2#usize) (b : Bool) (judge : α → Raid.Site K St SK → Bool) :
    CodeGame η Op Op.Ans α where
  σ := Site K St SK
  init := pure {}
  step := Site.step I ans rates b
  tick n s := { s with book.corrupt := s.book.corrupt.map (Prod.map id (· + n)) }
  judge a s := judge a s.view
  small
    | .load _ kref => short [kref]
    | .draw D => ∀ pw ∈ D.support, short [pw]
    | .send tenant msg n => short [tenant] ∧ long msg ∧ okNet n
    | .enrol c account _ _ => okCfg c ∧ short [account]
    | .verify c account record => okCfg c ∧ short (account :: record.toList)
    | .rekey c _ => okCfg c
    | .again c _ guess => okCfg c ∧ short guess.toList
    | .deliver _ n => okNet n
    | .reply _ resp => long resp
    | _ => True
  refuse
    | .key | .corrupt _ | .steal _ => none
    | .load .. => false
    | .draw _ => ()
    | .send .. | .enrol .. | .verify .. | .rekey .. | .again .. | .deliver .. | .reply .. => .error .malformed

end Sylvanite.Impl.Pw.RaidPlay
