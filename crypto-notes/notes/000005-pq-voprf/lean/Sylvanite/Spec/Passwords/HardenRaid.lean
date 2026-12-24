import Sylvanite.Spec.Passwords.HardenGame
/-!
Hardening against an adversary that steals records, talks to the service, tries passwords at the front
door, corrupts keys or plants its own, and answers in the place of the service.
It extends message hiding and forward security of Lai et al. (USENIX Security 2018, Fig. 2 and 6); there are no
update tokens. One password is hidden; it may be set many times, under many keys, tenants and accounts.
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Harden

variable {K St SK : Type} (shape : Bytes → Option Shape)

/-- The channel to the service: authentic, or open to replies without the key. -/
class Channel where
  isOpen : Bool
abbrev Channel.closed : Channel := ⟨false⟩
abbrev Channel.opened : Channel := ⟨true⟩

variable [Channel]
/-- An open channel is considered for verifiable suites only. -/
def Channel.lets (sh : Shape) : Bool := Channel.isOpen && sh.verifiable

/-- Replies without the key are let through only if the scheme is verifiable (`ver`). -/
class Ver (ver : Bool) : Prop where
  out : ∀ k sh, shape k = some sh → Channel.lets sh → ver
instance : Ver shape true := ⟨fun _ _ _ _ => rfl⟩
instance {shape ver} : @Ver shape .closed ver := @Ver.mk _ .closed _ fun _ _ _ h => nomatch h

inductive Op
  /-- The service makes a key, or the adversary offers one; the web server validates it. -/
  | key
  | load (pk kref : Bytes)
  | corrupt (i : ℕ)
  /-- Draws the password. Only the first call counts. -/
  | draw (D : PMF Bytes)
  /-- Any message to the service, as any tenant. -/
  | send (tenant msg : Bytes) (net : Net)
  /-- The web server starts to set the password with the data key `s_b`, to check it against any record, or to
  move a stale record that has opened. Each shows the message. -/
  | enrol (c : Cfg) (account s₀ s₁ : Bytes)
  | verify (c : Cfg) (account : Bytes) (record : Option Bytes)
  | rekey (c : Cfg) (i : ℕ)
  /-- A check against the record number `i` that it made, with the password or with the adversary's guess. -/
  | again (c : Cfg) (i : ℕ) (guess : Option Bytes)
  /-- The service gets the message of call `j` and the web server its reply. A refused call stays open. -/
  | deliver (j : ℕ) (net : Net)
  /-- The adversary replies to call `j`, if it holds the key or the channel lets it. -/
  | reply (j : ℕ) (resp : Bytes)
  | steal (i : ℕ)

abbrev Op.Ans : Op → Type
  | .key => Option (Bytes × Bytes)
  | .load .. => Bool
  | .corrupt _ => Option Bytes
  | .draw _ => Unit
  | .deliver .. => Except Err (Bytes × Except Err Unit)
  | .reply .. => Except Err Unit
  | .steal _ => Option Bytes
  | _ => Except Err Bytes

/-- A record that the web server made; `rogue` if the adversary gave a reply that `bends`. -/
structure Made where
  (tenant account kref tag record secret : Bytes)
  rogue : Bool

inductive Kind
  | set (secret : Bytes)
  /-- A check against a record of the adversary's, or against a record that was made, with the password or not. -/
  | named (record : Option Bytes) (stale : Bool)
  | own (i : ℕ) (hidden stale : Bool)

structure Job (St : Type) where
  (tenant msg : Bytes)
  p : Waiting St
  kind : Kind

structure Site (K St SK : Type) where
  /-- The service's keys, and the keys that the web server validated. -/
  secrets : List (Key SK) := []
  keys : List (Key K) := []
  pw : Option (PMF Bytes × Bytes) := none
  cache : List (Bytes × Bytes) := []
  quota : Quota := fun _ => (0, 0)
  jobs : List (Option (Job St)) := []
  opened : List Opened := []
  made : List Made := []
  /-- The requests that the service evaluated, and those that the web server made. -/
  (asked mine : List Ask := [])
  /-- Each evaluation with its time. -/
  calls : List (Ask × ℕ) := []
  /-- The keys and tags of stolen records, and of checks begun against records of the adversary's. -/
  exposed : List (Bytes × Bytes) := []
  /-- The tenant, account and bytes of each stolen record. -/
  stolen : List (Bytes × Bytes × Bytes) := []
  /-- Corrupt keys, with the adversary's hash queries since. -/
  corrupt : List (Bytes × ℕ) := []
  /-- Guesses at the web server. -/
  tried : ℕ := 0
  /-- A reply that `bends` answered a check against a record of the adversary's, or a `rogue` record was stolen. -/
  lost : Bool := false
  /-- A record opened that was not stolen for that tenant and account, or the decoy opened. -/
  forged : Bool := false
  /-- The service answered, and an enrolment failed, or a record that is not `rogue` did not give its data key to
  the password. -/
  failed : Bool := false

namespace Site
variable (rates : Rate × Rate) (s : Site K St SK)

def send (tenant msg : Bytes) (n : Net) : Hon K St SK (Except Err Bytes × Site K St SK) := do
  let live := (n.live.filterMap (s.secrets[·]?)).map fun k => (k.1, k)
  let seen id := if n.hit id then s.cache.lookup id else none
  let (r, asked) ← (serve shape live seen rates tenant msg n.now n.full s.quota).run.sim logged s.asked
  let s := { s with asked, calls := (asked.take (asked.length - s.asked.length)).map (·, n.now) ++ s.calls }
  pure <| match r with
    | .error e => (.error e, s)
    | .ok (out, fresh, quota) => (out.elim (.error .oprf) .ok, { s with quota, cache := fresh ++ s.cache })

/-- The call takes the next number. -/
def begin (c : Cfg) (first : Web K → Party K St SK (Bytes × Waiting St × Kind)) :
    Hon K St SK (Except Err Bytes × Site K St SK) := do
  match ← (c.web s.keys >>= first).run with
  | .error e => pure (.error e, { s with jobs := s.jobs ++ [none] })
  | .ok (m, p, kind) =>
  let reqs := ((readMsg.all m).toOption.map (·.2.2)).getD []
  pure (.ok m, { s with
    jobs := s.jobs ++ [some ⟨c.tenant, m, p, kind⟩]
    mine := reqs.map (p.record.kref, p.tag, ·) ++ s.mine
    exposed := if kind matches .named (some _) _ then (p.record.kref, p.tag) :: s.exposed else s.exposed })

/-- A guess counts unless the reply was rejected. -/
def tries {α} (hidden : Bool) : Except Err α → ℕ
  | .error .badServer => 0
  | _ => if hidden then 0 else 1

/-- The second step of a call. -/
def finish (j : Job St) (resp : Bytes) (rogue : Bool) : Hon K St SK (Except Err Unit × Site K St SK) :=
  match j.kind with
  | .set secret => (fun r => (r.map fun _ => (), { s with
      made := s.made ++ r.toOption.toList.map (⟨j.tenant, j.p.account, j.p.record.kref, j.p.tag, ·, secret, rogue⟩)
      failed := s.failed || (!rogue && !r.isOk) })) <$> (enrolled j.p secret resp).run
  | .named record stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      lost := s.lost || (rogue && record.isSome)
      forged := s.forged || (r.isOk && !record.any fun x => (j.tenant, j.p.account, x) ∈ s.stolen) })) <$>
      (verified j.p stale resp).run
  | .own i hidden stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      tried := s.tried + tries hidden r
      failed := s.failed || (hidden && !rogue && s.made[i]?.any fun m =>
        !m.rogue && r.toOption.map (·.secret) ≠ some m.secret) })) <$> (verified j.p stale resp).run

def close (j : ℕ) : Site K St SK := { s with jobs := s.jobs.set j none }

/-- The adversary holds the key: it is corrupt, or not the service's. -/
def holds (kref : Bytes) : Bool := kref ∈ s.corrupt.map Prod.fst ∨ kref ∉ s.secrets.map Prod.fst

/-- Its reply then counts as following a function of its choice, unless the channel is open, the suite verifiable and the key
the service's. -/
def bends (kref : Bytes) : Bool :=
  s.holds kref && !((shape kref).any Channel.lets && kref ∈ s.secrets.map Prod.fst)

noncomputable def step (b : Bool) : ∀ q : Op, Site K St SK → Hon K St SK (q.Ans × Site K St SK)
  | .key, s => do
    let some (sk, pk, kref) ← Comp.ask (R := Call.Ans) (.oprf .gen) | pure (none, s)
    let k ← Comp.ask (R := Call.Ans) (.oprf (.validate pk kref))
    pure (some (pk, kref), { s with secrets := s.secrets ++ [(kref, sk)], keys := s.keys ++ k.toList.map (kref, ·) })
  | .load pk kref, s => (fun k => (k.isSome, { s with keys := s.keys ++ k.toList.map (kref, ·) })) <$>
      Comp.ask (R := Call.Ans) (.oprf (.validate pk kref))
  | .corrupt i, s => s.secrets[i]?.elim (pure (none, s)) fun k =>
    (fun e => (some e, { s with corrupt := (k.1, 0) :: s.corrupt })) <$>
      Comp.ask (R := Call.Ans) (.oprf (.corrupt k.2))
  | .draw D, s => if s.pw.isSome then pure ((), s) else
    (fun pw => ((), { s with pw := some (D, pw) })) <$> Comp.coin D
  | .send tenant msg n, s => s.send shape rates tenant msg n
  | .enrol c account s₀ s₁, s => s.begin c fun w => do
    check .malformed (s₀.length = 32 ∧ s₁.length = 32)
    Prod.map id (Prod.map id .set) <$> enrol shape w account (← need .malformed s.pw).2 (some (if b then s₁ else s₀))
  | .verify c account record, s => s.begin c fun w => do
    Prod.map id (Prod.map id (.named record)) <$> verify shape w account (← need .malformed s.pw).2 record
  | .rekey c i, s => s.begin c fun w => do
    Prod.map id (Prod.map id .set) <$> rekey shape w (← need .malformed s.opened[i]?)
  | .again c i guess, s => s.made[i]?.elim (pure (.error .malformed, s)) fun m =>
    s.begin { c with tenant := m.tenant } fun w => do
      Prod.map id (Prod.map id (.own i guess.isNone)) <$>
        verify shape w m.account (guess.getD (← need .malformed s.pw).2) (some m.record)
  | .deliver j n, s => s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job => do
    let (r, s) ← s.send shape rates job.tenant job.msg n
    match r with
    | .error e => pure (.error e, s)
    | .ok resp => Prod.map (fun r => Except.ok (resp, r)) id <$>
      (s.close j).finish job resp false
  | .reply j resp, s => s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job =>
    if s.holds job.p.record.kref ∨ (shape job.p.record.kref).any Channel.lets then
      Prod.map id ({ · with failed := s.failed }) <$> (s.close j).finish job resp (s.bends shape job.p.record.kref)
    else pure (.error .malformed, s)
  | .steal i, s => pure <| s.made[i]?.elim (none, s) fun m => (some m.record, { s with
      stolen := (m.tenant, m.account, m.record) :: s.stolen
      exposed := (m.kref, m.tag) :: s.exposed
      lost := s.lost || m.rogue })

/-- The account that a call names, with the data key to seal and the handle to keep. -/
def given (b : Bool) : Op → Option (Bytes × Option Bytes × Option Bytes)
  | .enrol _ a s₀ s₁ => some (a, some (if b then s₁ else s₀), none)
  | .verify _ a _ => some (a, none, none)
  | .rekey _ i => s.opened[i]?.map fun o => (o.account, some o.secret, some o.handle)
  | .again _ i _ => s.made[i]?.map (·.account, none, none)
  | _ => none

/-- After the call `q` from `old`, the new call has another account, data key or handle than it was given, or a
record has opened under another account or handle than its call's. -/
def drifts (b : Bool) (q : Op) (old : Site K St SK) : Bool :=
  ((old.given b q).any fun g => s.jobs.getLast?.join.any fun j => j.p.account ≠ g.1 ∨
    (g.2.1.any fun k => match j.kind with | .set k' => k' ≠ k | _ => false) ∨ g.2.2.any (j.p.record.handle ≠ ·)) ||
  match q with
  | .deliver i _ | .reply i _ => old.jobs[i]?.join.any fun j => (s.opened.drop old.opened.length).any fun o =>
      (o.account, o.handle) ≠ (j.p.account, j.p.record.handle)
  | _ => false

/-- The distinct requests of others that were evaluated, summed over the exposed keys and tags. -/
def online : ℕ := (s.asked.dedup.filter fun a => a ∉ s.mine ∧ (a.1, a.2.1) ∈ s.exposed).length

/-- The guesses so far: online, at the web server and, if `offline` is set (for classical adversaries), one for each
hash query since the first corruption of an exposed key. The count is infinite in three cases: such a
corruption without `offline`, an exposed key that the adversary planted, and `lost`. -/
noncomputable def guesses (offline : Bool) : ℕ∞ :=
  if s.lost ∨ ∃ e ∈ s.exposed, e.1 ∉ s.secrets.map Prod.fst then ⊤ else
  s.online + s.tried + ((s.corrupt.filter fun c => ∃ e ∈ s.exposed, e.1 = c.1).map fun c =>
    if offline then (c.2 : ℕ∞) else ⊤).foldr max 0

/-- At most `g` guesses, and a law under which `g'` passwords have probability at most `p`. -/
def Fair (offline : Bool) (g g' : ℕ) (p : ℝ≥0∞) : Prop :=
  s.guesses offline ≤ g ∧ ∀ d ∈ s.pw, Dict g' p d.1
end Site

noncomputable def raid {α} (rates : Rate × Rate) (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop) :
    Game Op Op.Ans α where
  σ := Site
  init := pure {}
  step := Site.step shape rates b
  tick n s := { s with corrupt := s.corrupt.map (Prod.map id (· + n)) }
  judge a s := by classical exact decide (win a s)

variable (rates : Rate × Rate) (offline : Bool) (g : ℕ) (p : ℝ≥0∞)
/-- The adversary names the password. -/
noncomputable def guessing :=
  raid shape rates false fun (x : Bytes) s => s.pw.map Prod.snd = some x ∧ s.Fair offline g (g + 1) p
/-- The adversary tells which data keys the records hold. -/
noncomputable def sealed (b : Bool) := raid shape rates b fun (b' : Bool) s => b' ∧ s.Fair offline g g p
/-- The adversary makes, changes or moves a record so that the password opens it. Putting back an older stolen
record does not count. -/
noncomputable def forging := raid shape rates false fun (_ : Unit) s => s.forged ∧ s.Fair offline g g p
/-- The right password does not open an honest record, or a call `drifts`. -/
noncomputable def failing : Game Op Op.Ans Unit :=
  { raid shape rates false fun (_ : Unit) s => s.failed with
    step := fun q s => (fun o => (o.1, { o.2 with failed := o.2.failed || o.2.drifts false q s })) <$>
      Site.step shape rates false q s }

end Sylvanite.Pw.Raid
