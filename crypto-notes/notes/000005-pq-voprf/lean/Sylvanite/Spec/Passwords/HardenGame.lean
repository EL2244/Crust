import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Passwords.Harden
/-!
The games for hardening against a malicious service, after those of password-hardened encryption (Lai et al.,
USENIX Security 2018, Fig. 3-5); theft of records is in HardenRaid. Differences: many records, keys and
tenants, and adaptive calls; the web server has no key of its own, so the service is not given the records;
verdicts are shown to it.
-/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final

variable {K St SK : Type} (shape : Bytes → Option Shape)

/-- The web server's settings. Keys are named by position, the current one first. -/
structure Cfg where
  tenant : Bytes
  key : ℕ
  older : List ℕ
  stretch : Stretch
  decoy : Bytes

def Cfg.web (c : Cfg) (keys : List (Key K)) : Party K St SK (Web K) := do
  check .malformed (c.stretch.ok ∧ c.decoy.length = 32)
  pure ⟨c.tenant, ← need .unknownKey keys[c.key]?, c.older.filterMap (keys[·]?), c.stretch, c.decoy⟩

/-- The keys that the service still holds, the time, whether the quota table refuses the name, and which
entries the cache still has. -/
structure Net where
  live : List ℕ
  now : ℕ
  full : Bool
  hit : Bytes → Bool

/-- A key reference, a tag and a request. -/
abbrev Ask := Bytes × Bytes × Bytes

/-! ### The service is malicious -/

inductive Rogue
  | load (pk kref : Bytes)
  | enrol (c : Cfg) (account pw secret : Bytes)
  | verify (c : Cfg) (account pw : Bytes) (record : Option Bytes)
  | rekey (c : Cfg) (i : ℕ)
  /-- Delivers a reply to call `j`. Gives the record, or the data key. -/
  | finish (j : ℕ) (resp : Bytes)

abbrev Rogue.Ans : Rogue → Type
  | .load .. => Bool
  | _ => Except Err Bytes

/-- A call in progress with its password, and the data key or the record and whether it is stale. -/
structure Job (St : Type) where
  p : Waiting St
  pw : Bytes
  kind : Bytes ⊕ (Option Bytes × Bool)

/-- A record that was made or opened under a tag for an account and password, with the data key. -/
structure Entry where
  (record tag account pw secret : Bytes)
  deriving DecidableEq

structure Shop (K St : Type) where
  keys : List (Key K) := []
  jobs : List (Option (Job St)) := []
  opened : List (Opened × Bytes) := []
  log : List Entry := []
  /-- The record, tag, account and password of each check that was denied. -/
  denied : List (Option Bytes × Bytes × Bytes × Bytes) := []

namespace Shop
variable (s : Shop K St)

/-- Every call takes a number. -/
def begin (c : Cfg) (first : Web K → Party K St SK (Bytes × Job St)) :
    Hon K St SK (Except Err Bytes × Shop K St) :=
  (fun r => (r.map Prod.fst, { s with jobs := s.jobs ++ [r.toOption.map Prod.snd] })) <$>
    (c.web s.keys >>= first).run

def step : ∀ q : Rogue, Shop K St → Hon K St SK (q.Ans × Shop K St)
  | .load pk kref, s => (fun k => (k.isSome, { s with keys := s.keys ++ k.toList.map (kref, ·) })) <$>
      Comp.ask (R := Call.Ans) (.oprf (.validate pk kref))
  | .enrol c account pw secret, s => s.begin c fun w => do
    check .malformed (secret.length = 32)
    let (m, p, secret) ← enrol shape w account pw (some secret)
    pure (m, ⟨p, pw, .inl secret⟩)
  | .verify c account pw record, s => s.begin c fun w => do
    let (m, p, stale) ← verify shape w account pw record
    pure (m, ⟨p, pw, .inr (record, stale)⟩)
  | .rekey c i, s => s.begin c fun w => do
    let (o, pw) ← need .malformed s.opened[i]?
    let (m, p, secret) ← rekey shape w o
    pure (m, ⟨p, pw, .inl secret⟩)
  | .finish j resp, s =>
    let t := { s with jobs := s.jobs.set j none }
    match s.jobs[j]?.join with
    | none => pure (.error .malformed, s)
    | some ⟨p, pw, .inl secret⟩ => (fun r =>
        (r, { t with log := r.toOption.toList.map (⟨·, p.tag, p.account, pw, secret⟩) ++ s.log })) <$>
        (enrolled p secret resp).run
    | some ⟨p, pw, .inr (record, stale)⟩ => (fun r => match r with
        | .ok o => (.ok o.secret, { t with
            opened := s.opened ++ [(o, pw)], log := ⟨record.getD [], p.tag, p.account, pw, o.secret⟩ :: s.log })
        | .error e => (.error e, { t with
            denied := if e = .denied then (record, p.tag, p.account, pw) :: s.denied else s.denied })) <$>
        (verified p stale resp).run
end Shop

def rogue (win : ∀ {K St}, Shop K St → Bool) : Game Rogue Rogue.Ans Unit where
  σ K St _ := Shop K St
  init := pure {}
  step := Shop.step shape
  tick _ s := s
  judge _ s := win s

/-- Binding: one record, honest or not, stands for two tenants, accounts, passwords or data keys; or a check
without a record succeeds. -/
def binding := rogue shape fun s => s.log.any fun l => l.record = [] ∨ ∃ l' ∈ s.log, l.record = l'.record ∧ l ≠ l'
/-- A password is called wrong for a record that was made, or opens at another time, with it. -/
def denying := rogue shape fun s => s.log.any fun l => (some l.record, l.tag, l.account, l.pw) ∈ s.denied

/-! ### The malicious service, without calls to the web server, learns neither passwords,
names nor data keys

It learns handles, verdicts, which records are stale, and when an unknown account is tried again. -/

inductive Blind
  | load (pk kref : Bytes)
  | enrol (c : Cfg) (account pw secret : Bytes × Bytes)
  /-- A check against stored record `i`, or for an account that has none. -/
  | verify (c : Cfg) (target : ℕ ⊕ (Bytes × Bytes)) (pw : Bytes × Bytes)
  | rekey (c : Cfg) (i : ℕ)
  | finish (j : ℕ) (resp : Bytes)

abbrev Blind.Ans : Blind → Type
  | .load .. => Bool
  | .finish .. => Except Err Unit
  | _ => Except Err Bytes

/-- Both accounts and both passwords. -/
abbrev Sides := (Bytes × Bytes) × (Bytes × Bytes)

structure Back (K St : Type) where
  shop : Shop K St := {}
  decoy : Bytes
  /-- The sides of each call, with whether it enrols; of each record that opened; of each stored record. -/
  jobs : List (Sides × Bool) := []
  opened : List Sides := []
  stored : List (Bytes × Sides) := []
  unknown : List (Bytes × Bytes) := []

namespace Back
variable (b : Bool) (s : Back K St)
def pick (x : Bytes × Bytes) : Bytes := if b then x.2 else x.1

def begin (q : Cfg → Rogue) (c : Cfg) (v : Sides) (enrols : Bool)
    (h : ∀ c, (q c).Ans = Except Err Bytes := by intro; rfl) : Hon K St SK (Except Err Bytes × Back K St) :=
  (fun o => (h _ ▸ o.1, { s with shop := o.2, jobs := s.jobs ++ [(v, enrols)] })) <$>
    s.shop.step shape (q { c with decoy := s.decoy })

/-- A check is refused if its password is right on one side only, or if it repeats an unknown account on
one side only. -/
def step : ∀ q : Blind, Back K St → Hon K St SK (q.Ans × Back K St)
  | .load pk kref, s => Prod.map id ({ s with shop := · }) <$> s.shop.step shape (.load pk kref)
  | .enrol c a pw secret, s => if secret.1.length ≠ secret.2.length then pure (.error .malformed, s) else
    s.begin shape (.enrol · (pick b a) (pick b pw) (pick b secret)) c (a, pw) true
  | .verify c (.inl i) pw, s =>
    match s.stored[i]? with
    | some (r, a, e) => if (pw.1 = e.1) ≠ (pw.2 = e.2) then pure (.error .malformed, s) else
      s.begin shape (.verify · (pick b a) (pick b pw) (some r)) c (a, pw) false
    | none => pure (.error .malformed, s)
  | .verify c (.inr a) pw, s =>
    if ∃ u ∈ s.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then pure (.error .malformed, s) else
    begin shape { s with unknown := a :: s.unknown } (.verify · (pick b a) (pick b pw) none) c (a, pw) false
  | .rekey c i, s => s.opened[i]?.elim (pure (.error .malformed, s)) fun v =>
    s.begin shape (.rekey · i) c v true
  | .finish j resp, s => (fun o => (o.1.map fun _ => (), match o.1, s.jobs[j]? with
      | .ok r, some (v, true) => { s with shop := o.2, stored := s.stored ++ [(r, v)] }
      | .ok _, some (v, false) => { s with shop := o.2, opened := s.opened ++ [v] }
      | _, _ => { s with shop := o.2 })) <$> s.shop.step shape (.finish j resp)
end Back

def oblivious (b : Bool) : Game Blind Blind.Ans Bool where
  σ K St _ := Back K St
  init := (fun d => { decoy := d }) <$> Comp.ask (R := Call.Ans) (.rand 32)
  step := Back.step shape b
  tick _ s := s
  judge b' _ := b'

end Sylvanite.Pw.Harden
