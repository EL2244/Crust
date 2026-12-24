import Sylvanite.Spec.Lemmas.Math.Passwords.Thief
import Sylvanite.Spec.Passwords.HardenGame
/-! A smaller form of the raid: exchanges are atomic and keys are honest. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final

variable {K St SK : Type} (shape : Bytes → Option Shape)

namespace Site
variable (rates : Rate × Rate) (s : Site K SK)

def send (tenant msg : Bytes) (n : Net) : Hon K St SK (Except Err Bytes × Site K SK) := do
  let live := (n.live.filterMap (s.keys[·]?)).map fun k => (k.1, k.1, k.2.1)
  let seen id := if n.hit id then s.cache.lookup id else none
  let (r, asked) ← (serve shape live seen rates tenant msg n.now n.full s.quota).run.sim logged s.asked
  pure <| match r with
    | .error e => (.error e, { s with asked })
    | .ok (out, fresh, quota) =>
      (out.elim (.error .oprf) .ok, { s with asked, quota, cache := fresh ++ s.cache })

/-- The first step, the service, the second step. -/
def exchange {β γ : Type} (c : Cfg) (n : Net) (expose : Bool) (first : Web K → Party K St SK (Bytes × Waiting St × β))
    (second : Waiting St → β → Bytes → Party K St SK γ) :
    Hon K St SK (Seen γ × Site K SK) := do
  match ← (c.web (s.keys.map fun k => (k.1, k.2.2)) >>= first).run with
  | .error e => pure (.error e, s)
  | .ok (m, p, b) =>
  let reqs := ((readMsg.all m).toOption.map (·.2.2)).getD []
  let s := { s with
    mine := reqs.map (p.record.kref, p.tag, ·) ++ s.mine
    exposed := if expose then (p.record.kref, p.tag) :: s.exposed else s.exposed }
  match ← s.send shape rates c.tenant m n with
  | (.error e, s) => pure (.ok (m, .error e), s)
  | (.ok resp, s) => (fun r => (.ok (m, .ok (resp, r)), s)) <$> (second p b resp).run

def store (c : Cfg) (n : Net) (stolen : Bool) (first : Web K → Party K St SK (Bytes × Waiting St × Bytes)) :
    Hon K St SK (Seen (Option Bytes) × Site K SK) := do
  let (r, s) ← s.exchange shape rates c n stolen first fun p secret resp =>
    (c.tenant, p.account, ·, secret) <$> enrolled p secret resp
  let got := (result r).map (·.toOption)
  pure (shown (fun m => if stolen then some m.2.2.1 else none) r,
    { s with made := s.made ++ got.join.toList, failed := s.failed || got == some none })

def test (c : Cfg) (n : Net) (expose : Bool) (account : Bytes) (record : Option Bytes) :
    Hon K St SK (Seen Unit × Site K SK) := do
  let (r, s) ← s.exchange shape rates c n expose
    (fun w => do verify shape w account (← need .malformed s.pw).2 record) verified
  let got := (result r).map (·.toOption)
  pure (shown (fun _ => ()) r, { s with
    opened := s.opened ++ got.join.toList
    failed := s.failed || s.made.any fun m => (m.1, m.2.1, some m.2.2.1) = (c.tenant, account, record) ∧
      got.any (·.map (·.secret) ≠ some m.2.2.2) })

noncomputable def step (b : Bool) : ∀ q : Thief, Site K SK → Hon K St SK (q.Ans × Site K SK)
  | .key, s => do
    let some (sk, pk, kref) ← Comp.ask (R := Call.Ans) (.oprf .gen) | pure (none, s)
    let some k ← Comp.ask (R := Call.Ans) (.oprf (.validate pk kref)) | pure (none, s)
    pure (some (pk, kref), { s with keys := s.keys ++ [(kref, sk, k)] })
  | .corrupt i, s => s.keys[i]?.elim (pure (none, s)) fun k =>
    (fun e => (some e, { s with corrupt := (k.1, 0) :: s.corrupt })) <$>
      Comp.ask (R := Call.Ans) (.oprf (.corrupt k.2.1))
  | .draw D, s => if s.pw.isSome then pure ((), s) else
    (fun pw => ((), { s with pw := some (D, pw) })) <$> Comp.coin D
  | .send tenant msg n, s => s.send shape rates tenant msg n
  | .enrol c account s₀ s₁ stolen n, s => s.store shape rates c n stolen fun w => do
    check .malformed (s₀.length = 32 ∧ s₁.length = 32)
    enrol shape w account (← need .malformed s.pw).2 (some (if b then s₁ else s₀))
  | .verify c account record n, s => s.test shape rates c n true account record
  | .rekey c i stolen n, s =>
    s.store shape rates c n stolen fun w => do rekey shape w (← need .malformed s.opened[i]?)
  | .again c i n, s => s.made[i]?.elim (pure (.error .malformed, s)) fun m =>
    s.test shape rates { c with tenant := m.1 } n false m.2.1 (some m.2.2.1)

/-- The distinct requests of others that were evaluated, summed over the exposed keys and tags. -/
def online : ℕ :=
  (s.asked.dedup.filter fun a => a ∉ s.mine ∧ (a.1, a.2.1) ∈ s.exposed).length

/-- The guesses allowed so far. Once an exposed key is corrupt, each hash query is a guess if `offline` is set
(for classical adversaries), and the count is infinite if not. -/
noncomputable def guesses (offline : Bool) : ℕ∞ :=
  s.online + ((s.corrupt.filter fun c => ∃ m ∈ s.exposed, m.1 = c.1).map fun c =>
    if offline then (c.2 : ℕ∞) else ⊤).foldr max 0

/-- At most `g` guesses, and a law under which `g'` passwords have probability at most `p`. -/
def Fair (offline : Bool) (g g' : ℕ) (p : ℝ≥0∞) : Prop :=
  s.guesses offline ≤ g ∧ ∀ d ∈ s.pw, Dict g' p d.1
end Site

noncomputable def thief {α} (rates : Rate × Rate) (b : Bool) (win : ∀ {K SK}, α → Site K SK → Prop) :
    Game Thief Thief.Ans α where
  σ K _ SK := Site K SK
  init := pure {}
  step := Site.step shape rates b
  tick n s := { s with corrupt := s.corrupt.map (Prod.map id (· + n)) }
  judge a s := by classical exact decide (win a s)

/-- The adversary names the password. -/
noncomputable def guessing (rates : Rate × Rate) (offline : Bool) (g : ℕ) (p : ℝ≥0∞) :=
  thief shape rates false fun (x : Bytes) s => s.pw.map Prod.snd = some x ∧ s.Fair offline g (g + 1) p
/-- The adversary tells which data keys the records hold. -/
noncomputable def sealed (rates : Rate × Rate) (offline : Bool) (g : ℕ) (p : ℝ≥0∞) (b : Bool) :=
  thief shape rates b fun (b' : Bool) s => b' ∧ s.Fair offline g g p
/-- The right password does not open an honest record. -/
noncomputable def failing (rates : Rate × Rate) := thief shape rates false fun (_ : Unit) s => s.failed

end Sylvanite.Pw.Harden
