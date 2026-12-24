import Sylvanite.Spec.Passwords.LimitClaims
import Sylvanite.Spec.Math.Passwords.LimitDefs
/-!
Liveness at the bound on refused answers. A last step that a ledger refuses, or a right answer that it drops, counts
as a failure unless the adversary emptied that bucket or a clock reading went back.
Steps run in turn, nothing crashes, and the host and the ledger
do not fail. `Game.through` (Math) is a game with its layer built in.
-/
open ENNReal
namespace Sylvanite.Pw
open Final

/-- The game `g` with a record `ω` of its calls, which reads the state before and after each. The adversary also
wins if `alarm` goes off. -/
def Game.watch {G RG} (g : Game G RG Unit) {ω : Type} (w₀ : ω)
    (note : ∀ {K St SK} (q : G), RG q → (s s' : g.σ K St SK) → ω → ω) (alarm : ω → Bool) : Game G RG Unit where
  σ K St SK := g.σ K St SK × ω
  init := (·, w₀) <$> g.init
  step q s := (fun o => (o.1, o.2, note q o.1 s.1 o.2 s.2)) <$> g.step q s.1
  tick n s := (g.tick n s.1, s.2)
  judge a s := g.judge a s.1 || alarm s.2

namespace Limit
/-- The latest time on any call with this ledger's number, and lost units: bucket and time. -/
structure Tally where
  clock : ℕ := 0
  lost : List (ℕ × ℕ) := []

variable (r : Rate) (b : Tally) (now : ℕ)
/-- A call at the time `now` in which the buckets `l` lose a unit. -/
def Tally.after (l : List ℕ) : Tally := ⟨max b.clock now, l.map (·, max b.clock now) ++ b.lost⟩
/-- Since some time `t`, bucket `i` has lost at least `burst + (now - t) / every` units. -/
def Tally.Emptied (i : ℕ) : Prop := ∃ t ≤ now, allowance (r, r) t now ≤ b.lost.countP fun x => x.1 = i ∧ t ≤ x.2
/-- The same if the clock has not run backwards (`excuses_iff`); else each `every` that it went back counts as a unit. -/
def Tally.Excuses (i : ℕ) : Prop := ∃ t ≤ max b.clock now,
  now + r.burst * r.every < t + r.every * (b.lost.countP (fun x => x.1 = i ∧ t ≤ x.2) + 1)

def waits {α} : Except Err α → Bool | .error (.limited _) => true | _ => false
end Limit
open Limit

/-- How a call with its answer is read, given the states before and after: an honest answer was refused; the buckets
that lost a unit through the adversary; the call failed for want of a unit in buckets for which there is no excuse. -/
structure Eye {G RG} (g : Game G RG Unit) where
  snub : ∀ {K St SK} (q : G), RG q → (s s' : g.σ K St SK) → Prop
  lied : ∀ {K St SK} (q : G), RG q → (s s' : g.σ K St SK) → List ℕ
  starved : ∀ {K St SK} (q : G), RG q → (s s' : g.σ K St SK) → (excused : ℕ → Prop) → Prop

namespace Eye
variable {G : Type} {RG : G → Type} {g : Game G RG Unit} (e : Eye g) (r : Rate) {u t₀ t₁ : ℕ}
open Classical

/-- Without ledgers: the adversary also wins if an honest answer is refused. -/
noncomputable def heeded : Game G RG Unit :=
  g.watch false (fun q a s s' x => x || decide (e.snub q a s s')) id

/-- The tallies hold the units lost through the adversary. -/
noncomputable def note {K St SK} (q : Timed G u t₀ t₁) (a : RG q.1) (s s' : g.σ K St SK) (w : (Fin u → Tally) × Bool) :
    (Fin u → Tally) × Bool :=
  let (b, now) := (w.1 q.2.1, q.2.2.1)
  (Function.update w.1 q.2.1 (b.after now (e.lied q.1 a s s')),
    w.2 || decide (e.snub q.1 a s s' ∨ e.starved q.1 a s s' (b.Excuses r now)))

/-- Behind the ledgers of `F`. -/
noncomputable def live (F : Front G RG (Timed G u t₀ t₁) (fun q => RG q.1)) : Game (Timed G u t₀ t₁) (fun q => RG q.1) Unit :=
  (g.through F).watch (fun _ => {}, false) (fun q a s s' => e.note r q a s.2 s'.2) (·.2)

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (w : Weights G) (δ : Budget → ℝ≥0∞)

def Heeded : Prop := ∀ A b T, o.Covers w b T A → Γ e.heeded A true ≤ o.at' w b T e.heeded A + δ b

def Live (F : Front G RG (Timed G u t₀ t₁) (fun q => RG q.1)) : Prop := ∀ A b T, o.Covers (w.timed u t₀ t₁) b T A →
  Γ (e.live r F) A true ≤ o.at' w b T e.heeded (F.adv A) + δ b
end Eye

variable (shape : Bytes → Option Shape)

/-- Hardening: what the service answers to a delivered call is honest, and each `reply` is the adversary's. -/
def Raid.eye [Raid.Channel] (rates) : Eye (Raid.failing shape rates) where
  snub
    | .deliver .., .ok (_, a), _, _ => bad a
    | _, _, _, _ => False
  lied
    | .reply .., a, _, _ => if bad a then [0] else []
    | _, _, _, _ => []
  starved
    | .deliver .., .ok (_, a), _, _, x => waits a ∧ ¬ x 0
    | .reply .., a, _, _, x => waits a ∧ ¬ x 0
    | _, _, _, _, _ => False

end Sylvanite.Pw
