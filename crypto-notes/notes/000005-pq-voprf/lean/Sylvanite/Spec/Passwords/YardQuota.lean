import Sylvanite.Spec.Passwords.Yard
import Sylvanite.Spec.Passwords.Allowance
/-! The service's quota for the thief of records of one password, over all keys and moves, on the web server's machine. -/
namespace Sylvanite.Pw.Yard
open Final
variable [Raid.Channel] {K St SK : Type}

/-- One for a call that enrols the hidden password or changes to it, and one for a call that tries it on a `foreign`
record, whether the call succeeds or not. Checks on other records and renewals count nothing. -/
def Op.brings (foreign : Bytes → Bool) : Op → ℕ
  | .enrol _ _ _ none => 1
  | .check _ _ a none => (foreign a).toNat
  | .change _ _ a pw new => new.isNone.toNat + (pw.isNone && foreign a).toNat
  | _ => 0

/-- The account has a record that the web server never stored with the hidden password. -/
def State.foreign (s : State K St SK) (a : Bytes) : Bool := (s.records a).isSome && s.records a ∉ s.past.map (·.2.1)

/-- The service evaluated the requests that count as online guesses in `[t₀, t₁]` only. -/
def Inside (t₀ t₁ : ℕ) (b : Raid.Site K St SK) : Prop :=
  ∀ c ∈ b.calls, c.1 ∉ b.mine → (c.1.1, c.1.2.1) ∈ b.exposed → t₀ ≤ c.2 ∧ c.2 ≤ t₁

/-- The exposed tags are more than `n`; or in some `Window` the service evaluated more than `n` allowances under them,
for anyone and any key; or it holds the online guesses and they are more. Guesses at the web server under tags that
are not exposed are not counted here. -/
def Overdrawn (rates : Rate × Rate) (n : ℕ) (b : Raid.Site K St SK) : Prop :=
  let tags := b.exposed.map (·.2)
  n < tags.dedup.length ∨ ∃ t₀ t₁, Window rates t₀ t₁ ∧
    (n * allowance rates t₀ t₁ < b.calls.countP (fun c => c.1.2.1 ∈ tags ∧ t₀ ≤ c.2 ∧ c.2 ≤ t₁) ∨
      Inside t₀ t₁ b ∧ n * allowance rates t₀ t₁ < b.online)

/-- The game of Yard with the count. -/
noncomputable def overdrawing (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) : Game Op Op.Ans Unit where
  σ K St SK := State K St SK × ℕ
  init := pure ({}, 0)
  step q s := (fun o => (o.1, o.2, s.2 + q.brings s.1.foreign)) <$> State.step shape rates tenant q s.1
  tick _ s := s
  judge _ s := by classical exact decide (Overdrawn rates s.2 s.1.book)

/-- At most `n` calls brought the password, the online guesses lie in `[t₀, t₁]`, there were at most `j` tries at the web server,
and the adversary holds no exposed key and bent no answer that counts. -/
def Spent (n j t₀ t₁ : ℕ) (b : Raid.Site K St SK) (m : ℕ) : Prop :=
  m ≤ n ∧ Inside t₀ t₁ b ∧ b.tried ≤ j ∧ ¬ b.lost ∧ ∀ e ∈ b.exposed, ¬ b.holds e.1

/-- The adversary names the password, has forged no record and has kept to `Spent`, and any set of passwords as large as `n`
allowances plus `j + 1` has mass at most `p`. -/
def Drains (rates : Rate × Rate) (n j t₀ t₁ : ℕ) (p : ENNReal) (x : Bytes) (b : Raid.Site K St SK) (f : Option (Raid.Site K St SK)) (m : ℕ) : Prop :=
  b.pw.map Prod.snd = some x ∧ f = none ∧ Spent n j t₀ t₁ b m ∧ ∀ d ∈ b.pw, Dict (n * allowance rates t₀ t₁ + j + 1) p d.1

/-- The game with the count, won by `Drains`. -/
noncomputable def draining (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) (n j t₀ t₁ : ℕ) (p : ENNReal) :
    Game Op Op.Ans Bytes :=
  { overdrawing shape rates tenant with
    judge := fun x s => by classical exact decide (Drains rates n j t₀ t₁ p x s.1.book s.1.first s.2) }

end Sylvanite.Pw.Yard
