import Seed.Statement.Capsules
/-! # One long-term secret for each party

The protocol gives each party one long-term secret, and hashes it into the seed of the party's KEM key and into the
secret of its own addresses. This game is the one of Seed.Statement.Capsules with these two values so derived. The
hashes H(kem; ·) and H(own; ·) are one random oracle here, and a call shows both values. A corrupt party shows its
long-term secret. A written-out simulator turns each adversary into one of the game with fresh draws, so the claims
carry over at the price of guesses and collisions of long-term secrets. Seed.Statement.Lazy draws its table lazily.
The session's own coins, which the protocol hashes from this secret and fresh bytes, stay fresh draws. -/
noncomputable section
namespace Seed.Setup
open Classical Common
variable {F S U V P K Y Sd Cn EK DK C L α : Type} [Field F] (p : Setup F S U V P) (kem : Kem Sd Cn EK DK C K)

/-- The long-term secrets, and the table of both hashes. -/
abbrev Lasting (P L Sd K : Type) := (P → L) × (L → Sd × K)
variable {p} in
/-- The draws with each party's key seed and own secret hashed from its long-term secret. -/
def derive (r : p.RDraws K Y Sd Cn) (e : Lasting P L Sd K) : p.RDraws K Y Sd Cn :=
  ({ r.1 with secret := fun | .own a => (e.2 (e.1 a)).2 | n => r.1.secret n }, fun a => (e.2 (e.1 a)).1, r.2.2)

variable (K C L) in
inductive LCall | real (x : p.RCall K C) | hash (l : L) | longTerm (a : P)
variable {p} (Y Sd Cn EK) in
abbrev LCall.Reply : p.LCall K C L → Type
  | .real x => x.Reply Y Sd Cn EK | .hash _ => Sd × K | .longTerm _ => Option L
abbrev LAdversary (K Y Sd Cn EK C L α : Type) := Prog (p.LCall K C L) (LCall.Reply Y Sd Cn EK) α

variable {p} (rule : p.State K → S → V → Bool → Prop)
def lStep : p.LCall K C L → p.RState K C → p.RState K C | .real x, σ => rStep rule x σ | _, σ => σ
def lReply (real : Bool) (z : p.RDraws K Y Sd Cn × Lasting P L Sd K) (σ : p.RState K C) :
    (x : p.LCall K C L) → x.Reply Y Sd Cn EK
  | .real x => rReply (kem := kem) real (derive z.1 z.2) σ x
  | .hash l => z.2.2 l
  | .longTerm a => if a ∈ σ.1.corrupt then some (z.2.1 a) else none
/-- A party of the set W whose long-term secret is l, if there is one. Two such parties are paid for in lasting. -/
def owner (W : Finset P) (sec : P → L) (l : L) : Option P := if h : ∃ a ∈ W, sec a = l then some h.choose else none
/-- Marks the calls to the game with real capsules that o marks. -/
def onReal (p : Setup F S U V P) (o : p.RCall K C → Bool) : p.LCall K C L → Bool | .real x => o x | _ => false

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype L] [Nonempty L]
/-- The chance of an event on the output, the derived draws and the last state. -/
def lPlay (real : Bool) (𝒜 : p.LAdversary K Y Sd Cn EK C L α)
    (E : α → p.RDraws K Y Sd Cn → p.RState K C → Prop) : ℝ :=
  chance (fun z x σ => (lReply kem real z (lStep rule x σ) x, lStep rule x σ)) ({}, fun _ => none) 𝒜
    fun a z σ => E a (derive z.1 z.2) σ

/-- The simulator draws long-term secrets and a table of its own. It answers a hash of a corrupt party's secret by that
party's key seed and own secret, which it asks of the game. -/
def toFresh (𝒜 : p.LAdversary K Y Sd Cn EK C L α) : p.RAdversary K Y Sd Cn EK C α := do
  let e ← sample (unif (Lasting P L Sd K))
  let o ← 𝒜.serve (fun x (σ : p.RState K C) => match x with
    | .real y => (·, rStep rule y σ) <$> call y
    | .longTerm a => pure (if a ∈ σ.1.corrupt then some (e.1 a) else none, σ)
    | .hash l => match owner σ.1.corrupt e.1 l with
      | none => pure (e.2 l, σ)
      | some a => do
        let sd : Option Sd ← call (R := RCall.Reply Y Sd Cn EK) (.kemSeed a)
        let k : Option K ← call (R := RCall.Reply Y Sd Cn EK) (.game (.secret (.own a)))
        pure ((sd.getD (e.2 l).1, k.getD (e.2 l).2), σ)) ({}, fun _ => none)
  pure o.1

variable (p K Y L)
/-- The price of q calls of the hash: each guesses the secret of any party, and two parties may hold one secret. -/
def lasting (P L : Type) [Fintype P] [Fintype L] (q : ℕ) : ℝ := (q + Fintype.card P) * Fintype.card P / Fintype.card L
/-- Each event has nearly the chance that it has for the simulator in the game with fresh draws. -/
def Carries : Prop := ∀ (α : Type) rule real (𝒜 : p.LAdversary K Y Sd Cn EK C L α) (q : ℕ) E,
  𝒜.Calls (· matches .hash _) q →
    |lPlay kem rule real 𝒜 E - rPlay (kem := kem) rule real (toFresh rule 𝒜) E| ≤ lasting P L q
/-- Uniqueness, in the adversary's own counts of calls. -/
def LUnique (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → ∀ rule real (𝒜 : p.LAdversary K Y Sd Cn EK C L Unit) (n q : ℕ),
  𝒜.Calls (p.onReal (· matches .game (.hashPad ..))) n → 𝒜.Calls (· matches .hash _) q →
    lPlay kem rule real 𝒜 (fun _ r σ => OtherValue σ.1 (realize p kem r)) ≤
      (n + Fintype.card S * Fintype.card V * N ^ 2) * ε + lasting P L q
/-- Secrecy, in the adversary's own counts of calls. -/
def LHidden (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → ∀ (𝒜 : p.LAdversary K Y Sd Cn EK C L Bool) (n m q : ℕ),
  𝒜.Calls (p.onReal (· matches .game (.hashKey ..) | .game (.hashPad ..))) n →
  𝒜.Calls (p.onReal (· matches .game (.hashSeed ..))) m → 𝒜.Calls (· matches .hash _) q →
    let ℬ := toFresh Safe 𝒜
    |lPlay kem Safe true 𝒜 (fun b _ _ => b = true) - lPlay kem Safe false 𝒜 (fun b _ _ => b = true)| ≤
      2 * lasting P L q + (n / Fintype.card K + m / Fintype.card F ^ p.a +
        ∑ c ∈ Finset.univ.filter (fun c : S × F × F => c.2.1 ∈ p.committee c.1 ∧ c.2.2 ∈ p.committee c.1),
          (|kem.cca (toCca (kem := kem) Safe false ℬ c) true - kem.cca (toCca (kem := kem) Safe false ℬ c) false| +
            kem.fails + (n + 2 * Fintype.card S * N ^ 2) / Fintype.card K))
def LClaim : Prop := p.Carries K Y L kem ∧ ∀ N ε, p.LUnique K Y L kem N ε ∧ p.LHidden K Y L kem N ε
end Seed.Setup
