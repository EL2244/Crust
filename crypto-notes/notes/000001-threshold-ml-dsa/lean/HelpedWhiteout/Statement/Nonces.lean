import Flurry.Statement.Leak
import ShortLived.Ledger
/-! # Nonces shown ahead, and hints within a budget

This is the lattice part of the proof, as a game on vectors. A player sees `A` and `t = A s₁ + s₂`. At a place it may ask for the image of
one more nonce (`early`), and at last for `c s + r`, where `r` adds the nonces of the place and one more. A hint on `k` nonces weighs
`|c(ζ)|²/k` at the root `ζ`, and a call that would take the sum of weights past the budget `B` is refused. Early images may be replaced by
uniform vectors (`Flurry.Pool.Smoothed`), and the hints then come from one noisy copy of `s` (`Flurry.Bridge`). -/
noncomputable section
namespace HelpedWhiteout.Nonces
open Common Flurry Classical Function
variable {I σ α : Type} (ρ : Row)
inductive Call (I : Type) | early (i : I) | last (i : I) (c : Fin 256 → ℤ)
abbrev Call.Reply : Call I → Type | early _ => Vec 6 Fq | last .. => Option Pair
abbrev Player (I α : Type) := Mat → Vec 6 Fq → Beside (Call.Reply (I := I)) α
/-- The number of early nonces at each place, and the weight that is spent at each root. -/
structure Count (I : Type) where (off : I → ℕ) (spent : Fin 128 → ℝ)
def Count.empty : Count I := ⟨0, 0⟩
def Count.cost (k : Count I) (i : I) (c : Fin 256 → ℤ) (j : Fin 128) : ℝ := Complex.normSq (ShortLived.atRoot c j) / (k.off i + 1)
def Count.Takes (k : Count I) (i : I) (c : Fin 256 → ℤ) : Prop := ∀ j, k.spent j + k.cost i c j ≤ ρ.B
def Count.more (k : Count I) (i : I) : Count I := { k with off := update k.off i (k.off i + 1) }
def Count.paid (k : Count I) (i : I) (c : Fin 256 → ℤ) : Count I := ⟨update k.off i 0, k.spent + k.cost i c⟩
/-- The real game on the secret `s`, which keeps the sum of the nonces of each place. -/
def real (A : Mat) (s : Pair) : (x : Call I) → Count I × (I → Pair) → PMF (x.Reply × Count I × (I → Pair))
  | .early i, (k, y) => (fun x => (image A x, k.more i, update y i (y i + x))) <$> ρ.wide 1
  | .last i c, (k, y) => if k.Takes ρ i c then (fun x => (some (scale₂ c s + (x + y i)), k.paid i c, update y i 0)) <$> ρ.wide 1
      else pure (none, k, y)
/-- Early images are uniform, and a hint on `k` nonces comes from `hint`. -/
def late {Q : Type} {R : Q → Type} (hint : Ask → Prog Q R (Option Pair)) : (x : Call I) → Count I → Prog Q R (x.Reply × Count I)
  | .early i, k => (·, k.more i) <$> sample (unif _)
  | .last i c, k => if k.Takes ρ i c then (·, k.paid i c) <$> hint ⟨0, k.off i + 1, c⟩ else pure (none, k)
/-- The player as a caller of the leak machine. -/
def deferred (D : Player I α) : Hinted α := fun A t => Prod.fst <$> (D A t).serve (fun
  | .inl y, k => (·, k) <$> call (Sum.inl y)
  | .inr x, k => late ρ (fun a => call (Sum.inr a)) x k) .empty
/-- The player with hints on a secret `s` that `t` does not hold. -/
def apart (D : Player I α) (s : Pair) (A : Mat) (t : Vec 6 Fq) : P α :=
  (deferred ρ D A t).via fun | .inl y => call y | .inr x => (fun r => some (scale₂ x.c s + r)) <$> sample (ρ.wide x.k)
variable (π1 π2 : ℝ)
def chance (D : Player I Prop) : ℝ := Pr do
  let A ← sample (unif Mat); let s ← sample (gauss₂ π1 π2); beside (real ρ A s) (D A (image A s)) (.empty, 0)
def ideal (D : Player I Prop) : ℝ := Pr do
  let A ← sample (unif Mat); let t ← sample (unif _); apart ρ D (← sample (gauss₂ π1 π2)) A t
/-- The leak machine on one row, for a secret that keeps the widths `a`. -/
def machine (a1 a2 : ℝ) : Machine := ⟨fun _ => ρ, π1, π2, a1, a2⟩
/-- When the budget is spent, the secret keeps widths above `a₁` and `a₂`. -/
def Keeps (a1 a2 : ℝ) : Prop := (machine ρ π1 π2 a1 a2).Fits ∧
  ρ.B / (ρ.σ1 ^ 2 - 4) < 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) < 1 / a2 ^ 2 - 1 / π2 ^ 2
/-- A nonce holds a part of widths `s` whose image is within `η` of uniform, as a mean over the matrix. -/
def Even (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s1 s2, Pool.Evens η s1 s2 ∧ 3 ≤ s1 ∧ 3 ≤ s2 ∧ 2 * s1 ^ 2 + 18 ≤ ρ.σ1 ^ 2 ∧ 2 * s2 ^ 2 + 18 ≤ ρ.σ2 ^ 2
/-- The lattice terms for `n` calls, given the terms of MLWE and of the ideal game. -/
def terms (η a1 a2 : ℝ) (n : ℕ) (key last : ℝ) : ℝ :=
  Real.exp (n / 2 ^ 97) * (n * η + rounding n * splitting a1 a2 * (key + rounding n * last))
/-- **The key hides.** For a player with at most `n` calls, the real game is the ideal one up to ML-DSA-65's MLWE. -/
def Hidden : Prop := ∀ (I : Type) (ρ : Row) π1 π2 a1 a2 η, Keeps ρ π1 π2 a1 a2 → Even ρ η → ∀ (D : Player I Prop) (n : ℕ),
  (∀ A t, Law.Calls Sum.isRight (D A t) n) → chance ρ π1 π2 D ≤
    terms η a1 a2 n (World.rom.mlwe65 ((machine ρ π1 π2 a1 a2).toMlwe (deferred ρ D))) (ideal ρ π1 π2 D)
end HelpedWhiteout.Nonces
