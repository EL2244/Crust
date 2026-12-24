import Common.OracleGames.Statement.Probe
import Common.OracleGames.Statement.ReprogramForms
import Common.Prog
import Common.Oracle
import Common.Basic
/-! # Tools for chains of games

The claims here change no bound. Moved says that a table which a host keeps for a private oracle, and which only calls
read, is an oracle below. Averaged and Relabelled move between fixed and drawn oracles and between their names. Overlaid
reads the game Reprogram as a host on a drawn oracle. Older says that law and Coin.law are cases of lazy. Chains says
how steps in root form join. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

def Moved : Prop := ∀ (Z Z' α : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z))
  (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) T T',
  lazy ν (Prod.fst <$> p.serve (keeps ν') T') T =
    lazy (V := Two V V') (fun | .inl z => ν z | .inr z => ν' z) p fun | .inl z => T z | .inr z => T' z
/-- A bound on means that holds at each fixed oracle holds for drawn oracles with countable answers. -/
def Averaged : Prop := ∀ (Z α β : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
  (p' : Prog Z V β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞), (∀ g, ∑' a, fixed g p a * φ a ≤ ∑' b, fixed g p' b * φ' b) →
  ∑' a, lazy ν p (fun _ => none) a * φ a ≤ ∑' b, lazy ν p' (fun _ => none) b * φ' b
/-- Oracles may be read through a one-to-one map of points and maps of values that keep the laws. -/
def Relabelled : Prop := ∀ (Z Z' α : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z))
  (ν' : (z : Z') → PMF (V' z)) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V α), Injective e →
  (∀ z, (ν' (e z)).map (m z) = ν z) →
  lazy ν' (Prod.fst <$> p.serve (fun z _ => (fun v => (m z v, ())) <$> call (e z)) ()) (fun _ => none) = lazy ν p fun _ => none
/-- The host whose state holds the set points alone. -/
def overlay {X S Y : Type} [Fintype Y] [Nonempty Y] (new : Bool) :
    (c : Reprogram.Call X S) → (X → Option Y) → Prog X (fun _ => Y) (c.Reply Y × (X → Option Y))
  | .ask x, F => (·, F) <$> (F x).elim (call x) pure
  | .set p, F => do let z ← sample p; let y ← sample (unif Y); pure (z, if new then update F z.1 (some y) else F)
def Overlaid : Prop := ∀ (X S Y α : Type) [Fintype Y] [Nonempty Y] (D : Reprogram.Player X S Y α) new,
  Reprogram.law new D (fun _ => none) = lazy (fun _ => unif Y) (Prod.fst <$> D.serve (overlay new) fun _ => none) fun _ => none
def Older : Prop := (∀ (α : Type) (p : P α) T, law p T = lazy (fun _ => unif Out) p T) ∧
  ∀ (α : Type) (p : Coin.P α) T, Coin.law p T = lazy (fun _ => unif Out) (ofCoins p) T
/-- An additive bound is a bound in root form, steps join, a larger right side or term keeps a bound, and the root form
gives a bound on the left side. -/
def Chains : Prop := (∀ a b e : ℝ, a ≤ b + e → Near a b 0 e) ∧
  (∀ a b c x x' e e' : ℝ, 0 ≤ b → 0 ≤ c + e' → 0 ≤ e → 0 ≤ x' → Near a b x e → Near b c x' e' → Near a c (x + x') (e + e')) ∧
  (∀ a b b' x x' e e' : ℝ, b + e ≤ b' + e' → x ≤ x' → Near a b x e → Near a b' x' e') ∧
  ∀ a b x e : ℝ, 0 ≤ a → Near a b x e → a ≤ (√(b + e) + x) ^ 2
end Common
