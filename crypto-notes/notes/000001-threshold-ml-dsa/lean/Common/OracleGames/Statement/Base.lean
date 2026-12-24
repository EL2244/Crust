import Common.Coin
import Common.Prog
import Common.Oracle
/-! # Games on oracles: hosts, the root form, and the game Reprogram

Most steps of a security proof here put no bound on an adversary's calls of an oracle. A program may call it at each
point of a finite set before each message, and so stands for any machine whose steps read the present oracle whole, the
shadow of a quantum adversary among them. Each step that does depend on such calls is the advantage of a named program
in a small game on oracles. The claims named Counted are the classical bounds, for programs with counted calls. They say
nothing useful of a shadow, which calls every point. This file has what the games share, and adaptive reprogramming. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Q Q' X Y S α σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Hosts -/
/-- The program has no coin, and makes at most k calls on each path, all of them marked by o. -/
def Plain (o : Q → Bool) : Coin.Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .coin .., _ => False
  | .ask x f, k => o x ∧ 0 < k ∧ ∀ r, Plain o (f r) (k - 1)
/-- The host h answers each call of an oracle, which o marks, by at most k calls of oracles below, which o' marks. It
draws nothing for it and keeps its state. -/
def Pointwise (o : Q → Bool) (o' : Q' → Bool) (k : ℕ) (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) : Prop :=
  ∀ x s, o x → ∃ f : Coin.Prog Q' R' (R x), Plain o' f k ∧ h x s = (·, s) <$> f
/-- On each path the program makes at most n calls that o marks, and its result meets P with the count that is left. -/
def Spends (o : Q → Bool) : Coin.Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .coin _ k, n, P => ∀ i, Spends o (k i) n P
  | .ask x k, n, P => (o x).toNat ≤ n ∧ ∀ r, Spends o (k r) (n - (o x).toNat) P
/-- While h serves the program from the state s, its answers to messages make at most n calls that o' marks. The calls
that o marks are not messages, and here they get any answer and leave the state as it was, so the count holds for a run if the host keeps its state at such calls. -/
def Own (o : Q → Bool) (o' : Q' → Bool) (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) :
    Coin.Prog Q R α → σ → ℕ → Prop
  | .ret _, _, _ => True
  | .coin _ k, s, n => ∀ i, Own o o' h (k i) s n
  | .ask x k, s, n => if o x then ∀ r, Own o o' h (k r) s n else Spends o' (h x s) n fun r m => Own o o' h (k r.1) r.2 m
/-- A program with uniform coins, read as a program that draws from laws. -/
def ofCoins : Coin.Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .coin n k => .draw (unif (Fin (n + 1))) fun i => ofCoins (k i)
  | .ask x k => .ask x fun r => ofCoins (k r)
/-- The root form of a bound between two chances. With x = 0 it is the additive form. -/
def Near (left right x e : ℝ) : Prop := √left ≤ √(right + e) + x

/-! ## The game Reprogram -/
namespace Reprogram
/-- ask calls the oracle at a point. set names a law on points with side data, and gets a draw from it. -/
inductive Call (X S : Type) | ask (x : X) | set (p : PMF (X × S))
abbrev Call.Reply (Y : Type) : Call X S → Type | .ask _ => Y | .set _ => X × S
abbrev Player (X S Y α : Type) := Prog (Call X S) (Call.Reply Y) α
variable [Fintype Y] [Nonempty Y]
/-- The oracle is a random function, whose values so far T keeps. If new holds, each call of set gives the drawn point
a new uniform value. -/
def law (new : Bool) : Player X S Y α → (X → Option Y) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, T => p.bind fun b => law new (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => law new (k y) T
    | none => (unif Y).bind fun y => law new (k y) (update T x (some y))
  | .ask (.set p) k, T => p.bind fun z => (unif Y).bind fun y =>
      law new (k z) (if new then update T z.1 (some y) else T)
def chance (new : Bool) (D : Player X S Y Bool) : ℝ := (law new D (fun _ => none) true).toReal
/-- The advantage of D. -/
def gap (D : Player X S Y Bool) : ℝ := |chance false D - chance true D|
/-- On each path D calls set at most m times, each time on a law that gives no point a mass above ε. -/
def Sets (ε : ℝ≥0∞) : Player X S Y α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, m => ∀ b ∈ p.support, Sets ε (k b) m
  | .ask (.ask _) k, m => ∀ y, Sets ε (k y) m
  | .ask (.set p) k, m => 0 < m ∧ (∀ x, p.map Prod.fst x ≤ ε) ∧ ∀ z ∈ p.support, Sets ε (k z) (m - 1)
/-- The bound for a program that calls the oracle at most n times. -/
def Counted : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y] (D : Player X S Y Bool) (n m : ℕ) (ε : ℝ), 0 ≤ ε →
  Law.Calls (· matches .ask _) D n → Sets (.ofReal ε) D m → gap D ≤ m * n * ε
end Reprogram
end Common
