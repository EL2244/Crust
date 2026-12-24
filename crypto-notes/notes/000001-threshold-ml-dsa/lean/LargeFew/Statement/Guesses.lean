import LargeTables.Statement.Numbers
import MoulinCores.Statement.Claims

/-! # Frazil for large groups with few signers: guesses at the keys of a check

The number lives modulo 2^64, and its MAC in the Galois ring R = GR(2^(64 + s), w). This file states the bound on guesses at these keys as a game of its own, on
the values that the translator of Wire/Translator draws. A *step* is one Answer. At a step the adversary names, for each kit, δ = W - W* and the error ε of the
reply e*. It
gets ω = λ δ + ε for a fresh key λ of each kit, and for each honest owner l the whole sum 2^63 ξ_l + ∑ β_l ω under fresh factors. So it gets all digits of all
terms. A reply that is not ripe has a uniform ε, which the adversary can draw itself. In the field K it names the error of e'*, or says that the
reply is not ripe, and gets λ'. A call of Hash that holds a value for ξ_l is a guess, and its answer tells nothing.

Keys and factors are fresh here by construction. That each kit is checked once, and that rows and Open hide its key, belongs to the claims on messages (Wire/Translator), where the
same term enters the bound. This game enters no other claim. -/
noncomputable section
namespace LargeFew
open Common Finset Function Classical
open MoulinCores (bits smoothFactor)
open LargeTables (Long)

/-- A ring with w digits modulo 2^(64 + s), in which each element that is not even is a unit. The Galois ring is the case of proofs/tables-large-alone.md. The map tr is any linear form. -/
structure Wide (w s : ℕ) where
  P : Type
  [ring : CommRing P] [fin : Fintype P] [alg : Algebra (ZMod (2 ^ (64 + s))) P]
  digits : Module.Basis (Fin w) (ZMod (2 ^ (64 + s))) P
  unit : ∀ y : P, ¬ 2 ∣ y → IsUnit y
  tr : P →ₗ[ZMod (2 ^ (64 + s))] ZMod (2 ^ (64 + s))
attribute [instance] Wide.ring Wide.fin Wide.alg
/-- A key ξ: an element with s + 1 digits. -/
abbrev Xi (w s : ℕ) := Fin w → ZMod (2 ^ (s + 1))
namespace Wide
variable {w s : ℕ} (R : Wide w s)
/-- 2^63 ξ. -/
def top (ξ : Xi w s) : R.P := ∑ b, (2 ^ 63 * (ξ b).val : ℕ) • R.digits b
/-- Tr(y) modulo 2^64. -/
def number (y : R.P) : Long := (R.tr y).val
end Wide

namespace Guesses
variable {w s : ℕ} (R : Wide w s) (K ι O : Type) [Field K] [Fintype K] [Fintype O]
/-- A guess at the key of the owner l at the step v, a step with a pair (δ, ε) for each kit, and the error of a reply in K, or none if it is not ripe. -/
inductive Move | guess (v : ι) (l : O) (ξ : Xi w s) | answer (v : ι) (kits : List (R.P × R.P)) | field (ε : Option K)
variable {R K ι O}
abbrev Move.Reply : Move R K ι O → Type | guess .. => Unit | answer .. => Option (List R.P × (O → R.P)) | field _ => K
variable (ι O w s) in
/-- The steps that were answered, those with a false number, the guesses, and whether the event in K has come. -/
structure State where (answered false : Set ι := ∅) (guesses : List (ι × O × Xi w s) := []) (hit : Prop := False)
/-- One move. The keys of a step are a random function of the step, and a step is answered once. -/
def move : (x : Move R K ι O) → State w s ι O → Prog ι (fun _ => O → Xi w s) (x.Reply × State w s ι O)
  | .guess v l ξ, S => pure ((), { S with guesses := (v, l, ξ) :: S.guesses })
  | .answer v kits, S => if v ∈ S.answered then pure (none, S) else do
      let ω ← kits.mapM fun y => (fun key : R.P => key * y.1 + y.2) <$> sample (unif R.P)
      let terms ← ω.mapM fun y => (fun (β : O → R.P) l => β l * y) <$> sample (unif (O → R.P))
      let ξ ← call v
      pure (some (ω, fun l => R.top (ξ l) + terms.sum l),
        { S with answered := insert v S.answered, false := {u | u ∈ S.false ∨ u = v ∧ ∃ y ∈ kits, R.number y.1 ≠ 0} })
  -- For the true bit b, e'* + a' is λ' b + ε. In characteristic 2 it is 0 or λ' exactly if ε is.
  | .field ε, S => do
      let key ← sample (unif K); let e ← ε.elim (sample (unif K)) pure
      pure (key, { S with hit := S.hit ∨ key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)) })
/-- The event B': a guess holds the key of a step with a false number, or the event in K has come. -/
def game (A : Prog (Move R K ι O) Move.Reply Unit) : Prog ι (fun _ => O → Xi w s) Prop := do
  let (_, S) ← A.serve move {}
  let hits ← S.guesses.mapM fun g => (fun ξ => g.1 ∈ S.false ∧ ξ g.2.1 = g.2.2) <$> call g.1
  pure (True ∈ hits ∨ S.hit)
def chance (A : Prog (Move R K ι O) Move.Reply Unit) : ℝ := (Env.random fun _ => unif (O → Xi w s)).Pr (game A)
/-- At most h guesses, and at most k steps and k replies in K. A step stands for a view on which all honest signers have answered, and it uses a kit of its own. -/
def Calls (A : Prog (Move R K ι O) Move.Reply Unit) (h k : ℕ) : Prop := Law.Calls (· matches .guess ..) A h ∧
  Law.Calls (· matches .answer ..) A k ∧ Law.Calls (· matches .field _) A k
end Guesses

/-- **The bound on guesses,** for all honest owners at once. K is any finite field. -/
def RarelyGuessed : Prop := ∀ (w s : ℕ) (R : Wide w s) (K ι O : Type) [Field K] [Fintype K] [Fintype O] (A : Prog (Guesses.Move R K ι O) Guesses.Move.Reply Unit)
  (h k : ℕ), Guesses.Calls A h k → Guesses.chance A ≤ (s + 2) * k * h / 2 ^ (w * (s + 1)) + 3 * k / Fintype.card K
/-- **The tail of v(ω).** At a false number, ω is a multiple of 2^m with chance at most 2^(-w(m - 63)), for m from 63 to 64 + s. -/
def Tail : Prop := ∀ (w s : ℕ) (R : Wide w s) (δ ε : R.P) (m : ℕ), R.number δ ≠ 0 → 63 ≤ m → m ≤ 64 + s →
  ((unif R.P).toOuterMeasure {key | 2 ^ m ∣ key * δ + ε}).toReal ≤ 1 / 2 ^ (w * (m - 63))
/-- **Figures.** At 2^128 calls and 2^67 kits the first term of RarelyGuessed is at most 2^-127.6, 2^-129.1 and 2^-123.9 at w = 8, 6 and 5, and it lies between 2^-64 and
2^-63.9 at s = 32 and w = 8. With 16 kits for each of 2^65 attempts, it is four times these values. Among 200 holders and at 2^65 attempts, the power of e_s stays under 1 + 2^-36. -/
def Figures : Prop := let term (w s : ℕ) : ℝ := (s + 2) * 2 ^ 67 * 2 ^ 128 / 2 ^ (w * (s + 1))
  term 8 40 ≤ bits 127.6 ∧ term 6 54 ≤ bits 129.1 ∧ term 5 64 ≤ bits 123.9 ∧ (bits 64 ≤ term 8 32 ∧ term 8 32 ≤ bits 63.9) ∧
    smoothFactor ^ ((200 + 2) * 2 ^ 65) < 1 + bits 36

end LargeFew
