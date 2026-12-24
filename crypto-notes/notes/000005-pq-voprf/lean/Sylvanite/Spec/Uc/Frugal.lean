import Sylvanite.Spec.Uc.Price
import Sylvanite.Spec.Uc.Jkx
/-! Bounds on the calls of a simulator, for our functionality and for Fig. 3 of JKX18, and the check on public keys that
servers release again. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q O Leak E α : Type} {R : Q → Type} {M : Model Q R} {W : World Q R O} {free : Q → Prop}

open Classical in
/-- Queries to the hash function at inputs in `p`. -/
noncomputable def wOn (p : Q → Prop) : (E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ
  | .inl (.inr (.inl q)) => if p q then 1 else 0
  | _ => 0

open Classical in
/-- A hash query costs `X` at most `κ` hashes and one value, and a call `q` at most `price q` hashes
and no value. In `out` it hashes only the string that it was asked for, and that once. -/
def Simulator.Cheap (X : Simulator M W Leak) (out : Q → Prop) (κ : ℕ) (price : SimQ → ℕ) : Prop :=
  (∀ q s, (X.step (.inl (.inr q)) s).Cost wQ κ ∧ (X.step (.inl (.inr q)) s).Cost wP 1 ∧
    (X.step (.inl (.inr q)) s).Cost (wOn out) 1 ∧ (X.step (.inl (.inr q)) s).Cost (wOn fun b => out b ∧ b ≠ q) 0) ∧
  ∀ q s, (X.step (.inr q) s).Cost wQ (price q) ∧ (X.step (.inr q) s).Cost wP 0 ∧
    (X.step (.inr q) s).Cost (wOn out) 0

namespace Jkx

/-- Queries to the hash function. -/
def wHash : Act W → ℕ | .hash _ => 1 | _ => 0
open Classical in
/-- Those at inputs in `p`. -/
noncomputable def wOn (p : Q → Prop) : Act W → ℕ | .hash q => if p q then 1 else 0 | _ => 0
/-- Messages to the functionality. -/
def wCmd : Act W → ℕ | .cmd _ => 1 | _ => 0
/-- The messages that return a value to the simulator: OfflineEval, and RcvComplete in a sub-session of its own. -/
def wValue : Act W → ℕ | .cmd (.offline ..) | .cmd (.rcv _ true _) => 1 | _ => 0

/-- The same for Fig. 3. A hash query costs `X` at most `κ` hashes and one value, any other activation at most `c` hashes
and no value, and each at most three messages. In `out` it hashes only the string that it was asked for, and that once. -/
def Simulator.Cheap (X : Simulator W M Leak) (out : Q → Prop) (κ c : ℕ) : Prop :=
  (∀ q s, let A := X.step (.inl (.inr q)) s
    A.Cost wHash κ ∧ A.Cost wValue 1 ∧ A.Cost wCmd 3 ∧ A.Cost (wOn out) 1 ∧
      A.Cost (wOn fun b => out b ∧ b ≠ q) 0) ∧
  ∀ m s, let A := X.step (.inr m) s
    A.Cost wHash c ∧ A.Cost wValue 0 ∧ A.Cost wCmd 3 ∧ A.Cost (wOn out) 0

end Jkx

/-- Remembers the public key of each honest key, and lets `upkeep` release no other. -/
def pin : ∀ q : Call free, List (Option Bytes) →
    Env M free Leak (q.Ans R Leak × List (Option Bytes))
  | .key src, s => (fun r => (r, s ++ [r.2.map Prod.fst])) <$> call (RG := Call.Ans R Leak) (.key src)
  | .upkeep i, s => (fun r => ((r.1, r.2.filter (s[i]?.join = some ·)), s)) <$>
      call (RG := Call.Ans R Leak) (.upkeep i)
  | q, s => (·, s) <$> call (RG := Call.Ans R Leak) q

/-- `ideal S X v lim (pinned Z)` is the ideal world of the functionality that makes this check. -/
def pinned (Z : Env M free Leak α) : Env M free Leak α := Prod.fst <$> wrap pin Z []

/-- The check changes nothing in the real world, so a bound for `pinned Z` compares the real world
of `Z` with the functionality that makes it. -/
def KeepsKey (real : ∀ {free : Q → Prop}, ℕ∞ → Env M free Leak Bool → ℝ≥0∞) : Prop :=
  ∀ free lim (Z : Env M free Leak Bool), real lim (pinned Z) = real lim Z

end Sylvanite.Final.Uc
