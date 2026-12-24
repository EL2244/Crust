import Sylvanite.Spec.Uc.Functionality
/-!
Two privacy challenges for environments. Which client holds which key is public, so both sides of
a challenge use one held key.
-/
namespace Sylvanite.Final.Uc
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {free : Q → Prop}

/-- The calls that start or finish no session. -/
def Call.Plain : Call free → Prop
  | .cli (.start ..) => False
  | .cli (.finish ..) => False
  | _ => True

/-! ### Left or right -/

inductive Hide (free : Q → Prop)
  | pass (q : Call free) (h : q.Plain)
  | value (i : ℕ) (tag x₀ x₁ : Bytes)
  | start (k : ℕ) (tag : Bytes) (x₀ x₁ : List Bytes)
  | finish (j : ℕ) (resp : Bytes)

abbrev Hide.Ans (R : Q → Type) (Leak : Type) : Hide free → Type
  | .pass q _ => q.Ans R Leak
  | .value .. => List Leak × Bool
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Bool

/-- Direct evaluations and sessions run on `x_b` and show their verdict, not their outputs. -/
def hide (b : Bool) : ∀ q : Hide free, Unit → Env M free Leak (q.Ans R Leak × Unit)
  | .pass q _, u => (·, u) <$> call (RG := Call.Ans R Leak) q
  | .value i t x₀ x₁, u => if x₀.length ≠ x₁.length then pure (([], false), u) else
      (fun o => ((o.1, o.2.isSome), u)) <$>
        call (RG := Call.Ans R Leak) (.value i t (bif b then x₁ else x₀))
  | .start k t x₀ x₁, u => if ¬ SameLengths x₀ x₁ then pure (([], none), u) else
      (·, u) <$> call (RG := Call.Ans R Leak) (.cli (.start k t (bif b then x₁ else x₀)))
  | .finish j r, u => (fun o => ((o.1, o.2.isSome), u)) <$>
      call (RG := Call.Ans R Leak) (.cli (.finish j r))

def hidden {α} (b : Bool) (A : M.Adv (Hide free) (Hide.Ans R Leak) α) : Env M free Leak α :=
  Prod.fst <$> wrap (hide b) A ()

/-! ### Two sessions in either order (POPRIV2) -/

inductive SwapQ (free : Q → Prop)
  | pass (q : Call free) (h : q.Plain)
  | req (k : ℕ) (tag : Bytes) (x₀ x₁ : List Bytes)
  /-- A response to the first or the second request of pair `j`. -/
  | fin (j : ℕ) (second : Bool) (resp : Bytes)

abbrev SwapQ.Ans (R : Q → Type) (Leak : Type) : SwapQ free → Type
  | .pass q _ => q.Ans R Leak
  | .req .. => (List Leak × Option Bytes) × (List Leak × Option Bytes)
  | .fin .. => List Leak × Bool × Option (List Bytes × List Bytes)

/-- The first request is that of `x_b`. Once both clients have accepted, the outputs are shown in
the order of the inputs. The state holds the outputs accepted in each session. -/
def swap (b : Bool) : ∀ q : SwapQ free, (ℕ → Option (List Bytes)) →
    Env M free Leak (q.Ans R Leak × (ℕ → Option (List Bytes)))
  | .pass q _, y => (·, y) <$> call (RG := Call.Ans R Leak) q
  | .req k t x₀ x₁, y => if ¬ SameLengths x₀ x₁ then pure ((([], none), ([], none)), y) else do
    let r ← call (RG := Call.Ans R Leak) (.cli (.start k t (bif b then x₁ else x₀)))
    let r' ← call (RG := Call.Ans R Leak) (.cli (.start k t (bif b then x₀ else x₁)))
    pure ((r, r'), y)
  | .fin j second r, y => do
    let o ← call (RG := Call.Ans R Leak) (.cli (.finish (2 * j + second.toNat) r))
    let y := if o.2.isSome then Function.update y (2 * j + second.toNat) o.2 else y
    pure ((o.1, o.2.isSome, Scheme.inOrder b (y (2 * j)) (y (2 * j + 1))), y)

def swapped {α} (b : Bool) (A : M.Adv (SwapQ free) (SwapQ.Ans R Leak) α) : Env M free Leak α :=
  Prod.fst <$> wrap (swap b) A fun _ => none

end Sylvanite.Final.Uc
