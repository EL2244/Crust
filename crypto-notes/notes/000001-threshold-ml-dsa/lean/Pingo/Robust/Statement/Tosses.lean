import Pingo.Robust.Statement.Owner

/-! # Robust Pingo: two steps of Lemma T (b) and (e), and the mask of a sketch

A toss is the sum `τ` of values `Γ_p(0)` of several owners, each shown with `χ = 0` (here on a spare mask of its owner). The game is that of `Statement/Owner` with one more call, a guess of such a sum,
which stands for a call of the hash that holds `τ`. `Unguessed` says that no guess is right before the last honest owner has shown. `Agreed` says that `d + 1` true points fix the polynomial that signers
test, which is the sum over all owners. `Sketches` is the one mask of a sketch between honest ends (Lemma R (c)), also over a ring, and is not joined to the ties or to `Hides`.

**Left out.** That `τ` is uniform is not stated. Here it is only not guessed, which is what Lemma T (b) of proofs/pingo-robust.md says of it. A sum with no
honest owner is guessed for certain, and that one of `f + 1` owners is honest is not stated. There is no rule that an
owner shows once for each pool or block, so a program may open many tosses and choose one, and nothing here bounds the bias of exponents. Also left out are one `tl`, the true `tn`, the hash with its new input, the
stop of Game 4, and parts (c) and (d). The corrupt places are those of one signer set, and `Statement/Many` has many. No claim joins this file to `Statement/Late`. -/
noncomputable section
namespace Pingo.Robust.Owner
open Finset Function Classical Common Seeds
open scoped Polynomial ENNReal
variable {W M F : Type} {n d : ℕ} [Field F]

/-- The protocol, with guesses `y` of the sum of the values under the labels in `s`. The last part of the state says whether a guess was right while an honest owner had not shown. -/
def Setting.guessing (S : Setting W M F n d) (π : Places n F) [Fintype W] [Fintype M] {B : Type} [Fintype B] [Nonempty B] (fe : B → F) :
    Env (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) where
  σ := (S.real π fe).σ × Prop
  start := (S.real π fe).start.map (·, False)
  answer
    | .inl x, u => ((S.real π fe).answer x u.1).map fun r => (r.1, r.2, u.2)
    | .inr (s, y), u => let ok := y = ∑ w ∈ s, (S.poly π u.1.1 (.inl w)).eval 0
      .pure (ok, u.1, u.2 ∨ ok ∧ ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt ∧ u.1.2.1 w = none)

/-- **Before the opening.** Let no value of a piece have a mass above `γ`. Among `m` tests and `k` guesses, a guess is right before its last honest showing with chance at most `(m + k) γ`. -/
def Unguessed : Prop := ∀ (n d : ℕ) (W M F B α : Type) [Fintype W] [Fintype M] [Field F] [Fintype B] [Nonempty B] (π : Places n F)
  (S : Setting W M F n d) (fe : B → F) (γ : ℝ≥0∞) (A : Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α) (m k : ℕ),
  #S.corrupt ≤ d → d + 2 ≤ n → (∀ x, piece fe x ≤ γ) → Law.Calls (Sum.elim Call.tests fun _ => false) A m → Law.Calls Sum.isRight A k →
  ((S.guessing π fe).start.bind fun u => (lawWith (S.guessing π fe).answer A u).map (·.2.2)) True ≤ (m + k) * γ

/-- **After the opening.** A value and a polynomial that pass at `d + 1` true points of `Γ`, those of honest places, are the value and the polynomial of `Γ`. -/
def Agreed : Prop := ∀ (n d : ℕ) (F : Type) [Field F] (π : Places n F) (Γ : F[X]) (g : F) (a : Fin d → F), Γ.degree ≤ d →
  d + 1 ≤ #{j | zeroed π a j = Γ.eval (π.x j) - g} → g = Γ.eval 0 ∧ a = upper d Γ

/-- **Sketches.** A value that is drawn over the sets without `i` and `l`, both honest, is uniform given the pieces of sets with a corrupt holder. -/
def Sketches : Prop := ∀ (n d : ℕ) (F : Type) [AddCommGroup F] [Fintype F] (C : Finset (Fin n)) (i l : Fin n) (known : Sets n d → F),
  i ∉ C → l ∉ C → #C ≤ d → d + 2 ≤ n → (unif (Sets n d → F)).map (fun t => value (without i (without l (mixSets C known t)))) = unif F

end Pingo.Robust.Owner
