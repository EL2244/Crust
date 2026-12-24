/-
Aeneas replaces Lean's `do` for the type Result. With this module imported, each such block is also read by Lean's own
elaborator, and the kernel checks a proof that the two terms are equal. The block keeps the term that Aeneas made.
-/
import Aeneas
import Mathlib.Tactic.CasesM
open Lean Elab Term Meta Aeneas.Std

namespace Twice
theorem ite_bind {α β} (c : Prop) [Decidable c] (a b : Result α) (k : α → Result β) :
    (ite c a b >>= k) = ite c (a >>= k) (b >>= k) := by split <;> rfl
theorem bind_same {α β} {m : Result α} {f g : α → Result β} (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := congrArg _ (funext h)
theorem ite_same {α} (c : Prop) [Decidable c] {a b a' b' : α} (h : c → a = a') (h' : ¬ c → b = b') : ite c a b = ite c a' b' := by
  split <;> simp_all

macro "same_do" : tactic => `(tactic| repeat' first
  | with_reducible rfl
  | (cases_type Prod; try dsimp only [uncurry] at *)
  | (refine bind_same fun x => ?_; try (repeat (cases_type Prod)); try dsimp only [uncurry])
  | (refine ite_same _ (fun _ => ?_) (fun _ => ?_))
  | (simp only [ite_bind, bind_assoc, bind_tc_ok, pure_bind, uncurry])
  | (split <;> (try subst_vars) <;> (try simp only [*, ↓reduceIte]) <;> try dsimp only)
  | rfl)

/-- `ok (a < b)` and `ok (x, a < b)` return a Bool. Lean's elaborator can take the type from such a branch, where it would be a Prop. -/
def bools (stx : Syntax) : TermElabM Syntax := stx.replaceM fun s => do
  unless s.isOfKind ``Parser.Term.app && s[0].getId == `ok do return none
  s.replaceM fun p => do
    if [`«term¬_», ``«term_=_», ``«term_<_», ``«term_>_», ``«term_≤_», ``«term_≥_»].contains p.getKind then `(decide $(⟨p⟩))
    else return if p == s || [nullKind, ``Parser.Term.paren, ``Parser.Term.tuple].contains p.getKind then none else some p

@[term_elab «do»] def twice : TermElab := fun stx ty? => do
  let theirs ← Aeneas.Do.elabDo stx ty?
  let some ty := ty? | return theirs
  unless (← whnf ty).isAppOf ``Result && Aeneas.Do.Aeneas.customDoElab.get (← getOptions) do return theirs
  let lean ← withOptions (Aeneas.Do.Aeneas.customDoElab.set · false) (Term.elabDo (← bools stx) ty?)
  synthesizeSyntheticMVarsNoPostponing
  discard <| elabTermEnsuringType (← `(by as_aux_lemma => same_do)) (← mkEq lean theirs)
  logWarningAt stx "read twice"
  return theirs
end Twice
