import Graupel.Keygen.Joins.Statement.Signing
import Graupel.Turns.Keys.Strong.Statement.Tokens
import Graupel.Turns.Keys.Strong.Statement.Zero
/-! # Graupel by turns and with tokens, with no dealer

These claims bound forgery after key generation for one committee, one form and no resharing, with the
count at a pass for N ≥ 2 f + 1 and the strong and one-more forms on lists. Key generation runs at threshold f + 1, and the claims ask nothing
at f = 0. Form 0 is taken whole and on request, and tokens in form 1. Form 3 is not covered. The count at a
release needs f + 1 honest parties. The adversary has no move that takes the keys for approvals of a holder. The
notions, caps and terms are those of Graupel.Turns.Keys, and the premises and limits are those of Staged and Signing. The name of the
group key is any function of the handle and the published values. The oracle for masks is a further oracle of the later game.

In the setting of the figures of Signing, at 2 ^ 128 calls and one honest party, the bound is near 2 ^ (-125.0) in form 0, and in form 1 near
2 ^ (-128.6) with no approvers and 2 ^ (-127.0) with them. For 17 honest parties the
three figures are near 2 ^ (-124.6), 2 ^ (-126.3) and 2 ^ (-125.8), and for 128 near 2 ^ (-123.2), 2 ^ (-123.6) and 2 ^ (-123.5) (computed). -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Tamper (Change)
open Turns Turns.Keys Turns.Keys.Strong
open IdealKeygen (Blind Correct)
variable {E : Evaluator} (C : Finset Party)

/-! ## Form 0 -/
section
variable (F : Crew.Primitives E) (Z : Crew.Sizes)
def crews : Joins.Form E (Crew.scheme F Z) Change Release.Entry (Forgery Crew.types) :=
  { dealt := FormZero.dealt F Z C, model := Crew.model F Z, oracles := .beside fun _ => unif Opener, load := fresh, shared := ()
    change := id, note := FormZero.noting F Z, win := Crew.Pass.goal F Z, out := id }
def crewLists (form : Strong.Form) (n : ℕ) : Joins.Form E (Crew.scheme F Z) Change Release.Entry Zero.Listed :=
  { dealt := FormZero.dealt F Z C, model := Crew.model F Z, oracles := .beside fun _ => unif Opener, load := fresh, shared := ()
    change := id, note := FormZero.noting F Z, win := Zero.goal F Z form, out := first n }
end
abbrev Crews.Always (p : ∀ (_ : Joins.Count) (E : Evaluator) (_ : Crew.Primitives E) (_ : Crew.Sizes) (_ : Finset Party), Prop) : Prop :=
  ∀ c E F Z C, Blind E → c.Fits (Z.f + 1) Z.N C → p c E F Z C
/-- **The step to the games with stages.** -/
def Crews.Staged : Prop := Crews.Always fun c _ F Z C => let W := Crew.Held.rule F Z; let t := Z.f + 1
  (crews C F Z).Staged t Z.N C c ∧ ((crews C F Z).held W).Staged t Z.N C c ∧
  ∀ form n, (crewLists C F Z form n).Staged t Z.N C c ∧ ((crewLists C F Z form n).held W).Staged t Z.N C c
/-- **Plain forgery and lists**, whole and on request. -/
def Crews.Unforgeable : Prop := Crews.Always fun c E F Z C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → let W := Crew.Held.rule F Z; let t := Z.f + 1
  (crews C F Z).Secure t Z.N C c (FormZero.limit F Z .ideal C x y ε) ∧
  ((crews C F Z).held W).Secure t Z.N C c (fun A => FormZero.limit F Z .ideal C x y ε ((FormZero.relay F Z .ideal C).run A)) ∧
  ∀ form n, (crewLists C F Z form n).Secure t Z.N C c (fun A qH M => Zero.limit F Z .ideal C form n x y ε qH M A) ∧
    ((crewLists C F Z form n).held W).Secure t Z.N C c fun A qH M => Zero.limit F Z .ideal C form n x y ε qH M ((Zero.relay F Z .ideal C).run A)

/-! ## Tokens in form 1 -/
section
variable (F : Turns.Whole.Primitives E) (Z : Turns.Whole.Sizes) {α : Type}
def tokens (win : Turns.Whole.Pass.Aim F Z α) (out : α → α) : Joins.Form E (Turns.Whole.scheme F Z) WithTokens.Shift Turns.Whole.Pass.Entry α :=
  { dealt := WithTokens.dealt F Z C, model := Turns.Whole.model F Z, oracles := .beside fun _ => unif Opener
    load p := ⟨p, 0, fun _ => .idle, fun _ => none⟩, shared := (), change d := ⟨d, 0⟩, note := WithTokens.noting F Z, win, out }
end
abbrev Tokens.Always (p : ∀ (_ : Joins.Count) (E : Evaluator) (_ : Turns.Whole.Primitives E) (_ : Turns.Whole.Sizes) (_ : Finset Party), Prop) :
    Prop := ∀ c E F Z C, Blind E → Z.exact = false → c.Fits (Z.f + 1) Z.N C → p c E F Z C
/-- **The step to the games with stages.** -/
def Tokens.Staged : Prop := Tokens.Always fun c _ F Z C => (tokens C F Z (Turns.Whole.Pass.goal F Z) id).Staged (Z.f + 1) Z.N C c ∧
  ∀ (form : Strong.Form) n, (tokens C F Z (form.goal F Z) (first n)).Staged (Z.f + 1) Z.N C c
/-- **Plain forgery and lists.** The terms for approvals are paid only on a key that allows approvers. -/
def Tokens.Unforgeable : Prop := Tokens.Always fun c E F Z C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  Z.Fit → let more {α : Type} (A : WithTokens.Caller F Z .ideal α) (qH M : ℕ) := if Z.approvers then WithTokens.approving F Z .ideal C A qH M else 0
  (tokens C F Z (Turns.Whole.Pass.goal F Z) id).Secure (Z.f + 1) Z.N C c (fun A qH M => Turns.Whole.tokensBound (Turns.Whole.calls qH M) ε
    (WithTokens.outer F Z .ideal C A + more A qH M) (WithTokens.machinery F Z .ideal C x A) (WithTokens.core F Z .ideal C y A)) ∧
  ∀ (form : Strong.Form) n, (tokens C F Z (form.goal F Z) (first n)).Secure (Z.f + 1) Z.N C c fun A qH M =>
    World.rom.msis65 ((form.solver F Z .ideal C n).run A) + Strong.Tokens.limit F Z .ideal C (form.first F Z .ideal n) x y A
      (Turns.Whole.tokensBound (Turns.Whole.calls (qH + form.calls * n) M) ε) (more A qH M)
end Graupel.Keygen.Joins
