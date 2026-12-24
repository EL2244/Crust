import Sylvanite.Spec.Math.Passwords.AccountDefs
import Sylvanite.Spec.Math.Passwords.ToolsDefs
/-! Simulation from a leakage for the accounts of a web server. The OPRF's terms are taken in `more`, a form of
`oblivious`, at the adversary behind `layer` and `safe`. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Ind
variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (shape : Bytes → Option Shape) (o : Oprf M Leak)
  (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞)

noncomputable def loss (b : Budget) (T : ℕ) (A : Adv M Leak (Obs leakage) (Obs.Ans leakage) Bool) : ℝ≥0∞ :=
  o.at' More.weights b T (more shape false) (safe.adv (layer.adv A)) +
    o.at' More.weights b T (more shape true) (safe.adv (layer.adv A)) + δ b.calls (work b)

structure Veiled : Prop where
  /-- The view is simulated from the leakage. -/
  obs : ∀ A b T, o.Covers weights b T A → adv (Γ (clients shape).game A) (Γ (actor shape).game A) ≤ loss shape o work δ b T A
  /-- Accounts with equal leakage can be exchanged. -/
  swap : ∀ (A : M.Adv (Swap (leakage.shown Leak)) Swap.Ans Bool) b T, let A x := reads (swapped x A)
    (∀ x, o.Covers weights b T (A x)) → adv (Γ (clients shape).game (A false)) (Γ (clients shape).game (A true)) ≤
      loss shape o work δ b T (A false) + loss shape o work δ b T (A true)

/-- Accounts that were told the same passwords, have a name, no step in the class, no era, no move and `r` left to set leak at
most 6 values: whether the name was checked without a record, whether there is a record, and whether it is still the
one to be replaced. -/
def Unsplit (r : Option Ref) : Prop := ∀ {G RG} (low : Low M G RG Leak) A,
  ((clients shape).play low (split (Λ := leakage.shown Leak)
    (fun _ g g' => g.filterMap Sum.getLeft? = g'.filterMap Sum.getLeft?)
    (fun _ l => l.recent = [] ∧ l.notes.named ∧ l.notes.era = none ∧ !l.notes.moves ∧ l.notes.next = r) (fun _ => 6) A)).All (· = false)

/-- The passwords that the user's calls may leave to set. -/
def moved {Leak} (g : Given (face.shown Leak)) : List Ref := g.filterMap fun
  | .inr (_, _, _, .check r .moves) | .inr (_, _, _, .change _ r) => some r
  | _ => none

open Classical in
/-- `A` names classes and accounts. It wins if no account has a step in any of the classes, all were told the same
passwords and asked to set the same, their notes meet `ready`, and their leakages to all classes together take more than
`k` values, for the number of passwords asked for. -/
noncomputable def jointly (ready : Notes → Prop) (k : ℕ → ℕ)
    (A : M.Adv (Obs (leakage.shown Leak)) (Obs.Ans _) (List Mode × List ℕ)) :
    M.Adv (Obs (leakage.shown Leak)) (Obs.Ans _) Bool := do
  let ((ms, ns), g) ← wrap noted A fun _ => []
  let ls ← ns.mapM fun n => ms.mapM fun m => Model.call (RG := Obs.Ans (leakage.shown Leak)) (.leak n m)
  pure (decide ((∀ l ∈ ls.flatten, l.recent = [] ∧ ready l.notes) ∧ ∃ t r,
    (∀ n ∈ ns, (g n).filterMap Sum.getLeft? = t ∧ (moved (g n)).toFinset = r) ∧ k r.card < ls.toFinset.card))

/-- All windows still to come tell at most 48 kinds apart for each password that may be left to set, or none: beside
the bits of `Unsplit`, whether the account has a name, an era and a move. With these fixed there are 6. -/
def Unmarked : Prop := ∀ {G RG} (low : Low M G RG Leak) A,
  ((clients shape).play low (jointly (fun _ => True) (fun r => 48 * (r + 1)) A)).All (· = false) ∧
  ∀ r, ((clients shape).play low (jointly (fun n => n.named ∧ n.era = none ∧ !n.moves ∧ n.next = r) (fun _ => 6) A)).All (· = false)

/-- A new password changes the leakage only in its own size and equalities. It shows nothing of the history. -/
def Told : Prop := ∀ (m : Mode) (b : Book) (u : Bytes),
  let l := b.shows m; let l' := (abstract.tell u b).shows m; let i : Ref := .inl b.told.length
  l'.recent = l.recent ∧ l'.notes = l.notes ∧ (∀ r ≠ i, l'.size r = l.size r) ∧ ∀ x ≠ i, ∀ y ≠ i, l'.same x y ↔ l.same x y

end Sylvanite.Pw.Account
