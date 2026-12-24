import Pingo.Rate.Statement
import Common.Threshold.Refused.Statement.Deaf
/-! # Pingo: the bounds when commands to reshare count for nothing

Pingo has no resharing, and its steps ignore a command to move the key. The common game logs such a command, and T commands,
the corrupt parties counted, make the key count as lost. Here the win is read on the log in which each such command names a
void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of ToKeyOnly, Rate.RampRated and
Rate.StockRated, for the adversary behind the swap, which writes the void committee into these commands and passes all moves
on.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee.

Refused/Ramp restates Middle, RampSized and RampLooped at approval.
The other bounds on these four chances (Unforgeable and ContinuousRated among them) follow from Meets in the same way and
are not restated. So do the bounds with written programs, which are on these chances; `Calls.Ranged` and `Calls.Stock` state two of them. -/
noncomputable section
namespace Pingo.Refused
open Classical Finset Real
open Common Common.Threshold Coin JointTest Looped Contents Rate
variable {Γ : Family}
/-- The stricter chance of a forgery at level 4, counted at approval. -/
def strict (Γ : Family) (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ :=
  let M : Model (scheme Γ) := .static fun _ => Γ.row.f
  M.adv (rom Γ) C (M.unapproved 4).voided A
/-- Contents.game, counted at complete contents, with validity read on the log with void committees. -/
def game {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (plain : S.In → In Γ) (desk : S.State → Desk Γ)
    (C : Finset (Party Γ)) (A : Adversary S (Forgery (types Γ))) : Common.Prog O RO Prop := do
  let M : Model S := .static fun _ => Γ.row.f
  let (pub, state, shared) ← S.setup
  let (f, g, B) ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (noting M.answer fun x a g => bindings S plain (fun i => desk (g.state i)) x a)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, ∅)
  pure ((← M.valid g.log.voided 4 f) ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C B)
/-- The stricter chance against the protocol with its engine, counted at complete contents. -/
def strictWhole (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) : ℝ :=
  κ.rom.Pr (game (whole κ) (·.plain) (·.state.desk) C A)

/-- **The condition holds**, with ideal coins and with the engine. The swap keeps all counts, and it carries the four chances:
at level 4 and at complete contents, with ideal coins and with the engine. -/
def Meets : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (N : Budget),
  ((Model.static (S := scheme Γ) fun _ => Γ.row.f).Deaf ∧ ∀ A, strict Γ C A = Pingo.forgery Γ C ((scheme Γ).swap.run A) ∧
    (rom Γ).Pr (game (scheme Γ) id (·.desk) C A) = Contents.forgery Γ C ((scheme Γ).swap.run A) ∧ (N.Holds A → N.Holds ((scheme Γ).swap.run A))) ∧
  ∀ κ : Arith Γ, let M : Model (whole κ) := .static fun _ => Γ.row.f
    M.Deaf ∧ ∀ A, M.adv κ.rom C (M.unapproved 4).voided A = κ.forgery C ((whole κ).swap.run A) ∧
    strictWhole κ C A = wholeForgery Γ κ C ((whole κ).swap.run A) ∧ (N.Covers A → N.Covers ((whole κ).swap.run A))
/-- **The win at complete contents is stricter.** SwapPlain has the win at level 4. -/
def Stricter : Prop := ∀ (Γ : Family) C, (∀ A, Contents.forgery Γ C A ≤ (rom Γ).Pr (game (scheme Γ) id (·.desk) C A)) ∧
  ∀ (κ : Arith Γ) A, wholeForgery Γ κ C A ≤ strictWhole κ C A
/-- **The bound of ToKeyOnly.** -/
def ToKeyOnly : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ x, JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some ((scheme Γ).swap.run A) N L) ≤ x →
  strict Γ C A ≤ N.bound Γ.row R Z t α α' L x
/-- **The figures of Rate.RampRated**, on the ten rows on a ramp. -/
def RampRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (factor ρ) (strictWhole κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) *
    (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) + World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
/-- **The figures of Rate.StockRated**, on the row 5 of 5. -/
def StockRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C : Finset (Fin ρ.N)) (x : Sets ρ.N ρ.f)
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := stockPieces ρ
  Ample ρ k n → ρ.key = .stock → C ⊆ x.1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (ownParts Γ C ()) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ 1.35 (strictWhole κ C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo.Refused
