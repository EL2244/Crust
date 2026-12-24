import Ml87.Glaze.Joined.Statement.Fixed
import Ml87.Glaze.Joined.Statement.Refused
-- A copy of `Glaze.Joined.Statement.Programmed` at the constants of ML-DSA-87.
/-! # The joined form under a dealt key: Corollary A1

The game of `Statement/Dealt`, where honest parties draw by programs. `Sampled` takes it to the board for all draws near the exact ones. `WithSamplers` and `OnEngine.WithSamplers` end it over the ideal session and
on the engine, for programs that meet the tables of `Statement/Fixed`. `WithCode` and `OnEngine.WithCode` fix list, key check, rotation and programs, and `SwapsDrawn` carries each bound to the stricter win of `Statement/Refused`. All that `Statement/Dealt` lists stays ideal but the private draws of attempts and
trials. Their words are uniform and have no seeds. The coins and salts of blocks, the masks and the dealer's Gaussian draws stay exact. No honest run is shown with programs. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {α : Type}

namespace Draws
variable (D : Draws Γ.R)
/-- The start from the dealt key, with no pool, no draw and no file. -/
def begins (S : Session Γ) : Begins (scheme₇ (D.argued S)) where
  load s := ((((s, fun _ => none), 0, fun _ => none), {}), s.1.1, fun _ => none)
  key s := s.1.1.1.1.2.2.key
  first := S.start
  setup := rfl
  loads _ := rfl
/-- **The joined form with these draws**, and the chance of a forgery. -/
abbrev protocol (S : Session Γ) (oneKey : Bool) (d : ℕ) := (D.begins S).seeded oneKey d
variable {D} {oneKey : Bool} {d : ℕ} (n : Numbers) (C : Finset (Party Γ.ρ))
def forgery (A : Adversary (D.protocol S oneKey d) (Forgery (types Γ))) : ℝ :=
  seededAdvantage (model₇ (D.argued S) n.Qa n.Qs) (.random (laws₇ (D.argued S))) C A
/-- The adversary over the board, beside exact draws. -/
def lowered (A : Adversary (D.protocol S oneKey d) α) : Adversary (scheme₂ Γ realTest S) α :=
  extracting C n.Qa n.Qs (D.recast (unnamed C n.Qa n.Qs (unseeded C A)))
/-- The adversary behind the swap, and the chance of a forgery under the stricter win. -/
def swapped (A : Adversary (D.protocol S oneKey d) (Forgery (types Γ))) : Adversary (D.protocol S oneKey d) (Forgery (types Γ)) := (D.protocol S oneKey d).swap.run A
def strict (A : Adversary (D.protocol S oneKey d) (Forgery (types Γ))) : ℝ :=
  let M : Model (D.protocol S oneKey d) := sameModel (model₇ (D.argued S) n.Qa n.Qs); M.adv (.random (Refused.laws Γ S)) C (M.unapproved 0).voided A
end Draws
/-- **From the protocol with other draws to the board.** -/
def Sampled : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) oneKey d (n : Numbers) C (A : Adversary (D.protocol S oneKey d) (Forgery (types Γ))) (ε a p p' : ℝ),
  Γ.OnLines → Γ.Sound n.R → Γ.R.NearHaar → S.late = false → S.OneOrder → #C < Γ.ρ.T → Moves n A → 0 ≤ ε → 1 < a → 0 ≤ p → D.Near ε a p p' →
  D.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n +
    redrawn (n.Qa * (Γ.ρ.N - #C)) (9 * n.Qa) ε a p p' (advantage₂ n C (D.lowered n C A) + proofLoss n.unnamed Γ.ρ.N) ∧ Counted₂ n.unnamed.extracted (D.lowered n C A)
/-- Programs that meet the tables, with the bound `e` on centres and the share `η` on verdicts. -/
structure Setting.Tabled (Γ : Setting) (P : Routine Γ.Δ Γ.R) (T : Trier) (e η : ℝ) : Prop where
  (small : 0 ≤ e ∧ e ≤ 2⁻¹ ^ 42 ∧ 0 ≤ η) (rows : ∀ t, Γ.Δ.Uses t → (Γ.line t).Meets (P.row t) e) (test : T.Meets η)
/-- The bound with such programs, for the bound `x` with exact draws. -/
def Numbers.sampled (n : Numbers) (N : ℕ) (e η x : ℝ) : ℝ := redrawn (n.Qa * N) (9 * n.Qa) (2⁻¹ ^ 209) 16384 (drawPrice e) (70.4 * 2⁻¹ ^ 95 + η) x
/-- **Corollary A1 over the ideal session.** The bound of Theorem A stands under the power. -/
def WithSamplers : Prop := ∀ (Γ : Setting) P T e η oneKey d (n : Numbers) C (U : PieceSet Γ.ρ) j
  (A : Adversary ((sampling P T).protocol (early Γ) oneKey d) (Forgery (types Γ))), Γ.Specified n → Γ.Tabled P T e η → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 →
  let B := solver n.unnamed.extracted.delayed C U j (delay C (Draws.lowered n C A))
  Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n + n.sampled (Γ.ρ.N - #C) e η (n.inPrint (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- **Corollary A1 on the engine**, for at most `r` runs of single parties. -/
def OnEngine.WithSamplers : Prop := ∀ (Γ : Setting) P T e η oneKey d r (n : Numbers) C (U : PieceSet Γ.ρ) j
  (A : Adversary ((sampling P T).protocol (OnEngine.engine Γ C r) oneKey d) (Forgery (types Γ))), Γ.Specified n → Γ.Tabled P T e η → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 →
  let n' := n.unnamed.extracted; let A' := Draws.lowered n C A; let B := solver n'.delayed C U j (OnEngine.reduce A')
  Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n +
    n.sampled (Γ.ρ.N - #C) e η (OnEngine.total n' A' (n'.delayed.boarded Γ.ρ (hardness U B)) + proofLoss n.unnamed Γ.ρ.N) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- **The price in figures.** At `2⁷²` attempts, 25 honest parties and a bound of `2⁻¹⁹²` or more, the printed programs cost under 0.58 bit, and programs at the
figures of proofs/glaze-joined.md under 1.39 bit. The cap of `2¹²`
trials accounts for about 0.46 and 1.26 bit of these, since all honest parties count, and 25 parties test blocks of three attempts on row 225. -/
def SamplerFigures : Prop := ∀ n : Numbers, n.Qa ≤ 2 ^ 72 → ∀ N ≤ 25, ∀ x : ℝ, 2⁻¹ ^ 192 ≤ x →
  n.sampled N (2 ^ (-44.4 : ℝ)) (2⁻¹ ^ 94) x ≤ 2⁻¹ ^ 290 + n.Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) * x ∧ n.sampled N (2⁻¹ ^ 44) (2⁻¹ ^ 88) x ≤ 2⁻¹ ^ 290 + n.Qa / 2 ^ 204 + 2 ^ (1.39 : ℝ) * x
/-- **The same for the setting of a list and the programs of the code**, over the ideal session. One premise is left on the programs: the starting values of the Newton steps have 21 bits. -/
def WithCode : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ oneKey d (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (Draws.protocol (Γ := Γ) (coded Γ.line reciprocal root) (early Γ) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 180 →
  Draws.forgery n C A ≤ seedLoss n d ρ.N + 2⁻¹ ^ 290 + Qa / 2 ^ 204 +
    2 ^ (0.58 : ℝ) * n.inPrint (hardness U (solver n.unnamed.extracted.delayed C U j (delay C (Draws.lowered n C A))))
/-- **The same on the engine.** -/
def OnEngine.WithCode : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ oneKey d r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (Draws.protocol (Γ := Γ) (coded Γ.line reciprocal root) (engine Γ C r) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 180 →
  let n' := n.unnamed.extracted; let A' := Draws.lowered n C A
  Draws.forgery n C A ≤ seedLoss n d ρ.N + nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) *
    max (2⁻¹ ^ 192) (otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint (hardness U (solver n'.delayed C U j (reduce A'))))
/-- **The stricter win**, with all draws. Its chance is the chance of the adversary behind the swap, with the same counts. -/
def SwapsDrawn : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) oneKey d (n : Numbers) C (A : Adversary (D.protocol S oneKey d) _),
  Draws.strict n C A = Draws.forgery n C (Draws.swapped A) ∧ (Moves n A → Moves n (Draws.swapped A))

end Glaze.Game.Joined
