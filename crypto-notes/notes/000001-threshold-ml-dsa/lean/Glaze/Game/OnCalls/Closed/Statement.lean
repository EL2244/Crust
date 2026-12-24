import Glaze.Game.OnCalls.Statement
import Glaze.Game.Statement.InNumbers
import Glaze.Game.Statement.EngineKeys

/-! # The term at single calls, with values from hashes and in the bound in numbers -/
noncomputable section
namespace Glaze.Game.OnCalls
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Function
open MoulinUnaided.EngineWire (Suite Wider Bounded)
open MoulinUnaided.EngineWire.Bytes (Format Writing Told moves test behind onWhole onCalls swapped)

/-- The network behind the test, where it also calls the five oracles. -/
def behindKeys {G α B} {F : Moulin.Engine.Face G} {Φ : Suite G} (W : Writing G B) (A : OnKeys.Caller F Φ α) : OnKeys.Caller F Φ α := fun x =>
  Prod.fst <$> (A x).serve (MoulinUnaided.EngineWire.Bytes.passing (MoulinUnaided.EngineWire.Bytes.passing (test W))) Told.empty
/-- **With matrices, keys, pads and names from hashes.** The network that the bounds of `Statement/EngineKeys` name stays in form, and the test puts each network in form. -/
def Keys : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (Ψ : Wider Φ) (Ξ : OnKeys.Widest Ψ) pair r T (A : OnKeys.Attacker M Φ)
  (X B : Type) (V : Format _ X B) h, Φ.hash = h ∘ V.outer h → let K := (rest C R M).after layout; let D := OnParts.openGame (rules r) K (OnKeys.inner Ξ pair T A)
  ((∀ x, (moves V.writing).beside.beside.InForm (A x)) → onWhole K D ≤ onCalls K V h D) ∧
  ∀ x, (moves V.writing).beside.beside.InForm (behindKeys V.writing A x)
/-- **`Game.InNumbers` for each network behind the test**, at the counts of the network itself. -/
def InNumbers : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let D : Draws Γ.ρ Γ.R := (programs ρ (.printed ρ reciprocal root)).draws
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A₀ : OnWire.Attacker (All.model D oneKey 256 n Qr) Φ) m q (X B : Type) (V : Format _ X B) h,
  Φ.hash = h ∘ V.outer h → C ⊆ U.1 → Bounded A₀ m q → OnWire.Counted A₀ n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A : OnWire.Attacker _ Φ := behind V.writing A₀; let K := (rest C R (All.model D oneKey 256 n Qr)).after layout
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + swapped K V h (OnWire.openGame (rules r) K A) (engineAdvantages r A m q) +
    1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U (solver C n Qr U j (D.recast (All.unseeded C (OnWire.reduce r A)))) + 2⁻¹ ^ 199))

end Glaze.Game.OnCalls
