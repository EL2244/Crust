import Rime.Mldsa87.Masked.Statement.Number
open Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen
inductive Route | uniform | whole | shown
def Route.gain (D : KeyOnly) : Route → ℝ
  | uniform => forge (fun _ => unif _) D
  | whole => forge (fun A => stockKey.map (image A)) D + mlweAt stockKey (judge id D)
  | shown => forge (fun A => stockKey.map fun s => shownHigh (image A s)) (fillLow D) + mlweAt stockKey (judge shownHigh (fillLow D))
def EndBox (e : Route) (F : Core.Frame) (weak : Bool) (E : Core.Caller F.t) (δ : ℝ) : Prop :=
  mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run E) ≤ δ ∧ e.gain (rename ((Core.toMu F).run E)) ≤ δ
def EndMasked (e : Route) {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win)
    (A : Attacker (Masked.signer ρ W)) (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG,
  EndBox e (Core.Many.frame ρ W 480) (c = .weak) ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt _ C' ld r).run A))) δ
def SizedEnd : Prop := ∀ e : Route,
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Masked.setting ρ W) → ∀ c, EndMasked e C' ld c A.shadow (1 / 2 ^ 102) (1 / 2 ^ 75) →
    (game _ c).chance A.shadow ≤ 1 / 2 ^ 68 ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 1 / 2 ^ 68)
def IdleEnd : Prop :=
  ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Masked.setting ρ W) = 1 ∧
    ∀ e c, EndMasked e C' ld c A.shadow 0 0
end Rime.Mldsa87.MaskedForm.Bound
