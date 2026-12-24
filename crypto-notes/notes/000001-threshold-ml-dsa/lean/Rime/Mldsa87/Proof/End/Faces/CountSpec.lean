import Rime.Mldsa87.Masked.Proof.Costs.Spec
import Rime.Mldsa87.Proof.ForgeShape
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Quantum Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.End
open Rime.Mldsa87.Costs (Spent keyWork)
variable {G : Setting} {T : Signer G} {I₂ Q₂ α₂ : Type} {R₂ : Q₂ → Type}
def EndSpent (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (F : Core.Frame)
    (L : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output I₂ R₂ α₂)
    (J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)) (own : ℕ → ℕ) : Prop :=
  let D := toDealt T C' ld r; let M := Core.toMu F
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp renamer)))) (fun _ => true) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp filling))))) (fun _ => true) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp (judging id)))))) (fun _ => false) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh))))))) (fun _ => false) own
def EndOwn : Prop := Bound.Each fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let w := Share.work ρ; let F := Core.Many.frame ρ W x.tries; let l := (x.tries + 1) * F.na
  EndSpent C' ld r cost F (Share.toSums C') (Core.Many.toIdeal C') (total G 2 2 (2 * w) (32 * l + 21))
def EndSizes : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 →
  total (Masked.setting ρ W) 2 2 (2 * Share.work ρ) (32 * (481 * (W.qS * ρ.K)) + 21) (2 ^ 65 * keyWork (Masked.setting ρ W)) ≤ 2 ^ 96
def EndNeeded : Prop := ∀ tr y : Bytes, y.length = 1088 → ¬ Law.Calls (fun _ => true) (renamer.host y tr) 1
def EndClaims : Prop := EndOwn ∧ EndSizes ∧ EndNeeded
end Rime.Mldsa87.MaskedForm.Costs
