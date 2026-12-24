import Rime.Proof.Costs.Spec
import Rime.Proof.End.Shape
noncomputable section
namespace Rime.Costs
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen Quantum Rime.Bound Rime.End
variable {G : Setting} {T : Signer G} {I₂ Q₂ α₂ : Type} {R₂ : Q₂ → Type}
def EndSpent (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (F : Core.Frame)
    (L : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output I₂ R₂ α₂)
    (J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)) (own : ℕ → ℕ) : Prop :=
  let D := toDealt T C' ld r; let M := Core.toMu F
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp renamer)))) (fun _ => true) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp filling))))) (fun _ => true) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp (judging id)))))) (fun _ => false) own ∧
  Spent C' ld r cost (D.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh))))))) (fun _ => false) own
def EndOwnOpen : Prop := EachOpen fun ℓ W C' ld x => ∀ r,
  let G := Open.setting ℓ W; let w := Sess.work ℓ; let J := Core.Single.toIdeal ℓ W mark
  let F := Core.Single.frame ℓ W (Constants.leastM ℓ) x.tries; let l := (x.tries + 1) * F.na
  EndSpent C' ld r costOpen F (Sess.toTries C') J (total G 2 2 (2 * w) (32 * l + 21)) ∧
  EndSpent C' ld r costOpen F (Lists.toTriesLate C') J (total G 2 2 (2 * (3 * w)) (32 * l + 21))
def EndOwnMasked : Prop := EachMasked fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let w := Share.work ρ; let F := Core.Many.frame ρ W x.tries; let l := (x.tries + 1) * F.na
  EndSpent C' ld r costMasked F (Share.toSums C') (Core.Many.toIdeal C') (total G 2 2 (2 * w) (32 * l + 21))
def EndSizes : Prop :=
  (∀ ℓ ∈ lines, ∀ W : World ℓ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 →
    total (Open.setting ℓ W) 2 2 (2 * (3 * Sess.work ℓ)) (32 * (481 * (W.qS * ℓ.K)) + 21) (2 ^ 65 * keyed (Open.setting ℓ W)) ≤ 3 * 2 ^ 92) ∧
  ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 →
    total (Masked.setting ρ W) 2 2 (2 * Share.work ρ) (32 * (481 * (W.qS * ρ.K)) + 21) (2 ^ 65 * keyed (Masked.setting ρ W)) ≤ 3 * 2 ^ 92
def EndNeeded : Prop := ∀ tr y : Bytes, y.length = 832 → ¬ Law.Calls (fun _ => true) (renamer.host y tr) 1
def EndClaims : Prop := EndOwnOpen ∧ EndOwnMasked ∧ EndSizes ∧ EndNeeded
end Rime.Costs
