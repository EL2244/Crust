import Rime.Mldsa87.Masked.Statement
import Rime.Mldsa87.Proof.Costs.KindSpec
open Rime.Mldsa87.Costs
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen Quantum Rime.Mldsa87.MaskedForm.Bound
open Rime.Mldsa87.Costs (Spent keyWork single Uses)
def total (G : Setting) (k b w l : ℕ) (n : ℕ) : ℕ := k * (n + 2 * keyWork G) + b * G.W.qOff + 3 * w * G.W.qC + l + 16
def cost {ρ : Row} {W : World ρ.n} : Masked.Req ρ W → ℕ | .offer => 1 | _ => Share.work ρ
def Own : Prop := Bound.Each fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let T := Masked.signer ρ W; let w := Share.work ρ; let D := toDealt T C' ld r
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let l := (x.tries + 1) * F.na
  (∀ weak, Spent C' ld r cost (D.comp ((Share.toSums C').comp (J.comp (Core.toKey F (.claim weak))))) (fun _ => false)
    (total G 2 1 w (9 * l))) ∧
  Spent C' ld r cost (D.comp ((Share.toSums C').comp (J.comp (Core.toSis F)))) (fun _ => true) (total G 2 1 w (16 * l)) ∧
  Spent C' ld r cost (D.comp (Sess.toMsis T C')) (fun _ => true) (total G 1 1 w 0)
def Sizes : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 →
  let G := Masked.setting ρ W
  total G 2 1 (Share.work ρ) (16 * (481 * (W.qS * ρ.K))) (2 ^ 65 * keyWork G) ≤ 2 ^ 96
def Needed : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (i : Fin ρ.n) l, 0 < W.qOff → ∃ s,
  ¬ Law.Calls (fun _ => true) ((Share.toSums C').host (.request i l true .offer) s) 0
def Under : Prop := ∀ G b c, 5 * G.W.qRun + b + c ≤ 2 ^ 65 → single G b c ≤ 2 ^ 65 * keyWork G
def Prfs : Prop := ∀ (ρ : Row) (W : World ρ.n), Uses (Masked.signer ρ W) 0 (Share.work ρ)
end Rime.Mldsa87.MaskedForm.Costs
