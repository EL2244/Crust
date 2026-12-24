import Model.AR.FaceX
/-! The state of the simulator while it enters what a corruption has revealed. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

/-- A key that the simulator may have read. -/
def MayKnow (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (z : RW K) (k : GK K) : Prop :=
  k ∈ z.known ∨ k ∈ z.used ∨ (look x.1.opened k.1).isSome ∨ ∃ P u ρ, Core c s x P u ρ ∧ P.p = p ∧
    ((∃ e ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk, k.1 = x.1.name e.1) ∨ ∃ e ∈ blocksOf x.1 ρ, k = e.1)
/-- All planned answers that touch p are entered. -/
structure Taught (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (σ : Sh K) (z v : RW K) : Prop where
  same : Same x v
  zz : v.used = z.used ∧ v.Γ = z.Γ
  old : ∀ k ∈ z.known, k ∈ v.known
  plans : ∀ e ∈ plansOf c.U σ x.1 p, e.2.1 ∈ v.known
  may : ∀ k ∈ v.known, MayKnow c p s x z k
def StTrueMsg (K : Kem1) : Prop := ∀ (c : Cx) p (s : RWorld K) x σ z o w v n P m hs ρ, RInv c s x σ z → c.U.Can p →
  CorOut c p s x σ z.w o w → Taught c p s x σ z v → Reg c s x σ n P m hs ρ → P.p = p → look σ.msgs n = none →
  Tri (c.add p) No (.ret ()) (trueMsg c.U c.cap c.E σ o ρ) x v fun _ y a v' =>
    y = x ∧ a = m ∧ ∃ kl, v' = { v with known := kl ++ v.known } ∧ ∀ k ∈ kl, MayKnow c p s x z k
def StTruePsi (K : Kem1) : Prop := ∀ (c : Cx) p (s : RWorld K) x σ z v n ρ m, RInv c s x σ z → c.U.Can p →
  Taught c p s x σ z v → PReg c s x σ n ρ m → ρ.P.p = p →
  Tri (c.add p) No (.ret ()) (truePsi c.U c.E ρ) x v fun _ y a v' =>
    y = x ∧ a = m ∧ ∃ kl, v' = { v with known := kl ++ v.known } ∧ ∀ k ∈ kl, MayKnow c p s x z k

end E2E.AR
