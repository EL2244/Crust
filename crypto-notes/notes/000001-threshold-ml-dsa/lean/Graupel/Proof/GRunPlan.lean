import Graupel.Proof.GLawGLInterProc
import Graupel.Proof.SignSpec
open Common Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Run
open Function Mldsa.LawG Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Graupel (RealPair)
open Graupel.Proof.Sign (Caps Engine completes)

abbrev Place := Fin (5 * 256) ⊕ Fin (6 * 256)
variable {ι Ξ Ω V : Type} [Fintype ι] [DecidableEq ι] [Fintype Ξ] {Y : Layout ι (Fin 7)}
def scaled (W : ℝ × ℝ) (e : Place → ι) (y : ι → ℝ) : RealPair := (fun i => W.1 * y (e (.inl i)), fun i => W.2 * y (e (.inr i)))
def Reads (E : Engine) (S : Source Ξ ι) (A : Tests Y V (Fin P4) Ξ) (act : (c : Challenge) → GoodChallenge c → V) (slot : Fin 7 → Place → ι)
    (W : ℝ × ℝ) (blk : Ω → E.Block) (π : Ω → Ξ) (shot : E.Shot) : Prop :=
  ∀ ω k c hc, ∃ p : PMF (Fin P4 × Bool),
    (∀ l, p (l, true) = .ofReal (A.pa k (act c hc) l (π ω)) ∧ p (l, false) = .ofReal (A.pr k (act c hc) l (π ω))) ∧
    ∀ dev u, shot (blk ω) k c dev u =
      p.bind fun v => outcome v.1 v.2 dev (scaled W (slot k) (S.x (π ω) + A.v k (act c hc)) - u)

def RunBound : Prop := ∀ (C : Caps) (E : Engine) (ι Ξ Ω V : Type) [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype Ω]
  [Nonempty Ω] [Countable V] (Y : Layout ι (Fin 7)) (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V (Fin P4) Ξ)
  (act : (c : Challenge) → GoodChallenge c → V) (slot : Fin 7 → Place → ι) (W : ℝ × ℝ) (blk : Ω → E.Block) (π : Ω → Ξ)
  (shot shot' : E.Shot) (a : ℕ) (s0 σ eps : ℝ),
  (∀ k, Injective (slot k)) → (∀ k i, slot k i ∈ Y.I k) →
  0 ≤ W.1 ∧ W.1 * √(1 - ρ ^ 2) ≤ smoothing.1 → 0 ≤ W.2 ∧ W.2 * √(1 - ρ ^ 2) ≤ smoothing.2 →
  E.dist = (unif Ω).map blk → (∀ ξ, ENNReal.ofReal (S.w ξ) = (unif Ω).map π ξ) → Inter.Ok A →
  Reads E S A act slot W blk π shot → Reads E S A.simulated act slot W blk π shot' →
  1 ≤ a → 0 ≤ s0 → 0 ≤ σ → 0 ≤ eps → Concl S ρ A a s0 σ eps → ∀ B,
  (completes C E shot).chance B ≤ (s0 ^ min C.blocks C.tries * σ ^ C.tries) ^ (1 / a : ℝ) *
    (completes C E shot').chance B ^ ((a - 1) / a : ℝ) + (min C.blocks C.tries : ℕ) * eps
end Graupel.Proof.Run
