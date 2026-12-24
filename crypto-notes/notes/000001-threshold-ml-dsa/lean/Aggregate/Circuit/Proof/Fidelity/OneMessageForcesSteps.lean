import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.Circuit.Statement.Fidelity.OneMessage
open Aggregate.Iop.Fidelity.OneMessage

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

def ForcesWideStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (salt : ℕ → Lc R)
    (rd : G → List (Paths.Opening K) × (ℕ → List K)) (sm sl sb so : List (Step K)) (Cz : ℕ)
    (key : List (ClaimFold.Entry E4)) (lanes com bitmap : List (Lc R)),
    let sg := fun l => vk σ (salt l)
    Tied X φ lb → (c.pins, c.tabs) ∈ pinnedClasses → c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) →
    c.tag = p.tag → c.pad = p.pad + 20 → c.clear = 2928 → c.spare = p.saltWords → p.vk.length = 7 →
    c.before = p.vk ++ [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 2 ^ p.n / 64 + 1 + p.pad + 2928] ++ p.pre →
    (∀ bm s cl m, let Z := OneMessageInner.wide (c.head clearAt bm s cl) m 0
      Agree p c Z ∧ Stacked Z p.stack.mu p.stack.m Cz key ∧
        (Z.Fits → PartsOk X φ σ p Y c Z sg rd false sm sl sb so)) →
    Spec X σ (verify X.O salt p Y lanes [] com bitmap) fun r =>
      let t := runOf X φ σ p rd r.rest
      (∀ a ∈ lanes ++ com ++ bitmap, IsWord σ a) ∧
      (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
        (List.range 5).map (fun i => let x := MessageClaim.claim p.stack.mu p.stack.m Cz p.n 0 t.left i
          (List.ofFn x.1, x.2)) ∧
      ∀ m, lanes.map (vk σ) = OneMessage.words m →
        Forces X c clearAt (innerSteps X φ p sm sl sb so) p.stack.mu p.stack.m Cz key sg m
          (com.map (vk σ)) (bitmap.map (vk σ)) t

end Aggregate.Iop.Fidelity.Top
