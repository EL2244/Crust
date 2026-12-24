import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Whole.Pairwise.Prf
open Common MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
open _root_.Common (Tab lazyT Agrees)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

section
variable {Z β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
def Short (T : Tab V) : Prop := ∃ l : List Z, ∀ z v, T z = some v → z ∈ l
theorem of_lazy {p : Prog Z V β} {T : Tab V} {r} (h : r ∈ (lazyT ν p T).support) :
    (∀ z v, T z = some v → r.2 z = some v) ∧ (Short T → Short r.2) ∧ ∀ g, Agrees r.2 g → Walk g p r.1 := by
  induction p generalizing T with
  | ret b => cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨fun _ _ h => h, id, fun _ _ => .ret _⟩
  | draw q f ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(ih b h).1, (ih b h).2.1, fun g hg => .draw b hb ((ih b h).2.2 g hg)⟩
  | ask z f ih =>
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some f e] at h
      exact ⟨(ih v h).1, (ih v h).2.1, fun g hg => .ask (hg z v ((ih v h).1 z v e) ▸ (ih v h).2.2 g hg)⟩
    | none =>
      rw [lazyT_ask_none f e] at h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      have i := ih v h
      refine ⟨fun y w hy => i.1 y w ?_, fun ⟨l, hl⟩ => i.2.1 ⟨z :: l, fun y w hy => ?_⟩,
        fun g hg => .ask (hg z v (i.1 z v (Function.update_self ..)) ▸ i.2.2 g hg)⟩
      · rw [Function.update_of_ne (fun d => by subst d; rw [e] at hy; cases hy)]; exact hy
      · by_cases d : y = z
        · exact d ▸ List.mem_cons_self
        · rw [Function.update_of_ne d] at hy; exact List.mem_cons_of_mem _ (hl y w hy)
end

end MoulinUnaided.Whole.Parts.Sizes.Path
