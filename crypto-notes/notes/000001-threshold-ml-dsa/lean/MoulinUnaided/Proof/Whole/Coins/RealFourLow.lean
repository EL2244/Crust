import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Proof.Whole.Coins.RealOnly
import MoulinUnaided.Whole.Pairwise.Prf
open Shared.Gauss
noncomputable section
namespace Moulin.Proof.Late.Quit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open _root_.Common (Layer odds Nothing)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Chain (toCore toOne toKey toSis)
open MoulinUnaided.Whole.Parts.Layouts (rules Cnt cnt_plant cnt_string)
open Moulin.Proof.Box (X)

theorem top {Q Z β : Type} {R : Q → Type} {V : Z → Type} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Leaves P p) :
    Only (MoulinUnaided.Whole.Draws.Quit.beside fun _ => True) P p := (Only.of_leaves h).mono (fun | .inl _, _ | .inr _, _ => trivial) fun _ h => h
theorem only_boxing {E : Engine.Setup} {F : Face E} {β : Type} {p : Mid F β} (h : Cnt MoulinUnaided.Whole.Parts.Layouts.asks p 0) (ok) :
    Only ok (fun _ => True) (inIdeal p) := by
  induction p with
  | ret b => trivial
  | coin n k ih => exact fun i => ih i (h i (PMF.mem_support_uniformOfFintype i))
  | ask x k ih =>
    cases x with
    | draw e l => exact fun z => ih z (h.2 z)
    | _ => exact absurd h.1 (Nat.not_succ_le_zero 0)
theorem sign_zero (C κ) {B} (h : ∀ i, Leaves (· = (⟨none, []⟩ : Box.Output)) (B i)) : let D := (toCore C).run ((toOne C κ).run B)
    Chain.mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) ≤ 0 := by
  have a := Chain.leaves_run (toOne C κ) (P' := (· = ⟨none, []⟩)) h fun _ _ e => by subst e; rfl
  have b := Chain.leaves_run (toCore C) (P' := (· = (none, []))) a fun _ _ e => by subst e; rfl
  have c := Chain.leaves_run (toKey C) (P' := (· = false)) b fun _ s e => by
    subst e; refine Core.leaves_via _ ?_
    unfold Chain.ending; cases s.named <;> simp <;> rfl
  dsimp only
  rw [Chain.silent C κ B fun i => ((Only.of_leaves (h i)).mono (fun _ h => h) fun _ e => by subst e; rfl).leaves, Chain.mlwe,
    odds_zero (leaves_any _ fun _ => leaves_any _ fun _ => c _), odds_zero (leaves_any _ fun _ => c _)]
  norm_num

end Moulin.Proof.Late.Quit
