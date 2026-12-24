import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Whole.Commit.Scheme
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
open _root_.Common (ofCoins Two Leaves)
open Common.Law (Calls Spends)
open Quantum (Yields)
open _root_.Common (onBelow Nothing)
open Common.Hop (leaves_bind leaves_true)
open MoulinUnaided.Whole.Parts.Layouts (Cnt Small serve_calls yields_serve spends_and draws_calls cnt_answer gate_real)
variable {G : Setup} {F : Face G} {α β γ ι : Type} {o : F.Q → Bool}

def Few (d : (Point G → Option (Val G)) × ℕ) : Prop := {p | d.1 p ≠ none}.encard ≤ d.2
theorem Few.update {T : Point G → Option (Val G)} {n : ℕ} (h : Few (T, n)) (x v) : Few (Function.update T x v, n + 1) := by
  refine ((Set.encard_le_encard (t := insert x {p | T p ≠ none}) fun p hp => ?_).trans (Set.encard_insert_le _ _)).trans (by
    push_cast; exact add_le_add h le_rfl)
  by_cases e : p = x
  · exact .inl e
  · exact .inr (by simpa [Function.update_of_ne e] using hp)
variable {P : β → (Point G → Option (Val G)) → Prop}

variable {V : Keyed F α} {w : ℕ} {φ : V.K.σ → ℕ} (hK : Parts.Layouts.Small V.K o w φ) (hφ : ∀ K s, φ (V.give K s) = φ s)
include hK hφ

omit hK hφ in
theorem spends_side {Z : Type} {R : Z → Type} {Q : Type} {R' : Q → Type} {p : Prog Z R β} {P : β → Prop} {n : ℕ}
    (h : Law.Spends (fun _ => true) p n fun b _ => P b) :
    Law.Spends (fun _ => true) (p.via (R' := Two R' R) fun z => call (Sum.inr z)) n fun b _ => P b := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

end MoulinUnaided.Whole.LatticeCommit
