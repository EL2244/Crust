import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Roster.FlatBookBase
import Moulin.Proof.Majority.Roster.FlatPlanBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
open MoulinUnaided.Whole.Marking
noncomputable section
namespace MoulinUnaided.Whole.StrongWin.Flat
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Marking
open Shared.Gauss.Tool
variable {α β Q σ : Type} {R : Q → Type} {x : Fin 64}

theorem law_leaves {P : β → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R β} (hp : Leaves P p) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hp
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask y k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (hp b.1) b.2 r hb
theorem couples_right {γ : Type} {p : PMF β} {q : PMF γ} {r} (h : Marking.Couples p q r) : Marking.Couples p q fun a b => r a b ∧ b ∈ q.support :=
  fun F F' e => (h F (fun b => if b ∈ q.support then F' b else ⊤) fun a b k => by
    split_ifs with hb; exacts [e a b ⟨k, hb⟩, le_top]).trans (avg_le_on fun b hb => (if_pos hb).le)
end MoulinUnaided.Whole.StrongWin.Flat
