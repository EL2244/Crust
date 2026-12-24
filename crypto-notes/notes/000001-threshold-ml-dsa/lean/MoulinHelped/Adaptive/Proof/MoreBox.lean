import MoulinHelped.Adaptive.Proof.MoreDefs
/-! # Runs on the ideal signer and supports -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

theorem onBox_eq {α : Type} (p : OverIdeal α) (l : List KeyState) : onBox G g p l = lawWith (box G g) p l := by
  let _ := Bad.of (G := G) ∅
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b l)
  | ask x k ih =>
    have e := onBox_bind (G := G) (g := g) (l := l) (call x) k
    rw [onBox_call] at e
    exact e.trans (congrArg (box G g x l).bind (funext fun r => ih r.1 r.2))
theorem Goes.onBox {α : Type} {x : OverIdeal α} {a : α} (h : Goes (box G g) x l τ a l₁) : (a, l₁) ∈ (onBox G g x l).support :=
  onBox_eq x l ▸ h.mem
theorem Goes.sure {α : Type} {p : α → Prop} {x : OverIdeal α} {a : α} (h : Goes (box G g) x l τ a l₁) (s : Sure p x) : p a :=
  letI := Bad.of (G := G) ∅; s.onBox g l _ h.onBox
/-- Oracle code leaves the signer alone and gives what the table gives. -/
theorem Goes.via {α : Type} {p : X α} {a : α} (h : Goes (box G g) (viaIdeal p) l τ a l₁) : l₁ = l ∧ a ∈ (fixed g p).support := by
  let _ := Bad.of (G := G) ∅
  have m := h.onBox
  rw [onBox_boxed, PMF.mem_support_map_iff] at m
  obtain ⟨b, hb, e⟩ := m
  cases e
  exact ⟨rfl, hb⟩
/-- A move makes one step of the state before the commit point. -/
theorem Goes.steps {x : Move G} {r : x.Reply} (h : Goes (box G g) (moveAt ω D x z n) l τ ((r, z₁), n₁) l₁) : z.Steps z₁ :=
  h.sure ((Stand.move_steps _ _ _ x z).run n)
end MoulinHelped.Adaptive.More
