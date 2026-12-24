import MoulinMajority.Proof.ByteCountWire
import MoulinMajority.Witness.Bytes.RunLayer
import MoulinMajority.Witness.OnBytes.Walk
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G) {L : ℕ}

theorem gb_core_inner (V₀ : Empty → Type) :
    (core (G := G) (lost (G := G) L)).inner V₀ = (core (G := G) fun (_ : Unit) _ => pure true).inner V₀ := by
  funext y s; rcases y with x | z
  · rfl
  · exact z.elim
theorem gb_mid_host : ((vault (G := G) false (Party G → Bytes) (LayerOutput G (End G))).comp (core (G := G) (lost (G := G) L))).host =
    (ByteMove.Wit.Mid G).host := by
  funext q m
  show Law.nest (vault (G := G) false (Party G → Bytes) (LayerOutput G (End G))).host ((core (G := G) (lost (G := G) L)).inner Nothing) q m =
    Law.nest (vault (G := G) false (Party G → Bytes) Unit).host ((core (G := G) fun (_ : Unit) _ => pure true).inner Nothing) q m
  rw [gb_core_inner]
  rfl
theorem gb_mid_inner : ((vault (G := G) false (Party G → Bytes) (LayerOutput G (End G))).comp (core (G := G) (lost (G := G) L))).inner Nothing =
    (ByteMove.Wit.Mid G).inner Nothing := by
  funext y s; rcases y with x | z
  · show right (((vault (G := G) false (Party G → Bytes) (LayerOutput G (End G))).comp (core (G := G) (lost (G := G) L))).host x s) =
      right ((ByteMove.Wit.Mid G).host x s)
    rw [gb_mid_host]
    rfl
  · rfl
theorem gb_host : (game k L).host = (ByteMove.Wit.Γ k).host := by
  funext x s
  show Law.nest (Law.nest (wire k (LayerOutput G (End G))).host
      (((vault (G := G) false (Party G → Bytes) (LayerOutput G (End G))).comp (core (G := G) (lost (G := G) L))).inner Nothing))
      ((ByteMove.Wit.Lows k).inner _) x s =
    Law.nest (Law.nest (wire k Unit).host ((ByteMove.Wit.Mid G).inner Nothing)) ((ByteMove.Wit.Lows k).inner _) x s
  rw [gb_mid_inner]
  rfl
variable (g : Gt k L)
theorem gb_of_answers {y : ByteMove G} {z z' : (game k L).σ} {r : y.Reply}
    (h : ByteMove.Wit.Answers k (fun w => g (.inr w)) z y r z') : BStep k L g y z r z' := by
  unfold BStep; rw [gb_host]; exact h

theorem gb_closed_wire (c : ℕ) (a b : Bytes) (w : Wires G) (l : Link G) (hl : w.links[c]? = some l) (ho : l.isOpen = false) :
    w.answer k (.reply c a b) = .ret (none, w) := by
  show act k (.reply c a b) w = _
  simp only [act]
  rw [Byte.wc_bind_eq]
  show (_ : W G Bytes) w = _
  simp only [hl]
  unfold Link.reply
  rw [Byte.wc_bind_eq]
  simp only [need', ho, Bool.false_eq_true, if_false]
  rfl
theorem gb_closed (c : ℕ) (a b : Bytes) (z : (game k L).σ) (l : Link G) (hl : z.1.1.links[c]? = some l) (ho : l.isOpen = false) :
    BStep k L g (.reply c a b) z none z := by
  apply gb_of_answers
  refine ByteMove.Wit.answers_of_walk k (fun w => g (.inr w)) z (.reply c a b) none z.1.1 (z.1.2, z.2) ?_
  rw [gb_closed_wire k c a b z.1.1 l hl ho]
  exact ByteMove.Wit.walk_ret k _ _ _
end MoulinMajority.OnBytes.Witness
