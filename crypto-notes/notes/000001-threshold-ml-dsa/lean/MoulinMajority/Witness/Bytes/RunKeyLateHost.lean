import MoulinMajority.Witness.Bytes.RunLayer
import MoulinMajority.Witness.OnBytes.Spec
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Shared.Games Common MoulinMajority MoulinMajority.Approvals

theorem kl_host_any {G : Setup} (k : Kit G) {α β : Type} (l : α → State G → X Bool) (l' : β → State G → X Bool) :
    (onBytes k l).host = (onBytes k l').host := by
  have e1 : (core (G := G) l).inner (vault (G := G) false (Party G → Bytes) α).V =
      (core (G := G) l').inner (vault (G := G) false (Party G → Bytes) β).V := by
    funext y s; cases y <;> rfl
  have e2 : ((vault (G := G) false (Party G → Bytes) α).comp (core l)).host =
      ((vault (G := G) false (Party G → Bytes) β).comp (core l')).host := by
    show Law.nest (vault (G := G) false (Party G → Bytes) α).host ((core l).inner _) =
      Law.nest (vault (G := G) false (Party G → Bytes) β).host ((core l').inner _)
    rw [e1]; rfl
  have e3 : ((vault (G := G) false (Party G → Bytes) α).comp (core l)).inner (wire k α).V =
      ((vault (G := G) false (Party G → Bytes) β).comp (core l')).inner (wire k β).V := by
    funext y s; cases y
    · show right _ = right _; rw [e2]
    · rfl
  have e4 : (above k l).host = (above k l').host := by
    show Law.nest (wire k α).host _ = Law.nest (wire k β).host _
    rw [e3]; rfl
  show Law.nest (above k l).host _ = Law.nest (above k l').host _
  rw [e4]; rfl

theorem kl_bstep {G : Setup} (k : Kit G) (L : ℕ) (g : Gt k L) (tab : ByteMove.Wit.Tab k)
    (hg : ∀ w, (g (.inr w) : (game k L).V w) = tab w) {y : ByteMove G} {z : (game k L).σ} {r : y.Reply} {z' : (game k L).σ} :
    BStep k L g y z r z' ↔ ByteMove.Wit.Answers k tab z y r z' := by
  have e : (fun w => (g (.inr w) : (game k L).V w)) = tab := funext hg
  unfold BStep ByteMove.Wit.Answers
  rw [e, show (game k L).host = (onBytes k (lost L)).host from rfl, kl_host_any k (lost L) (fun (_ : Unit) _ => pure true)]
  rfl
end MoulinMajority.OnBytes.Witness
