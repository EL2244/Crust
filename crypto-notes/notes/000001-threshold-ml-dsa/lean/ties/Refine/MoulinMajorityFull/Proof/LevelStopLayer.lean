import Refine.MoulinMajorityFull.Proof.LevelStop
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.OnBytes (Node)
open Common (Layer Nothing onBelow)
variable {G : Setup} {α β : Type} (k : Kit G) (H : CoordinatorProg G (β × List ℕ))

def meetingFin (α : Type) : Layer (Party G → Bytes) (Play.Reply (G := G)) α (Party G → Bytes) (Reply (G := G))
    (α × Option (β × List ℕ) × Bool) where
  σ := Node H × Log G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, Node.root H, {})
  host x z := (OnBytes.served k H x z).via fun y => .ask (.inl y) .ret
  last a z := (fun y => (a, y, z.2.odd)) <$> (finishCoordinator z.2 (Node.rest H z.1)).via fun y => .ask (.inl y) .ret

theorem meetingFin_profile : (meetingFin k H α).Profile Play.isOra isOra id := meeting_profile (α := α) k H

theorem spends_widen {Q γ : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R γ} {n m : ℕ} {P : γ → Prop}
    (h : Law.Spends o p n fun a _ => P a) (l : n ≤ m) : Law.Spends o p m fun a _ => P a := by
  induction p generalizing n m with
  | ret a => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb) l
  | ask x g ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem calls_inl {Q Z γ : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {p : Prog Q R γ} {n : ℕ}
    (h : Law.Calls c p n) : Law.Calls (onBelow c) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem finishCoordinator_plain (s : Log G) : ∀ p : CoordinatorProg G β, Law.Calls (!isOra ·) (finishCoordinator s p) 0
  | .ret _ => trivial
  | .draw _ g => fun b _ => finishCoordinator_plain s (g b)
  | .ask (.inl (.ora _)) g => ⟨le_rfl, fun y => finishCoordinator_plain s (g y)⟩
  | .ask (.inl (.fn _)) g => ⟨le_rfl, fun y => finishCoordinator_plain s (g y)⟩
  | .ask (.inl (.committee ..)) g | .ask (.inl (.outside ..)) g | .ask (.inl (.start ..)) g | .ask (.inl (.reply ..)) g
  | .ask (.inl (.abort _)) g | .ask (.inl (.sign ..)) g | .ask (.inl (.hedge ..)) g | .ask (.inl (.refused ..)) g => finishCoordinator_plain s (g none)
  | .ask (.inr none) g => finishCoordinator_plain s (g s.parties.length)
  | .ask (.inr (some _)) g => finishCoordinator_plain s (g idle)

end Refine.MoulinMajorityFull.Level
