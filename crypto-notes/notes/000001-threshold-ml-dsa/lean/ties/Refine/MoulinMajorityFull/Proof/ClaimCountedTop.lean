import Refine.MoulinMajorityFull.Proof.ClaimCountedGate
import Refine.MoulinMajorityFull.Proof.ClaimCountedSafe
import Refine.MoulinMajorityFull.Proof.ClaimFedGame
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MoulinMajority.ByteMove MoulinMajority.Linking MoulinMajority.Approvals MoulinMajority.Approvals.Join MoulinMajority.OnBytes
open Common (Layer Game Nothing onBelow)
open Common.Hop (tools)
variable {G : Setup} {α β γ : Type}

theorem spends_popFeed {Q : Type} {R : Q → Type} {T : Type} [Fintype T] [Nonempty T] (c : Q → Bool) {P' : γ → ℕ → Prop} :
    ∀ (p : Prog Q R γ) (l : List T) (n : ℕ), Law.Spends c p n P' → Law.Spends c (popFeed T p l) n fun r m => P' r.1 m := by
  intro p
  induction p with
  | ret a => intro l n h; exact h
  | ask x k ih => intro l n h; exact ⟨h.1, fun r => ih r l _ (h.2 r)⟩
  | draw p k ih =>
    intro l n h
    unfold popFeed
    split_ifs with hT
    · split
      · exact ih _ _ n (h _ (mem_cast_uniform hT _))
      · exact fun b hb => ih b [] n (h b hb)
    · exact fun b hb => ih b l n (h b hb)

variable (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
theorem spends_raise {Z : Type} {V : Z → Type} {P' : γ → ℕ → Prop} :
    ∀ (p : Prog (Empty ⊕ Z) (Two Nothing V) γ) (n : ℕ), Law.Spends sides p n P' → Law.Spends (fun _ => true) (Hop.raise p) n P' := by
  intro p
  induction p with
  | ret a => intro n h; exact h
  | draw d f ih => intro n h b hb; exact ih b n (h b hb)
  | ask y f ih =>
    intro n h
    rcases y with e | z
    · exact e.elim
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem spends_viaPt {P' : γ → ℕ → Prop} :
    ∀ (q : Prog (beside k L out last).Z (beside k L out last).V γ) (n : ℕ), Law.Spends (fun _ => true) q n P' →
      Law.Spends (fun _ => true) (q.via (toPoint k L out last)) n P' := by
  intro q
  induction q with
  | ret a => intro n h; exact h
  | draw d f ih => intro n h b hb; exact ih b n (h b hb)
  | ask z f ih =>
    intro n h
    rcases z with e | e | ((e | e | z) | f' | e)
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    · exact e.elim

abbrev lastNo (G : Setup) (β : Type) : LayerOutput G β → State G → X Bool := fun _ _ => pure false
section
variable (k : Kit G) (InvA : (above k (lastNo G β)).σ → Prop)
theorem bareFed_stepsI (s1 : (above k (lastNo G β)).Steps ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) InvA (2 ^ 39))
    (s2 : (above k (lastNo G β)).Steps ByteMove.isOra (onBelow fun y => !Sec.isOra y) InvA (2 ^ 30)) :
    (bareFed k β).Steps ByteMove.isOra sides (fun s => InvA s.1 ∧ True) (2 ^ 40) :=
  steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k _) ((safeFed k).comp (kemGame k)) ByteMove.isOra Sec.isOra
    (fun _ => false) (fun _ => 1) InvA _ (2 ^ 39) (2 ^ 30) 8 (safeFed_profile k) s1 s2 (safeFed_steps k)) (by norm_num)
theorem bareOn_stepsI (s1 : (above k (lastNo G β)).Steps ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) InvA (2 ^ 39))
    (s2 : (above k (lastNo G β)).Steps ByteMove.isOra (onBelow fun y => !Sec.isOra y) InvA (2 ^ 30)) :
    (OnBytes.bare k (LayerOutput G β)).Steps ByteMove.isOra sides (fun s => InvA s.1 ∧ True) (2 ^ 40) :=
  steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k _) ((safe k true).comp (kemGame k)) ByteMove.isOra Sec.isOra
    (fun _ => false) (fun _ => 1) InvA _ (2 ^ 39) (2 ^ 30) 8 (safe_profile k) s1 s2 (safe_steps k)) (by norm_num)
theorem gate0_steps (c : ByteMove G → Bool) (w : ℕ) (h : ∀ x s, Law.Calls c (Approvals.answer k x s) w) :
    (approvalLayer k (out0 (G := G) (β := β))).Steps Approvals.isOra (onBelow c) (fun _ => True) w :=
  gate_steps k (out0 (G := G) (β := β)) c w h fun _ _ => trivial
theorem gatedFed_stepsI (s1 : (above k (lastNo G β)).Steps ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) InvA (2 ^ 39))
    (s2 : (above k (lastNo G β)).Steps ByteMove.isOra (onBelow fun y => !Sec.isOra y) InvA (2 ^ 30)) :
    (gatedFed k β).Steps Approvals.isOra sides (fun s => True ∧ (InvA s.2.1 ∧ True)) (2 ^ 41 + 2 ^ 6) := by
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have g1 := gate0_steps (β := β) k ByteMove.isOra 32 fun x s => Law.calls_mono (calls_less (answer_cnt k x s).1 one) (by norm_num)
  have g2 := gate0_steps (β := β) k (!ByteMove.isOra ·) 1 fun x s => (answer_cnt k x s).2.1
  exact steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (approvalLayer k _) (bareFed k β) Approvals.isOra ByteMove.isOra (fun _ => false)
    (fun _ => 2) _ _ 32 1 (2 ^ 40) (onBytesFed_profile k _) ((all_below ByteMove.isOra).symm ▸ g1) g2
    (bareFed_stepsI k InvA s1 s2)) (by norm_num)
abbrev gatedOn (k : Kit G) (β : Type) := (approvalLayer k (out0 (G := G) (β := β))).comp (OnBytes.bare k (LayerOutput G β))
theorem gatedOn_stepsI (s1 : (above k (lastNo G β)).Steps ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) InvA (2 ^ 39))
    (s2 : (above k (lastNo G β)).Steps ByteMove.isOra (onBelow fun y => !Sec.isOra y) InvA (2 ^ 30)) :
    (gatedOn k β).Steps Approvals.isOra sides (fun s => True ∧ (InvA s.2.1 ∧ True)) (2 ^ 41 + 2 ^ 6) := by
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have g1 := gate0_steps (β := β) k ByteMove.isOra 32 fun x s => Law.calls_mono (calls_less (answer_cnt k x s).1 one) (by norm_num)
  have g2 := gate0_steps (β := β) k (!ByteMove.isOra ·) 1 fun x s => (answer_cnt k x s).2.1
  exact steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (approvalLayer k _) (OnBytes.bare k _) Approvals.isOra ByteMove.isOra (fun _ => false)
    (fun _ => 2) _ _ 32 1 (2 ^ 40) (bare_profile k) ((all_below ByteMove.isOra).symm ▸ g1) g2
    (bareOn_stepsI k InvA s1 s2)) (by norm_num)
theorem gatedOn_profile : (gatedOn k β).Profile Approvals.isOra (fun _ => false) fun _ => 2 :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (gate_profile k _)).2.2 _ _ _ _ _ _ _ (bare_profile k)
end

end Refine.MoulinMajorityFull
