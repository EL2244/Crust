import MoulinHelped.Proof.RealYSplitBox
open Common.Hop MoulinHelped.Linking.Count
noncomputable section
namespace MoulinHelped.ByteMove.MarkCount
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count Common
open Common (Layer Gains Sends onBelow)
open Common.Hop (calls_add calls_le calls_one)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem mark_calls (c : Vault G ⊕ Empty → Bool) (w : Wires G) : Law.Calls c (probeMark w) 1 := by
  unfold probeMark
  split_ifs
  · trivial
  · exact Law.calls_map.2 (calls_one _)
theorem mark_low (ideal : Bool) (c : StepCall G ⊕ SecretCall G → Bool) (w : Wires G) (t : Unit) :
    Law.Calls (onBelow c) ((probeMark w).serve ((vault (G := G) ideal (Party G → Bytes) Bool).inner Nothing) t) 1 := by
  have h := spends_serve_inner (vault (G := G) ideal (Party G → Bytes) Bool) c Count.weight
    (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls ideal y))) (P := fun _ => True) t (f := probeMark w) (n := 1) ?_
  · exact Law.calls_iff.2 h
  · unfold probeMark
    split_ifs
    · trivial
    · exact ⟨by simp [Count.weight], fun r => trivial⟩
theorem mark_steps (k : Kit G) (hk : k.Ok) (c : Vault G → Bool) (x y z w : ℕ) (h1 : ∀ v, Vault.isOra v → (c v).toNat ≤ x)
    (h2 : ∀ v, ¬ Vault.isOra v → named v = none → (c v).toNat ≤ y) (h3 : ∀ v l, named v = some l → Count.Small l → (c v).toNat ≤ z)
    (l : 1 * x + 6000 * y + 7 * z ≤ w) (l2 : 1 ≤ w) : (wireMark k α).Steps isOra (onBelow c) Count.Inv w :=
  have S := wire_steps (α := α) k hk c x y z w h1 h2 h3 l
  ⟨S.first, S.host, fun _ s _ => Law.calls_mono (mark_calls _ s) l2⟩
theorem mark_profile (k : Kit G) : (wireMark k α).Profile isOra Vault.isOra (2 * ·) := wire_profile k α
theorem mark_own_ora (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends isOra A M) :
    (wireMark k α).Own isOra (onBelow Vault.isOra) A (2 ^ 3 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ (wireMark k α) _ _ A M hM).1 _ _ (mark_steps k hk _ 1 0 0 _ (fun _ _ => Bool.toNat_le _)
    (fun v o _ => by simp [o]) (fun v l e _ => by cases v <;> first | rfl | cases e) (by norm_num) (by norm_num))
theorem mark_low_steps (ideal : Bool) (k : Kit G) (hk : k.Ok) :
    ((wireMark k α).comp (vault ideal (Party G → Bytes) Bool)).Steps isOra (onBelow (!Low.isOra ·)) (fun s => Count.Inv s.1) (2 ^ 29) :=
  by
  refine ⟨fun _ _ m => (nomatch m), fun x s o i => Law.spends_map.2 ?_,
    fun _ s _ => calls_le (m := 0) (mark_low ideal _ s.1 s.2) (fun _ => trivial) (by norm_num)⟩
  refine spends_serve_inner (vault ideal _ Bool) _ Count.weight
    (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls ideal y))) s.2
    (wspends_via Count.weight ((answer_costs hk.1 x o s.1 i).weigh Count.weight 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    have := List.length_append (as := l.task.partyList) (bs := l.task.receiverList)
    cases v <;> cases e <;> simp only [Count.weight] <;> omega
theorem mark_low_sends (ideal : Bool) (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends isOra A M) :
    Sends Low.isOra ((vault ideal (Party G → Bytes) Bool).run ((wireMark k α).run A)) (2 ^ 29 * (M + 2)) := by
  have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (mark_profile k (α := α))).2.2 _ _ _ _ _ _ _
    (vault_profile (G := G) ideal (Party G → Bytes) Bool)
  rw [← tools.composes]
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (mark_low_steps ideal k hk))
end MoulinHelped.ByteMove.MarkCount
namespace MoulinHelped.ByteMove
open Classical Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count MoulinHelped.ByteMove.MarkCount Common
open Common (Layer Gains Sends onBelow)
open Moulin.Proof.Box (Ora X)
theorem markCounts : MarkCounts := by
  intro G k α hk A v M hv hM
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wireMark k α) isOra Vault.isOra (2 * ·) (mark_profile k)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (mark_own_ora k hk A M hM) hv
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) false (Party G → Bytes) Bool) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) false _ Bool)
  have B2 := P2.1 ⟨()⟩ ((wireMark k α).run A) _ 0 (own_zero (vault_steps (G := G) false _ Bool) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (core (lastB (G := G))) Low.isOra Sec.isOra (max · 1) (core_profile (lastB (G := G)))
  have B3 := P3.1 ⟨GameState.init⟩ ((vault (G := G) false _ Bool).run ((wireMark k α).run A)) _ 0 (own_zero (core_steps (lastB (G := G))) _) B2
  have e : (aboveMark k α).run A = (core (lastB (G := G))).run ((vault (G := G) false _ Bool).run ((wireMark k α).run A)) := by
    unfold aboveMark
    rw [tools.composes, tools.composes]
  have S3 := P3.2.1 ((vault (G := G) false _ Bool).run ((wireMark k α).run A)) _
    ((tools.owns _ _ _ _ _ _ _ _ (core (lastB (G := G))) Low.isOra _ _ _ (mark_low_sends false k hk A M hM)).1 _ _
      (core_steps_msgs (lastB (G := G))))
  refine ⟨e ▸ B3, e ▸ ?_⟩
  refine fun i => Law.calls_mono (S3 i) ?_
  omega
end MoulinHelped.ByteMove
