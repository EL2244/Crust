import Rime.BoundSessions.Witness.SureStep
open Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Live
export Rime.Live (lift mem_map)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest

end Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Model.Honest.Meet
export Rime.Witness.Honest.Meet (ev_mu' ev_pick' muAt nd_steer pickAt sure)
end Rime.BoundSessions.Model.Honest.Meet
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Live.Sign
open Rime.Witness.Honest.Meet (sure nd_steer muAt pickAt ev_mu' ev_pick')
open Rime.BoundSessions.Model.Honest.Meet (masksAt sums)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (signer ρ W)) → z.Ans}
def Ends (τ : (z : Ora (signer ρ W)) → z.Ans) (p : Run ρ W α) (Q : α → Prop) : Prop :=
  ∀ o, Lifted.OneH.Live.Path τ p.run o → o = .error true ∨ ∃ a, o = .ok a ∧ Q a
theorem ends_bind {p : Run ρ W α} {f : α → Run ρ W β} {P Q} (h : Ends τ p P) (h' : ∀ a, P a → Ends τ (f a) Q) : Ends τ (p >>= f) Q := by
  intro o e
  obtain ⟨r, a, b⟩ := path_bind_iff (p := p.run) |>.1 e
  rcases h r a with rfl | ⟨x, rfl, m⟩
  · exact .inl (Eq.symm b)
  · exact h' x m o b
theorem ends_pure {a : α} {Q : α → Prop} (h : Q a) : Ends τ (pure a) Q := fun _ e => .inr ⟨a, Eq.symm e, h⟩
theorem ends_each : ∀ {n : ℕ} {f : Fin n → Run ρ W α} {Q : Fin n → α → Prop}, (∀ i, Ends τ (f i) (Q i)) →
    Ends τ (each n f) fun v => ∀ i, Q i (v i)
  | 0, _, _, _ => ends_pure fun i => i.elim0
  | _ + 1, _, _, h => ends_bind (h 0) fun _ a => ends_bind (ends_each fun i => h i.succ) fun _ b => ends_pure (Fin.cases a b)
theorem ends_lift {q : X (signer ρ W) α} {Q : α → Prop} (h : ∀ a, Lifted.OneH.Live.Path τ q a → Q a) : Ends τ (ExceptT.lift q) Q := fun _ e =>
  let ⟨a, b, c⟩ := path_map_iff.1 e; .inr ⟨a, c.symm, h a b⟩
theorem ends_member {a i} {q : Z ρ W α} {Q : α → Prop} (h : ∀ o, Lifted.OneH.Live.Path (hand τ (a i)) q o → Q o) : Ends τ (member a i q) Q :=
  ends_lift fun o e => h o ((path_hand ..).1 e)
theorem ends_stop (c : Prop) : Ends τ (must true (test c)) fun _ => c := by
  unfold test; split
  · next h => exact ends_pure h
  · exact fun _ e => .inl (Eq.symm e)
theorem ends_test {c : Prop} (h : c) : Ends τ (must false (test c)) fun _ => True := by
  unfold test; rw [if_pos h]; exact ends_pure trivial
theorem meeting_holds : Meeting := by
  intro ρ hρ W τ g E a S ctx msg salt ⟨_, ag⟩ len o m
  refine (?_ : Ends τ (meeting g a S ctx msg salt) _) o (path_iff.2 m)
  obtain ⟨i₀, m₀⟩ : S.1.Nonempty := card_pos.1 (by rw [S.2]; exact (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.t) ρ hρ)
  refine ends_bind (ends_each fun i => ends_member fun o e => offer_path e) fun o₁ h₁ => ?_
  refine ends_bind (ends_each (Q := fun i hd => (o₁ i).2.1.offered hd) fun i => ?_) fun hd h₂ => ?_
  · obtain ⟨hd, e, u⟩ := h₁ i; rw [e]; exact ends_pure u
  refine ends_bind (ends_each fun i => ends_member (Q := fun o => i ∈ S.1 → _) fun o e m =>
    commit_path (h₂ i) ((ag i).1.symm ▸ m) (by rw [(ag i).1]) e) fun o₂ h₃ => ends_bind (ends_stop _) fun _ n => ?_
  have h₄' (i) (m : i ∈ S.1) := (h₃ i m).resolve_left (n i m)
  have : Nonempty (Stamp ρ W × Seed) := ⟨(⟨0, S, 0⟩, 0)⟩
  choose! z h₄ using h₄'
  refine ends_bind (ends_test fun i m => by obtain ⟨⟨_, e⟩, -⟩ := h₄ i m; rw [e]; rfl) fun _ _ => ?_
  have cm (i) (m : i ∈ S.1) : ((o₂ i).1.getD 0).1 = (vals τ g (a i) (hd i) (z i)).commit := by obtain ⟨⟨_, e⟩, -⟩ := h₄ i m; rw [e]; rfl
  have kv (i) (m : i ∈ S.1) : kept (o₂ i).2.1 (hd i) = vals τ g (a i) (hd i) (z i) := by rw [kept, (h₄ i m).2]; rfl
  refine ends_bind (ends_each fun i => ends_member (Q := fun o => i ∈ S.1 → _) fun o e m =>
    reveal_path (h₄ i m).2 ((ag i).1.symm ▸ m) len ((ag i).1.symm ▸ cm i m) e) fun o₃ h₅ => ?_
  refine ends_bind (ends_test fun i m => by obtain ⟨_, e, -⟩ := (h₅ i m).1; rw [e]; rfl) fun _ _ => ?_
  refine ends_bind (ends_lift fun mu e => ((sure (nd_digest (fun _ => nd_call _) _ _)).1 e).trans
    (ev_mu' (φ := fun y => τ (.f y)) (fun _ => rfl) _ _)) fun mu h₆ => ?_
  subst h₆
  refine ends_bind (ends_lift fun pk e => (sure (nd_each _ _ fun _ => nd_steer (fun _ => nd_call _) _ _ _ _ _)).1 e) fun pk h₇ => ?_
  refine ends_bind (ends_stop _) fun _ some => ?_
  refine ends_bind (ends_each fun i => ends_member (Q := fun o => i ∈ S.1 → _) fun o e m => sign_path (pk := pk)
    (pad := fun j => (vals τ g (a j) (hd j) (z j)).pad) (h₅ i m).2.1 (fun j q => ?_) (fun j q => ?_) (fun k => ?_) some e) fun o₄ h₈ => ?_
  · have := vals_cm τ g (a j) (hd j) (z j)
    rw [(ag j).1] at this
    show τ (.s (.commit g.gid j (ungated S (fun i => (o₃ i).1.getD 0) j))) = (((o₂ j).1.getD 0).1, _)
    obtain ⟨_, e, -⟩ := (h₅ j q).1
    have gs : ungated S (fun i => (o₃ i).1.getD 0) j = (vals τ g (a j) (hd j) (z j)).sd := by
      simp only [ungated, e, Option.getD_some, (ag j).1]
      refine Eq.trans (congrArg _ (funext fun l => ?_)) (gated_twice _ _)
      split
      · next n =>
        obtain ⟨ne, ml⟩ := mem_erase.1 n
        obtain ⟨t, e', u⟩ := (h₅ l ml).1
        rw [e', (ag j).2.2 l ne]
        exact (u j (by rw [(ag l).1]; exact mem_erase.2 ⟨ne.symm, q⟩)).trans (by rw [(ag l).1])
      · rfl
    rw [gs, cm j q]; exact this
  · rw [(ag i).1] at q
    obtain ⟨ne, q⟩ := mem_erase.1 q
    obtain ⟨t, e, u⟩ := (h₅ j q).1
    show B.take 32 (((o₃ j).1.getD 0).2 i) = _
    rw [e, (ag i).2.2 j ne]
    exact (congrArg (B.take 32) ((u i (by rw [(ag j).1]; exact mem_erase.2 ⟨ne.symm, m⟩)).trans (by rw [(ag j).1]))).trans (take_cut _)
  · rw [h₇, ev_each]
    refine (congrArg (fun w => pickAt _ _ _ _ _ (openSum ρ.t w)) ?_).trans (ev_pick' (φ := fun y => τ (.f y)) (fun _ => rfl) ..).symm
    show (∑ j ∈ S.1, ((o₂ j).1.getD 0).2.1) k - ∑ j ∈ S.1, _ = _
    rw [Finset.sum_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun j q => by obtain ⟨⟨_, e⟩, -⟩ := h₄ j q; rw [e, ← kv j q]; exact add_sub_cancel_right ..
  refine ends_bind (ends_test fun i m => by obtain ⟨_, _, e, -⟩ := h₈ i m; rw [e]; rfl) fun _ _ => ends_pure fun k fl => ?_
  have each' (i) (m : i ∈ S.1) := (h₈ i m).imp fun z => Exists.imp fun pts ⟨e, l, f⟩ => And.intro l (f k (((o₄ i).1.getD fun _ => none) k |>.getD 0) (by
    have := fl i m
    simp only [e, Option.getD_some] at this ⊢
    obtain ⟨w, q⟩ := Option.isSome_iff_exists.1 this; rw [q]; rfl))
  obtain ⟨_, _, -, y, hy, -⟩ := each' i₀ m₀
  have mem {i n} (q : n ∈ (o₃ i).2.2 ++ (o₄ i).2.2) : (i, n) ∈ (List.finRange ρ.n).flatMap fun i => ((o₃ i).2.2 ++ (o₄ i).2.2).map (i, ·) :=
    List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_map.2 ⟨n, q, rfl⟩⟩
  refine ⟨y, hy, ⟨S, _, k, ⟨i₀, _, mem (List.mem_append_left _ (by rw [(h₅ i₀ m₀).2.2]; exact List.mem_singleton.2 rfl))⟩, fun j q _ => ?_⟩, ?_⟩
  · obtain ⟨_, pts, l, y', hy', u, -⟩ := each' j q
    cases hy.symm.trans hy'
    exact ⟨pts, mem (List.mem_append_right _ (by rw [l]; exact List.mem_singleton.2 rfl)), u⟩
  exact sums hρ ag fun j q => by obtain ⟨_, _, -, y', hy', -, e⟩ := each' j q; cases hy.symm.trans hy'; rw [← kv j q] at e; exact e
end Rime.BoundSessions.Model.Honest.Meet
