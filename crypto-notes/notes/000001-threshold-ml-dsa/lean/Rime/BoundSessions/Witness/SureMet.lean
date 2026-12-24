import Rime.BoundSessions.Witness.Sess
import Rime.BoundSessions.Witness.SureSess
open Common Rime.BoundSessions.Model.Wit Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Live
export Rime.Live (Sign.ev Sign.ev_each Sign.ev_mem Sign.ev_mu Sign.mem_ev ev_mem group0 image_zero lift take_zero)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest

end Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (W0 ev_steer group0 mu pick0 rowed u v0)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff)
open Rime.Live.Sign.M (F)
open Rime.BoundSessions.Model.Wit hiding hand
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
section
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (signer ρ W)) → z.Ans}
def Hits (τ : (z : Ora (signer ρ W)) → z.Ans) (p : Run ρ W α) (a : α) : Prop := Lifted.OneH.Live.Path τ p.run (.ok a)
theorem hits_bind {p : Run ρ W α} {f : α → Run ρ W β} (a) {b} (h : Hits τ p a) (h' : Hits τ (f a) b) : Hits τ (p >>= f) b :=
  path_bind (p := p.run) h h'
theorem hits_each : ∀ {n : ℕ} {f : Fin n → Run ρ W α} {v : Fin n → α}, (∀ i, Hits τ (f i) (v i)) → Hits τ (each n f) v
  | 0, _, _, _ => congrArg Except.ok (Subsingleton.elim _ _)
  | _ + 1, _, v, h => hits_bind _ (h 0) (hits_bind _ (hits_each fun i => h i.succ) (congrArg Except.ok (Fin.cons_self_tail v)))
theorem hits_lift {q : X (signer ρ W) α} {a} (h : Lifted.OneH.Live.Path τ q a) : Hits τ (ExceptT.lift q) a := path_map h
theorem hits_test {b} {c : Prop} (h : c) : Hits τ (must b (test c)) () := by unfold test; rw [if_pos h]; rfl
end
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
theorem hits_member {α : Type} {i} {q : Z ρ (W0 C h) α} {o} (e : o ∈ (fixed Wit.hand q).support) :
    Hits (τ0 C h) (member (_root_.Rime.BoundSessions.Model.Wit.held0 C h _) i q) o := by
  have : hand (τ0 C h) (_root_.Rime.BoundSessions.Model.Wit.held0 C h _ i) = Wit.hand := funext fun z => by cases z <;> rfl
  exact hits_lift ((path_hand ..).2 (this ▸ path_iff.2 e))
theorem met : Met := by
  intro ρ m
  have hρ := rowed ρ m
  let h : Fin ρ.n := ⟨0, (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.n) ρ hρ.listed⟩
  refine ⟨W0 ∅ h, τ0 ∅ h, ⟨fun _ _ _ _ => rfl, fun x c m rnd s e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl⟩,
    Live.toyTable_support _ _ _ sess_support, group0 ∅ h _, 0, _root_.Rime.BoundSessions.Model.Wit.held0 ∅ h _,
    ⟨fun _ => Live.image_zero.symm, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩, fun S => ?_⟩
  have s₁ i := step_offer (C := ∅) (h := h) i empty 0
  let k₁ : Store ρ (W0 ∅ h) := { (empty : Store ρ (W0 ∅ h)) with offered := update (empty : Store ρ (W0 ∅ h)).offered (u 0) true }
  have s₂ (i) : ∃ o ∈ (fixed Wit.hand (session (group0 ∅ h _) (_root_.Rime.BoundSessions.Model.Wit.held0 ∅ h _ i).toShare (.commit (u 0) 0 S fun _ => u 0) k₁)).support,
      (o.1.getD (0 : Dig × Wraps ρ × Dig)).1 = 0 ∧ (o.1.getD (0 : Dig × Wraps ρ × Dig)).2.1 = 0 ∧ o.2.2 ≠ [.commit] ∧
      (i ∈ S.1 → o.1.isSome ∧ o.2.1.committed (u 0) = some (v0 ρ, S, fun _ => u 0)) ∧ (i ∉ S.1 → o.2.1.committed (u 0) = none) := by
    by_cases m : i ∈ S.1
    · exact ⟨_, step_commit i hρ (s := k₁) (f := 0) 1 (by simp [k₁]) m, rfl, rfl, nofun, fun _ => ⟨rfl, by simp⟩, fun q => (q m).elim⟩
    · refine ⟨(none, k₁, []), Live.Sign.mem_ev ?_, rfl, rfl, nofun, fun q => (m q).elim, fun _ => rfl⟩
      simp only [session, Masked.step]; rw [if_neg fun q => m q.1.2.1]; rfl
  choose o₂ a₂ b₂ b₂' n₂ c₂ d₂ using s₂
  have s₃ (i) : ∃ o ∈ (fixed Wit.hand (session (group0 ∅ h _) (_root_.Rime.BoundSessions.Model.Wit.held0 ∅ h _ i).toShare (.reveal (u 0) S 0 0 [] []) (o₂ i).2.1)).support,
      o.1.getD (0 : Seed × (Fin ρ.n → B 80)) = 0 ∧
      (i ∈ S.1 → o.1.isSome ∧ o.2.1.revealed (u 0) = some (v0 ρ, cont S false 0 fun _ => u 0)) := by
    by_cases m : i ∈ S.1
    · exact ⟨_, step_reveal i (f := 0) false 0 (c₂ i m).2 m rfl, rfl, fun _ => ⟨rfl, by simp⟩⟩
    · refine ⟨(none, (o₂ i).2.1, []), Live.Sign.mem_ev ?_, rfl, fun q => (m q).elim⟩
      simp only [session, Masked.step, d₂ i m]; rfl
  choose o₃ a₃ b₃ c₃ using s₃
  have s₄ (i) : ∃ o ∈ (fixed Wit.hand (session (group0 ∅ h _) (_root_.Rime.BoundSessions.Model.Wit.held0 ∅ h _ i).toShare (.sign (u 0) 0 0) (o₃ i).2.1)).support,
      i ∈ S.1 → o.1 = some fun _ => some 0 := by
    by_cases m : i ∈ S.1
    · exact ⟨_, step_sign i hρ (f := 0) 0 (c₃ i m).2 fun _ _ => Live.take_zero .., fun _ => rfl⟩
    · exact ⟨_, Live.Sign.ev_mem _ _, fun q => (m q).elim⟩
  choose o₄ a₄ b₄ using s₄
  have z (k : Fin ρ.K) : openSum ρ.t (∑ i ∈ S.1, (cellOf (Common.image (group0 ∅ h (F ρ)).A
      (((kept (o₂ i).2.1 (u 0)).nonce k).getD 0))).wrap) = openSum ρ.t 0 := by
    rw [sum_congr rfl fun i m => by rw [show kept (o₂ i).2.1 (u 0) = v0 ρ by rw [kept, (c₂ i m).2]; rfl]]
    funext p; simp [openSum, v0, group0, cellOf, High.wrap]
  have key : (group0 ∅ h (F ρ)).key = 0 := by simp [Group.key, group0]
  refine ⟨_, ⟨0, hρ.pos⟩, path_iff.1 (hits_bind _ (hits_each fun i => hits_member (s₁ i)) (hits_bind _ (hits_each (v := fun _ => u 0) fun _ => rfl)
    (hits_bind o₂ (hits_each fun i => hits_member (a₂ i)) (hits_bind _ (hits_test fun i _ => n₂ i) (hits_bind _ (hits_test fun i m => (c₂ i m).1)
    (hits_bind o₃ (hits_each fun i => hits_member ?_)
    (hits_bind _ (hits_test fun i m => (c₃ i m).1) (hits_bind (mu false) (hits_lift (path_iff.2 (Live.Sign.mem_ev
      (Live.Sign.ev_mu _ _ (fun _ => rfl) _ false)))) (hits_bind (fun _ => some (pick0 false)) (hits_lift (path_iff.2 (Live.Sign.mem_ev ?_)))
    (hits_bind _ (hits_test ⟨⟨0, hρ.pos⟩, rfl⟩) (hits_bind o₄
    (hits_each fun i => hits_member ?_) (hits_bind _ (hits_test fun i m => by rw [b₄ i m]; rfl) rfl)))))))))))),
    fun i m => by simp only [b₄ i m]; rfl⟩
  · rw [show (fun j => ((o₂ j).1.getD 0).1) = 0 from funext b₂, sum_eq_zero fun j _ => b₂' j]; exact a₃ i
  · simp only [Live.Sign.ev_each, z, key]; funext _; exact ev_steer _ _ (fun _ => rfl) hρ.hidden hρ.five false
  · rw [show ungated S (fun j => (o₃ j).1.getD (0 : Seed × (Fin ρ.n → B 80))) = 0 from funext fun j => by
        simp only [ungated, b₃, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ite_self]; exact gated_zero,
      show (fun j => B.take 32 (((o₃ j).1.getD (0 : Seed × (Fin ρ.n → B 80))).2 i)) = 0 from funext fun j => by
        rw [b₃ j]; exact take_tag i]
    exact a₄ i
end Rime.BoundSessions.Model.Honest.Meet
