import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Controls.NeverBase
import Rime.Witness.Controls.SeizeBase
import Rime.Witness.Game.KeyRun
import Rime.Witness.Game.Sess
import Rime.Witness.Honest.Step
import Rime.Witness.HonestStatement
open Common Rime.Model Rime.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness.Honest.Meet
open Classical Finset Function Common Rime.Masked Rime.Witness
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff)
open Rime.Live.Sign.M (F)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
section
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (Model.signer ρ W)) → z.Ans}
def Hits (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (p : Run ρ W α) (a : α) : Prop := Lifted.OneH.Live.Path τ p.run (.ok a)
theorem hits_bind {p : Run ρ W α} {f : α → Run ρ W β} (a) {b} (h : Hits τ p a) (h' : Hits τ (f a) b) : Hits τ (p >>= f) b :=
  path_bind (p := p.run) h h'
theorem hits_each : ∀ {n : ℕ} {f : Fin n → Run ρ W α} {v : Fin n → α}, (∀ i, Hits τ (f i) (v i)) → Hits τ (each n f) v
  | 0, _, _, _ => congrArg Except.ok (Subsingleton.elim _ _)
  | _ + 1, _, v, h => hits_bind _ (h 0) (hits_bind _ (hits_each fun i => h i.succ) (congrArg Except.ok (Fin.cons_self_tail v)))
theorem hits_lift {q : X (Model.signer ρ W) α} {a} (h : Lifted.OneH.Live.Path τ q a) : Hits τ (ExceptT.lift q) a := path_map h
theorem hits_test {b} {c : Prop} (h : c) : Hits τ (must b (test c)) () := by unfold test; rw [if_pos h]; rfl
end
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
theorem hits_member {α : Type} {i} {q : Z ρ (W0 C h) α} {o} (e : o ∈ (fixed Live.Sign.M.hand q).support) :
    Hits (τ0 C h) (member (held0 C h _) i q) o := by
  have : hand (τ0 C h) (held0 C h _ i) = Live.Sign.M.hand := funext fun z => by cases z <;> rfl
  exact hits_lift ((path_hand ..).2 (this ▸ path_iff.2 e))
theorem step_real {i s c s'} (e : Step (C := C) (h := h) .all i s c s') :
    (c.o, s', c.n) ∈ (fixed Live.Sign.M.hand (Model.session (group0 C h _) (held0 C h _ i).toShare c.y s)).support := session_all .. ▸ e
theorem met : Met := by
  intro ρ m
  have hρ := rowed ρ m
  let h : Fin ρ.n := ⟨0, (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.n) ρ hρ.listed⟩
  refine ⟨W0 ∅ h, τ0 ∅ h, ⟨fun _ _ _ _ => rfl, fun x c m rnd s e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl⟩,
    Live.toyTable_support _ _ _ Live.Sign.M.sess_support, group0 ∅ h _, 0, held0 ∅ h _,
    ⟨fun _ => Live.image_zero.symm, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩, fun S => ?_⟩
  have s₁ i := step_real (step_offer (C := ∅) (h := h) .all i empty 0)
  have s₂ i := step_real (step_commit (C := ∅) (h := h) .all i hρ (s := ⟨update (fun _ => false) (u 0) true, fun _ => none, fun _ => none⟩)
    (f := 0) 1 (by simp))
  have s₃ (k : Store ρ (W0 ∅ h)) (e : k.committed (u 0) = some (v0 ρ)) (i) : ∃ o ∈ (fixed Live.Sign.M.hand (Model.session (group0 ∅ h _)
      (held0 ∅ h _ i).toShare (.reveal (u 0) S 0 0 [] []) k)).support, o.1.getD (0 : Seed) = 0 ∧
      (i ∈ S.1 → o.1.isSome ∧ o.2.1.revealed (u 0) = some (v0 ρ, cont S false 0)) := by
    by_cases m : i ∈ S.1
    · exact ⟨_, step_real (step_reveal .all i (f := 0) false 0 e m fun _ => rfl), rfl, fun _ => ⟨rfl, by simp⟩⟩
    · refine ⟨(none, k, []), Live.Sign.mem_ev ?_, rfl, fun q => (m q).elim⟩
      simp only [Model.session, e]; rw [if_neg fun q => m q.1]; rfl
  have s₄ (i) (k : Store ρ (W0 ∅ h)) (e : i ∈ S.1 → k.revealed (u 0) = some (v0 ρ, cont S false 0)) : ∃ o ∈ (fixed Live.Sign.M.hand
      (Model.session (group0 ∅ h _) (held0 ∅ h _ i).toShare (.sign (u 0) 0) k)).support, i ∈ S.1 → o.1 = some fun _ => some 0 := by
    by_cases m : i ∈ S.1
    · exact ⟨_, step_real (step_sign .all i hρ (f := 0) 0 (e m) fun _ _ => Live.take_zero ..), fun _ => rfl⟩
    · exact ⟨_, Live.Sign.ev_mem _ _, fun q => (m q).elim⟩
  choose o₃ a₃ b₃ c₃ using s₃ ⟨update (update (update (fun _ => false) (u 0) true) (u 0) false) (u 1) true,
    update (fun _ => none) (u 0) (v0 ρ), fun _ => none⟩ (by simp)
  choose o₄ a₄ b₄ using fun i => s₄ i (o₃ i).2.1 fun m => (c₃ i m).2
  have z (k : Fin ρ.K) : openSum ρ.t (∑ i ∈ S.1, (cellOf (Common.image (group0 ∅ h (F ρ)).A (((v0 ρ).nonce k).getD 0))).wrap) = openSum ρ.t 0 := by
    funext p; simp [openSum, v0, group0, cellOf, High.wrap]
  have key : (group0 ∅ h (F ρ)).key = 0 := by simp [Group.key, group0]
  refine ⟨_, ⟨0, hρ.pos⟩, path_iff.1 (hits_bind _ (hits_each fun i => hits_member (s₁ i)) (hits_bind _ (hits_each (v := fun _ => u 0) fun _ => rfl)
    (hits_bind _ (hits_each (v := fun _ => v0 ρ) fun i => hits_member (Live.Sign.mem_ev (ev_values hρ ..))) (hits_bind _ (hits_test fun _ _ _ => rfl)
    (hits_bind _ (hits_each fun i => hits_member (s₂ i)) (hits_bind _ (hits_test fun _ _ => rfl)
    (hits_bind o₃ (hits_each fun i => hits_member ?_)
    (hits_bind _ (hits_test fun i m => (c₃ i m).1) (hits_bind (mu false) (hits_lift (path_iff.2 (Live.Sign.mem_ev
      (Live.Sign.ev_mu _ _ (fun _ => rfl) _ false)))) (hits_bind (fun _ => some (pick0 false)) (hits_lift (path_iff.2 (Live.Sign.mem_ev ?_)))
    (hits_bind _ (hits_test ⟨⟨0, hρ.pos⟩, rfl⟩) (hits_bind o₄
    (hits_each fun i => hits_member ?_) (hits_bind _ (hits_test fun i m => by rw [b₄ i m]; rfl) rfl))))))))))))),
    fun i m => by simp only [b₄ i m]; rfl⟩
  · erw [(sum_const_zero : ∑ _ ∈ S.1, (0 : Wraps ρ) = 0)]; exact a₃ i
  · simp only [Live.Sign.ev_each, z, key]; funext _; exact ev_steer _ _ (fun _ => rfl) hρ.hidden hρ.five false
  · rw [show (fun j => (o₃ j).1.getD (0 : Seed)) = 0 from funext b₃]; exact a₄ i
theorem apart : Apart := by
  intro ρ hρ W
  refine ⟨fun ne => ?_, fun w τ r p seed i run rs e j k l s len d => ?_⟩
  · obtain ⟨j, k, l, b⟩ := (anyK (by decide) fun _ _ h => h : ∀ ρ ∈ allowed, ρ.n ≠ ρ.t + 1 → ∃ j k : Fin ρ.n, j < k ∧
      ∀ C : Finset (Fin ρ.n), #C = ρ.t - 1 → (List.finRange ρ.n).find? (· ∉ C) = some j → k ∈ C) ρ hρ ne
    refine ⟨j, k, l, List.filter_eq_nil_iff.2 fun C m => ?_⟩
    simpa using b C.1 C.2 (by simpa [dealer] using (List.mem_filter.1 m).2)
  have sure (x) : Live.Sure (Model.round x p seed i (.one run rs (e i)) (.one e)) := by
    simp only [Model.round, Model.identitySign, view]
    repeat' first
      | exact .pure _ | exact .H _ | exact .test _ | exact .need _
      | apply Live.Sure.bind | apply Live.Sure.ite | apply Live.Sure.all | apply Live.Sure.mapM | intro _
  rw [Live.fixed_of_noDraw τ (sure _), Live.fixed_of_noDraw τ (sure _)]
  refine ⟨congrArg _ ?_, ?_⟩
  · show Live.val τ _ = none
    simp only [Model.round, Live.val_bind, Live.val_H, Option.bind_some, Live.val_test, if_true, Live.val_all]
    rw [if_pos ⟨trivial, len⟩, Option.bind_some, if_neg]; · rfl
    intro a
    have := a j (Live.mem_parties j)
    rw [ite_eq_left_iff, imp_iff_not (by simp), not_not] at this
    have := this k (List.mem_filter.2 ⟨Live.mem_above.2 l, by simpa using s⟩)
    rw [if_neg d] at this; cases this
  · suffices ∃ o, Live.val τ (Model.round ⟨r, false⟩ p seed i (.one run rs (e i)) (.one e)) = some o from this.imp fun _ => congrArg _
    simp only [Model.round, Model.identitySign, Live.val_bind, Live.val_H, Option.bind_some, Live.val_test, val_viewAt, Live.val_pure, Live.val_need,
      Bool.false_eq_true, if_false]
    rw [if_pos ⟨trivial, len⟩, Option.bind_some]
    exact ⟨_, by rw [(Option.eq_some_of_isSome (w.signs ..) :)]; rfl⟩
end Rime.Witness.Honest.Meet
