import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.LocalBase
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof

theorem onHost_out (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) : (l.onHost is make).2.out = l.out := by
  unfold Line.onHost
  split_ifs
  · rfl
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · simp only
      rcases l.host with _ | h <;> rfl
    · simp only
      split_ifs <;> rfl

theorem trade_ok_out (l l' : Line) (m : Option Bytes) (r : Got) (h : l.trade m = (some r, l')) : l'.out = l.out := by
  unfold Line.trade at h
  split_ifs at h
  · simp at h
  · rcases hp : l.past with _ | ⟨a, rest⟩ <;> rw [hp] at h
    · simp at h
    · cases a <;> simp at h
      obtain ⟨-, rfl⟩ := h
      rfl

theorem leave_out (l : Line) (m : Option Bytes) : (l.leave m).out = l.out := by
  unfold Line.leave; split_ifs <;> rfl

theorem exec_ok_out (X : Tables) {α : Type} (p : Prog Query Query.Ans α) :
    ∀ (l : Line) {a : α} {l' : Line}, exec X p l = (.ok a, l') → l'.out = l.out := by
  induction p with
  | ret a => intro l a' l' h; simp only [exec, Prod.mk.injEq] at h; rw [← h.2]
  | draw p k ih => intro l a l' h; exact ih _ l h
  | ask q k ih =>
    intro l a l' h
    cases q with
    | fn f => exact ih _ l h
    | ora z => exact ih _ l h
    | trade m =>
      simp only [exec] at h
      rcases ht : l.trade m with ⟨_ | r, l1⟩ <;> rw [ht] at h
      · simp at h
      · exact (ih r l1 h).trans (trade_ok_out l l1 m r ht)
    | leave m => exact (ih () _ h).trans (leave_out l m)
    | fresh pu =>
      simp only [exec] at h
      rcases hf : l.fresh pu with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.out = l.out := by rw [show l1 = (l.fresh pu).2 by rw [hf]]; exact onHost_out _ _ _
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact (ih _ _ h).trans e
      · simp at h
    | lacks d =>
      simp only [exec] at h
      rcases hf : l.lacks d with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.out = l.out := by rw [show l1 = (l.lacks d).2 by rw [hf]]; exact onHost_out _ _ _
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact (ih _ _ h).trans e
      · simp at h
    | create d y =>
      simp only [exec] at h
      rcases hf : l.create d y with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.out = l.out := by rw [show l1 = (l.create d y).2 by rw [hf]]; exact onHost_out _ _ _
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact (ih _ _ h).trans e
      · simp at h
    | filled em =>
      simp only [exec] at h
      rcases hf : l.filled em with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.out = l.out := by rw [show l1 = (l.filled em).2 by rw [hf]]; exact onHost_out _ _ _
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact (ih _ _ h).trans e
      · simp at h
    | dec ct =>
      simp only [exec] at h
      rcases hf : l.dec X ct with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.out = l.out := by rw [show l1 = (l.dec X ct).2 by rw [hf]]; exact onHost_out _ _ _
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact (ih _ _ h).trans e
      · simp at h
    | spent => simp [exec] at h

theorem meets_out {T L β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c : Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line} (h : Meets X line kind c p l R) :
    Meets X line kind c p l (fun t L v => R t L v ∧ (line L).out = l.out) := by
  unfold Meets at h ⊢
  intro hg
  have h := h hg
  rcases he : exec X p.run l with ⟨(e | b) | _ | _, l'⟩ <;> rw [he] at h
  · exact h
  · obtain ⟨t, L', hc, hl', hR⟩ := h
    exact ⟨t, L', hc, hl', hR, by rw [hl']; exact exec_ok_out X p.run l he⟩
  · exact h
  · trivial

theorem onHost_host (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) (h : l.host.isSome) :
    (l.onHost is make).2.host.isSome := by
  unfold Line.onHost
  split_ifs
  · exact h
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · rcases hh : l.host with _ | h'
      · simp [hh] at h
      · simp
    · simp only
      split_ifs <;> exact h

theorem trade_ok_host (l l' : Line) (m : Option Bytes) (r : Got) (h : l.trade m = (some r, l')) : l'.host = l.host := by
  unfold Line.trade at h
  split_ifs at h
  · simp at h
  · rcases hp : l.past with _ | ⟨a, rest⟩ <;> rw [hp] at h
    · simp at h
    · cases a <;> simp at h
      obtain ⟨-, rfl⟩ := h
      rfl

theorem exec_ok_host (X : Tables) {α : Type} (p : Prog Query Query.Ans α) :
    ∀ (l : Line) {a : α} {l' : Line}, l.host.isSome → exec X p l = (.ok a, l') → l'.host.isSome := by
  induction p with
  | ret a => intro l a' l' hh h; simp only [exec, Prod.mk.injEq] at h; rw [← h.2]; exact hh
  | draw p k ih => intro l a l' hh h; exact ih _ l hh h
  | ask q k ih =>
    intro l a l' hh h
    cases q with
    | fn f => exact ih _ l hh h
    | ora z => exact ih _ l hh h
    | trade m =>
      simp only [exec] at h
      rcases ht : l.trade m with ⟨_ | r, l1⟩ <;> rw [ht] at h
      · simp at h
      · exact ih r l1 (by rw [trade_ok_host l l1 m r ht]; exact hh) h
    | leave m => exact ih () _ (by unfold Line.leave; split_ifs <;> exact hh) h
    | fresh pu =>
      simp only [exec] at h
      rcases hf : l.fresh pu with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.host.isSome := by rw [show l1 = (l.fresh pu).2 by rw [hf]]; exact onHost_host _ _ _ hh
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact ih _ _ e h
      · simp at h
    | lacks d =>
      simp only [exec] at h
      rcases hf : l.lacks d with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.host.isSome := by rw [show l1 = (l.lacks d).2 by rw [hf]]; exact onHost_host _ _ _ hh
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact ih _ _ e h
      · simp at h
    | create d y =>
      simp only [exec] at h
      rcases hf : l.create d y with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.host.isSome := by rw [show l1 = (l.create d y).2 by rw [hf]]; exact onHost_host _ _ _ hh
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact ih _ _ e h
      · simp at h
    | filled em =>
      simp only [exec] at h
      rcases hf : l.filled em with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.host.isSome := by rw [show l1 = (l.filled em).2 by rw [hf]]; exact onHost_host _ _ _ hh
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact ih _ _ e h
      · simp at h
    | dec ct =>
      simp only [exec] at h
      rcases hf : l.dec X ct with ⟨ans, l1⟩
      rw [hf] at h
      have e : l1.host.isSome := by rw [show l1 = (l.dec X ct).2 by rw [hf]]; exact onHost_host _ _ _ hh
      split at h
      · rename_i heq; simp only [Prod.mk.injEq] at heq; obtain ⟨-, rfl⟩ := heq; exact ih _ _ e h
      · simp at h
    | spent => simp [exec] at h

theorem meets_host {T L β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c : Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line} (hh : l.host.isSome) (h : Meets X line kind c p l R) :
    Meets X line kind c p l (fun t L v => R t L v ∧ (line L).host.isSome) := by
  unfold Meets at h ⊢
  intro hg
  have h := h hg
  rcases he : exec X p.run l with ⟨(e | b) | _ | _, l'⟩ <;> rw [he] at h
  · exact h
  · obtain ⟨t, L', hc, hl', hR⟩ := h
    exact ⟨t, L', hc, hl', hR, by rw [hl']; exact exec_ok_host X p.run l hh he⟩
  · exact h
  · trivial
end Refine.MoulinMajorityFull
