import Rime.Estimates.Proof.HashBytes.CleanRare
import Rime.Estimates.Repair.Proof.Recorded.Spec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α β : Type}
export Rime.Estimates.Whole (spends_left leaves_of leaves_fmap leaves_through leaves_if leaves_after)
def Yields (P : α → Prop) (p : Y T α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) p.run
theorem yields_then {P : β → Prop} {p : Y T α} {f : α → Y T β} (h : ∀ a, Yields P (f a)) : Yields P (p >>= f) :=
  leaves_bind (leaves_true p.run) fun | some a, _ => h a | none, _ => fun _ e => nomatch e
theorem yields_pure {P : α → Prop} {a : α} (h : P a) : Yields (T := T) P (pure a) := fun _ e => Option.some.inj e ▸ h
theorem yields_lift {P : β → Prop} {p : X T α} {f : α → β} (h : ∀ a, P (f a)) : Yields P (OptionT.lift (f <$> p)) :=
  leaves_fmap (leaves_map p h) fun _ k _ e => Option.some.inj e ▸ k
def Keeps (s t : State T) : Prop := s.signers ⊆ t.signers ∧ t.log = s.log
variable [Caps]
theorem answer_keeps (x : Call T) (s : State T) (h : ∀ n l y, x ≠ .request n l y) :
    Leaves (fun r => Keeps s r.2) (answer x s) := by
  have k : Keeps s s := ⟨List.Subset.refl _, rfl⟩
  have out {γ : Type} {p : Y T (γ × State T)} (d : γ) (u : Yields (fun r => Keeps s r.2) p) :
      Leaves (fun r => Keeps s r.2) ((·.getD (d, s)) <$> p.run) :=
    leaves_fmap u fun | some a, e => e a rfl | none, _ => k
  cases x with
  | request n l y => exact absurd rfl (h n l y)
  | publish n r q =>
    rw [Repair.answer.eq_def]; dsimp only
    refine leaves_fmap (A := fun o => ∀ a ∈ o, Keeps s a.2) ?_ fun | some a, e => e a rfl | none, _ => k
    exact yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_pure k
  | take n r q l =>
    rw [Repair.answer.eq_def]; dsimp only
    refine out _ (yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ =>
      yields_then fun _ => yields_then fun _ => yields_then fun _ => ?_)
    split
    · exact yields_lift fun _ => k
    · exact yields_pure k
  | reload n r q b =>
    rw [Repair.answer.eq_def]; dsimp only
    exact out _ (yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_lift fun _ => ⟨List.subset_append_left .., rfl⟩)
  | _ =>
    rw [Repair.answer.eq_def]; dsimp only
    repeat' first
      | exact k | exact leaves_map _ fun _ => k | exact leaves_after fun _ => leaves_map _ fun _ => k
      | exact leaves_after fun _ => leaves_map _ fun _ => ⟨List.subset_append_left .., rfl⟩ | apply leaves_if | split
end Rime.Estimates.Repair.Whole
