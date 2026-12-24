import Rime.Estimates.Repair.Witness.Controls.Spec
import Rime.Estimates.Witness.Controls.Answer
import Rime.Proof.Oracle.Lifted.BaseKeep
noncomputable section
namespace Rime.Estimates.Repair.Control
open Rime.Estimates.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked (step)
open Shared.Games.Lifted (leaves_fixed leaves_bind leaves_any leaves_true)
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room)
export Rime.Estimates.Control (leaves_each)
theorem early : Early g a room := by
  rintro u want ⟨o, _ | ⟨k, _ | c | f⟩⟩ h
  exacts [rfl, rfl, rfl, absurd rfl (h k f)]
theorem taken : Taken g a room := by
  rintro u want ⟨o, _ | ⟨k, _ | c | f⟩⟩ h
  exacts [rfl, rfl, rfl, if_neg fun h' => h _ rfl h'.1]
theorem five : Five g a room := by
  rintro u want ⟨o, _ | ⟨k, _ | c | f⟩⟩ h
  exacts [rfl, rfl, rfl, if_neg fun h' => absurd h'.2 (by omega)]
theorem leaves_answer (u want) (s : Link ρ W) : Leaves (fun o => o.1 = none ∨ o.2.1.other = none ∧
    ∀ z, o.1 = some z → ∃ k f, s.other = some (k, .flagged f) ∧ ∀ m, f.c m = none → z m = none)
    (step g a room (.answer u want) s) := by
  obtain ⟨o, _ | ⟨k, _ | c | f⟩⟩ := s
  iterate 3 exact Or.inl rfl
  show Leaves _ (if _ then _ else _)
  split_ifs
  · refine leaves_any _ fun v => leaves_bind (leaves_each ρ.K (fun m x => f.c m = none → x = none) _ fun m => ?_)
      fun z hz => Or.inr ⟨rfl, fun z' e => ⟨k, f, rfl, Option.some.inj e ▸ hz⟩⟩
    cases e : f.c m with
    | none => exact fun _ => rfl
    | some c => exact Lifted.leaves_mono (leaves_true _) fun _ _ h => nomatch h
  · exact Or.inl rfl
theorem again : Again g a room := fun h u want u' want' s o ho y => by
  rcases leaves_fixed h (leaves_answer g a room u want s) o ho with e | ⟨e, -⟩
  · rw [e] at y; cases y
  · exact ⟨e, early g a room _ _ _ fun k f e' => by rw [e] at e'; cases e'⟩
theorem unflagged : Unflagged g a room := fun h u want s o z m ho y n => by
  rcases leaves_fixed h (leaves_answer g a room u want s) o ho with e | ⟨-, e⟩
  · rw [e] at y; cases y
  · obtain ⟨k, f, e, e'⟩ := e z y; exact e' m (n k f e)
theorem leaves_sign (u sd) (s : Link ρ W) : Leaves (fun o => ∀ fl, o.1 = some fl →
    ∃ k f, o.2.1.other = some (k, .flagged f) ∧ k.1 = u ∧ ∀ m, (f.c m).isSome ↔ fl m) (step g a room (.sign u sd) s) := by
  obtain ⟨o, _ | ⟨k, _ | c | f⟩⟩ := s
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  swap; · exact fun _ h => nomatch h
  show Leaves _ (if _ then _ else _)
  split_ifs with hu
  swap; · exact fun _ h => nomatch h
  refine leaves_any _ fun o => ?_
  show Leaves _ (if _ then _ else _)
  split_ifs
  swap; · exact fun _ h => nomatch h
  refine leaves_any _ fun p => ?_
  show Leaves _ (if _ then _ else _)
  split_ifs
  swap; · exact fun _ h => nomatch h
  refine leaves_any _ fun X => leaves_any _ fun v => leaves_any _ fun N =>
    leaves_bind (leaves_each ρ.K (fun m b => b = true → (p m).isSome) _ fun m => ?_) fun fl hfl => ?_
  · cases p m with
    | none => exact fun h => nomatch h
    | some x => exact Lifted.leaves_mono (leaves_true _) fun _ _ _ => rfl
  · rintro fl' ⟨⟩
    refine ⟨k, _, rfl, hu, fun m => ?_⟩
    have := hfl m
    cases e : p m <;> cases e' : fl m <;> simp_all [Option.filter]
theorem unsent : Unsent g a room := fun h h' u sd u' want s o o' fl z m ho e n ho' e' => by
  obtain ⟨k, f, s', -, c⟩ := leaves_fixed h (leaves_sign g a room u sd s) o ho fl e
  exact unflagged g a room h' u' want _ o' z m ho' e' fun k' f' x => by rw [s'] at x; cases x; simpa [n] using c m
theorem four : Four g a room := fun h h' u sd want s o o' fl ho e n ho' => by
  obtain ⟨k, f, s', hu, c⟩ := leaves_fixed h (leaves_sign g a room u sd s) o ho fl e
  obtain ⟨r, ⟨o₁, o₂⟩, t⟩ := o
  obtain rfl : o₂ = _ := s'
  refine leaves_fixed (P := fun o' => ∃ z, o'.1 = some z ∧ ∀ m, (z m).isSome ↔ want m ∧ fl m) h' ?_ o' ho'
  show Leaves _ (if _ then _ else _)
  rw [if_pos ⟨hu, n⟩]
  refine leaves_any _ fun v => leaves_bind (leaves_each ρ.K (fun m x => x.isSome ↔ want m ∧ fl m) _ fun m => ?_)
    fun z hz => ⟨z, rfl, hz⟩
  rw [← c m]
  cases f.c m <;> cases want m
  iterate 3 exact ⟨fun h => (nomatch h), fun h => by simp at h⟩
  exact Lifted.leaves_map _ fun _ => by simp
theorem answers (ρ : Row) (W : World ρ.n) (g a room) : Early (W := W) g a room ∧ Again (W := W) g a room ∧
    Five (W := W) g a room ∧ Unflagged (W := W) g a room ∧ Unsent (W := W) g a room ∧ Four (W := W) g a room ∧
    Taken (W := W) g a room :=
  ⟨early g a room, again g a room, five g a room, unflagged g a room, unsent g a room, four g a room,
    taken g a room⟩
end Rime.Estimates.Repair.Control
