import Rime.Estimates.Proof.ShownDrawStep
import Rime.Estimates.Repair.Proof.ShownPlan
open Common.Hop Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Shown.Late
open Rime.Estimates.Shown Rime.Estimates.Shown.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α : Type}
export Rime.Estimates.Shown.Late (off)
section Signer
variable {τ : Asks ρ W} {o : Option Dig} (g : Group (Gs ρ W)) (a : Share (Gs ρ W))
export Rime.Estimates.Shown.Late (quiet_parts quiet_noise)
theorem quiet_step (h : o = some (τ (.h (.estimate g.sid)))) (room x l) : Quiet τ (off o) (Masked.step g a room x l) := by
  obtain ⟨offer, values, picks, digest, flag, share⟩ := quiet_parts (τ := τ) (o := o) g a
  have H (x : Masked.Point ρ W) : Quiet τ (off o) (Masked.H x) := quiet_call rfl
  cases x with
  | offer => rw [Masked.step]; exact quiet_ite (quiet_bind offer fun _ => trivial) trivial
  | commit u salt =>
    rw [Masked.step]
    exact quiet_ite (quiet_bind (values ..) fun _ => quiet_ite (quiet_bind offer fun _ => trivial) trivial) trivial
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]
    split
    · exact quiet_ite (quiet_bind (values ..) fun _ => quiet_ite
        (quiet_bind (digest ..) fun _ => quiet_bind (H _) fun _ => trivial) trivial) trivial
    · trivial
  | sign u sd =>
    rw [Masked.step]
    split
    · refine quiet_ite (quiet_bind (quiet_each fun _ => quiet_ite (H _) trivial) fun _ => quiet_ite ?_ trivial) trivial
      refine quiet_bind (picks ..) fun _ => quiet_ite ?_ trivial
      exact quiet_bind (H _) fun _ => quiet_bind (values ..) fun _ => quiet_bind (quiet_noise h _) fun _ =>
        quiet_bind (quiet_each fun _ => quiet_elim trivial fun _ => flag ..) fun _ => trivial
    · trivial
  | answer u want =>
    rw [Masked.step]
    split
    · exact quiet_ite (quiet_bind (values ..) fun _ =>
        quiet_bind (quiet_each fun _ => quiet_elim trivial fun _ => quiet_map (share ..)) fun _ => trivial) trivial
    · trivial
end Signer

abbrev Table (ρ : Row) (W : World ρ.n) := (z : Dealt.Ora (Up ρ W)) → z.Ans
def far (o : Option Dig) : Dealt.Ora (Up ρ W) → Bool
  | .own _ (.dither l) | .pair _ _ (.dither l) => o ≠ some l | _ => false
def Fires (s : Dealt.State (Up ρ W)) : Prop := s.img.isSome ∧ s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome
variable {τ τ' : Table ρ W} {o : Option Dig} (e : ∀ z, far o z = false → τ z = τ' z)
theorem noDraw_serves (i k) (x : Ask (Gs ρ W) (Masked.Point ρ W)) : NoDraw (Dealt.serves (T := Up ρ W) i k x) := by
  cases x <;> simp only [Dealt.serves]
  case pair => split_ifs; exacts [noDraw_call _, trivial]
  all_goals exact noDraw_call _
include e
theorem fixed_serves (i k) {p : Masked.Z ρ W α} (h : Quiet (fun x => Hop.eval τ (Dealt.serves (T := Up ρ W) i k x)) (off o) p) :
    fixed τ (p.via (Dealt.serves (T := Up ρ W) i k)) = fixed τ' (p.via (Dealt.serves (T := Up ρ W) i k)) := by
  rw [fixed_via (noDraw_serves i k), fixed_via (noDraw_serves i k)]
  refine fixed_quiet (fun x hx => ?_) h
  cases x with
  | h x => exact e (.s x) rfl
  | f y => exact e (.f y) rfl
  | own u => exact e (.own i u) (by cases u <;> exact hx)
  | pair j u =>
    simp only [Dealt.serves]
    split_ifs
    · exact e (.pair _ _ u) (by cases u <;> exact hx)
    · rfl
theorem fixed_answer (C' : PieceSet (Gs ρ W)) (x : Dealt.Call (Up ρ W)) (s : Dealt.State (Up ρ W))
    (h : ∀ γ ∈ s.group, o = some (τ (.s (.estimate γ.sid))))
    (h' : ∀ gid sid vs, x = .name gid sid vs → Fires s → o = some (τ (.s (.estimate sid)))) :
    fixed τ (Dealt.answer C' x s) = fixed τ' (Dealt.answer C' x s) := by
  cases x with
  | s x => exact fixed_quiet e (quiet_map (quiet_call rfl))
  | f y => exact fixed_quiet e (quiet_map (quiet_call rfl))
  | tries => exact fixed_quiet e (quiet_ite (quiet_map (quiet_sample _)) trivial)
  | deal img => rfl
  | load i E k => rfl
  | name gid sid vs =>
    simp only [Dealt.answer]
    split
    · rename_i img hi
      split_ifs with c
      · rw [fixed_map, fixed_map, fixed_mapM fun i => ?_]
        cases s.shares i with
        | none => rfl
        | some a =>
          exact (fixed_map ..).trans (.trans (congrArg _ (fixed_serves e i a.2
            (quiet_noise (h' gid sid vs rfl ⟨by simp [hi], c⟩) i))) (fixed_map ..).symm)
      · rfl
    · rfl
  | request i l free x =>
    simp only [Dealt.answer]
    split
    · rename_i γ E k hg _
      exact (fixed_map ..).trans (.trans (congrArg _ (fixed_serves e i k (quiet_step _ _ (h γ hg) ..))) (fixed_map ..).symm)
    · rfl
theorem fixed_finish (c o' s) : fixed τ (finish c o' s) = fixed τ' (finish c o' s) := by
  refine fixed_quiet e (quiet_ite trivial (quiet_elim trivial fun γ => ?_))
  have p (k msg y) : Quiet τ (far o) (pointOf (fun y => call (Dealt.Ora.f (T := Up ρ W) y)) k msg y) := by
    unfold pointOf verify recompute digest
    repeat' first | exact quiet_pure _ | exact quiet_call rfl | refine quiet_bind ?_ fun _ => ?_ | refine quiet_elim ?_ fun _ => ?_
  exact quiet_bind (p ..) fun _ => quiet_bind (p ..) fun _ => trivial
end Rime.Estimates.Repair.Shown.Late
