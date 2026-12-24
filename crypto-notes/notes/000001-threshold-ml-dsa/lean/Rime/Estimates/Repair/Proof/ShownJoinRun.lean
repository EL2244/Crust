import Rime.Estimates.Proof.ShownJoinRun
import Rime.Estimates.Repair.Proof.ShownPlan
import Rime.Estimates.Repair.Proof.Via
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
export Rime.Estimates.Shown (fixed_via Table)
abbrev Upper (ρ : Row) (W : World ρ.n) := Dealt.State (Up ρ W)
export Rime.Estimates.Shown (Lower)
variable (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (X : Draw ρ)
export Rime.Estimates.Shown (bottom)
def tab (z : Dealt.Ora (Up ρ W)) : z.Ans := Hop.eval g (route X z)
theorem noDraw_route (z : Dealt.Ora (Up ρ W)) : NoDraw (route X z) := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> exact noDraw_call _
  · exact noDraw_call _
  all_goals cases u <;> first | exact noDraw_call _ | exact noDraw_pure _
theorem fixed_route (p : Prog (Dealt.Ora (Up ρ W)) Dealt.Ora.Ans α) : fixed g (p.via (route X)) = fixed (tab g X) p :=
  fixed_via (noDraw_route X) p
export Rime.Estimates.Shown (fixed_second)

export Rime.Estimates.Shown (run)
variable {C' g X} {t : Lower ρ W}
export Rime.Estimates.Shown (run_pure run_bind run_map run_sample run_side run_below run_hash)
theorem run_ans (x : Masked.Point ρ W) : run C' g (ans (.s x)) t = .pure (tab g X (.s x), t) := by
  cases x <;> first | exact run_below (.s _) | rfl
theorem avg_nest (x : Dealt.Call (Up ρ W)) (u : Above ρ W) (F : _ → ℝ≥0∞) :
    avg (fixed g (Law.nest (host C') (Hop.under (fun _ => Dig) (Rest.Dealt.answer C')) x (u, t))) F =
      avg (run C' g (host C' x u) t) fun r => F (r.1.1, r.1.2, r.2) := (congrArg (avg · F) (fixed_map g _ _)).trans (Hyb.avg_map ..)
export Rime.Estimates.Shown (noDraw_reply)

variable (g X) (i : Fin ρ.n) (k : Fin ρ.n → Key)
def asks : Asks ρ W := fun x => Hop.eval (tab g X) (Dealt.serves (T := Up ρ W) i k x)
export Rime.Estimates.Shown (asks')
theorem fixed_serves (p : Masked.Z ρ W α) : fixed (tab g X) (p.via (Dealt.serves (T := Up ρ W) i k)) = fixed (asks g X i k) p := by
  refine fixed_via (fun x => ?_) p
  cases x <;> first | exact noDraw_call _ | (simp only [Dealt.serves]; split_ifs; exacts [noDraw_call _, noDraw_pure _])
export Rime.Estimates.Shown (fixed_serves')
theorem agree : Agree (asks g X i k) (asks' g i k) := by
  refine ⟨fun x => by cases x <;> rfl, fun _ => rfl, fun u h => by cases u <;> first | rfl | exact (h rfl).elim, fun j u h => ?_⟩
  simp only [asks, asks', Dealt.serves, Rest.Dealt.serves]
  split_ifs
  · cases u <;> first | rfl | exact (h rfl).elim
  · rfl
theorem eval_noise (gid : Dig) : Hop.eval (asks g X i k) (noise (.estimate gid) id i) = strings (W := W) X (g (.inl gid)) i k := by
  funext j
  simp only [noise, eval_bind, eval_each, eval_call, strings]
  split_ifs with a b
  · rfl
  · simp only [eval_call, asks, Dealt.serves]; rw [if_neg fun h => h.2.2 b]; rfl
  · simp only [eval_call, asks, Dealt.serves]; rw [if_pos ⟨trivial, a, b⟩]; rfl
theorem verdict_eq (c pk l ctx M a b) : fixed (tab g X) (verdict (Up ρ W) c (fun y => call (Dealt.Ora.f y)) pk l ctx M a b) =
    fixed (bottom g) (Rest.verdict (Low ρ W) c (fun y => call (Rest.Dealt.Ora.f y)) pk l ctx M a b) := by
  have e {Q : Type} {R : Q → Type} (f : Bytes → Prog Q R Out) :
      Rest.verdict (Low ρ W) c f pk l ctx M a b = verdict (Up ρ W) c f pk l ctx M a b := by cases c <;> rfl
  refine (congrArg _ (Sess.verdict_via ..)).trans (.trans ?_ (congrArg _ ((e _).trans (Sess.verdict_via ..))).symm)
  refine (fixed_via (fun _ => noDraw_call _) _).trans (Eq.symm ((fixed_via (fun _ => noDraw_call _) _).trans ?_))
  rfl
end Rime.Estimates.Repair.Shown
