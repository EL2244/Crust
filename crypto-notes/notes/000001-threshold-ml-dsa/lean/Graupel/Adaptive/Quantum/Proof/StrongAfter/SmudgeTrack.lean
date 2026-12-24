import Graupel.Adaptive.Quantum.Proof.Strong.Smudge
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # After influenced keys: the record of the ideal signer, read from requests for sums on shares with added vectors -/
noncomputable section
namespace Graupel.Falls.Sums.Turned
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls.Sums.Marked
open Graupel.Adaptive.After (Source)
open Graupel.Adaptive.Strong (next)
open Graupel.Proof.Up (val_call)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_sample val_pure)
open Graupel.Proof.Whole (costs_map costs_add costs_call costs_drawn)
open Graupel.Release.Marks (Points)
open Graupel.Tamper (above)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {σ σ' α : Type} {g : (z : Top) → z.Ans engine} (X : Sides g σ σ') (E : Evaluator) (v : Party → RQ) (T : Table) (n : ℕ)

theorem quiet_serve (x : Call) (h1 : ∀ y, x ≠ .moment y) (h2 : ∀ τ j l y, x ≠ .lock τ j l y) (s) :
    Whole.Costs (Whole.sided loud 0) ((After.calling E v T).serve E T n x s) 0 := by
  obtain ⟨t, h⟩ := s
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z
  · exact Marked.quiet_serve E T n (.ora z) nofun nofun (t, h)
  · exact Marked.quiet_serve E T n (.more pre nb) nofun nofun (t, h)
  · exact absurd rfl (h1 x)
  · simp only [Code.serve]
    repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · simp only [Code.serve]
    repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => costs_map (costs_call _ le_rfl))
  · exact absurd rfl (h2 _ _ _ _)
  · simp only [Code.serve]
    split_ifs
    exacts [costs_map (costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)), trivial]
  · exact Marked.quiet_serve E T n (.look z) nofun nofun (t, h)
/-- One request for sums, in the layer over the signer with its record. -/
theorem track (x : Call) {t : Tries Own} (named : ∀ τ h, t.kept τ = some h → h.x.τ = τ) (h : Held) (s p F) :
    val X.K' F ((After.calling E v T).serve E T n x (t, h)) (X.e s p) =
      val X.K (fun r w => F r (X.e w (tracked g x r.1 (X.view s) (X.view w) p))) ((After.calling E v T).serve E T n x (t, h)) s := by
  have one (y G) (tr : _ → Inside → Points) (e : ∀ F : _ → Inside → Points → ℝ≥0∞, (avg (signer g true y (X.view s)) fun r =>
      F r.1 r.2 (next p (X.view s).1.1.pk.A (X.view s).2.1.1 (r.2 : Inside).2.1.1 y r.1)) =
      avg (signer g true y (X.view s)) fun r => F r.1 r.2 (tr r.1 r.2)) :
      val X.K' G (below y) (X.e s p) = val X.K (fun r w => G r (X.e w (tr r (X.view w)))) (below y) s := by
    refine ((val_call ..).trans (X.marked ..)).trans ((e fun r w q => G r (X.e (X.put s w) q)).trans
      (Eq.trans ?_ ((val_call ..).trans (X.plain ..)).symm))
    exact congrArg _ (funext fun r => congrArg (fun v => G r.1 (X.e (X.put s r.2) (tr r.1 v))) (X.view_put s r.2).symm)
  by_cases c : ∃ y, x = .moment y
  · obtain ⟨x, rfl⟩ := c
    by_cases a : ∃ α, Ready E T n x t α
    swap; · rw [no_moment _ (not_exists.1 a), val_pure, val_pure]; rfl
    obtain ⟨α, a⟩ := a
    rw [val_moment (c := After.calling E v T) X.reads.1 _ _ a, val_moment (c := After.calling E v T) X.reads.2 _ _ a]
    simp only [After.calling, val_bind, val_sample, val_pure]
    refine congrArg _ (funext fun e => congrArg _ (funext fun e' => congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))))
    refine one (.moment _) _ (fun r w => tracked g (.moment x) (some ((r.getD (0, none)).1 + Common.image T.A (y.1, y'.1))) (X.view s) w p) ?_
    exact signer_opens _ (X.view s) p
  by_cases c' : ∃ τ j l y, x = .lock τ j l y
  · obtain ⟨τ, j, l', x, rfl⟩ := c'
    by_cases a : ∃ h keys, Locks E T t τ j l' x h keys
    swap; · rw [no_lock _ (by simpa using a), val_pure, val_pure]; exact congrArg (F _ <| X.e s ·) (if_neg fun c => c.1 c.2).symm
    obtain ⟨k, keys, a⟩ := a
    obtain rfl := named τ k a.1
    rw [val_lock (c := After.calling E v T) X.reads.1 _ _ a, val_lock (c := After.calling E v T) X.reads.2 _ _ a]
    simp only [After.calling, val_bind, val_sample, val_pure]
    refine congrArg _ (funext fun e => one (.round (.lock ..)) _ (fun _ w => tracked g (.lock k.x.τ j l' x) none (X.view s) w p) ?_)
    exact signer_locks _ j l' x _ _ none (X.view s) p
  refine (X.quiet (quiet_serve E v T n x (fun y e => c ⟨y, e⟩) (fun _ _ _ _ e => c' ⟨_, _, _, _, e⟩) _) F s p).trans ?_
  cases x <;> first | rfl | exact (c ⟨_, rfl⟩).elim | exact (c' ⟨_, _, _, _, rfl⟩).elim

/-! ## The ideal signer in three stages -/
variable (S : Source) (g)
abbrev staying := (After.Strong.sign S).fix g
variable {S}
theorem staying_move (d κ) : (staying g S).host (.inl (.inr d)) (.inl (true, κ)) =
    .pure ((), .inr (true, (Tamper.shifted d (κ.k, seedOf κ.x), (.start, ()), .start), .start)) := rfl
theorem staying_choose (c κ) : (staying g S).host (.inr c) (.inl (false, κ)) =
    (S.draw c (above κ)).map fun y => (some y.1, .inl (true, After.put κ y)) := rfl
theorem staying_host (x s) : (staying g S).host (.inl (.inl x)) (.inr (true, s)) =
    ((Strong.sign.fix g).host x s).map fun r => (r.1, .inr (true, r.2)) := (congrArg _ (raise_map ..)).trans (fixed_map ..)
theorem staying_first : (staying g S).first = (fixed g (Two.Up.start engine)).map fun κ => (After.blank κ.table.toPublic, .inl (false, κ)) :=
  (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans
    (Functor.map_map ..)))).trans (fixed_map ..)
end Graupel.Falls.Sums.Turned
