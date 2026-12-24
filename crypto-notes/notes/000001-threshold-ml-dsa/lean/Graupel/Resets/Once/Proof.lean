import Graupel.Resets.Once.Statement
import Common.Hops.Proof.On
import Graupel.Resets.Witness.Run
/-! # Graupel on a chosen source, with no repeat: proofs -/
noncomputable section
namespace Graupel.Resets.Once
open Classical Finset Function Common
open Graupel.Resets.Copy (gameWith Capped)
variable {E : Evaluator}

theorem budget_of_apart {w : World E} (h : OneStart w) (C : Finset Party) : w.Budget C := fun _ _ ⟨⟨i, hi⟩, all⟩ =>
  let ⟨s, k⟩ := all i hi
  ⟨i, hi, s, k, fun p m p' m' e e' => .inl <| by
    rw [List.inj_on_of_nodup_map h m m' (e.trans e'.symm)]⟩
theorem apart_of_counted {count : Seed → ℕ} {w : World E} (h : Numbered count w) : OneStart w := by
  unfold OneStart List.Nodup; rw [List.pairwise_map]
  exact List.Pairwise.imp (fun u e => u (by rw [e]) (by rw [e])) h
theorem fixed_verdict {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {u v : α → Bool} (h : ∀ a, u a → v a) (p : Prog Q R α) :
    fixed g (u <$> p) true ≤ fixed g (v <$> p) true := by
  induction p with
  | ret a =>
    show (PMF.pure (u a) : PMF Bool) true ≤ (PMF.pure (v a) : PMF Bool) true
    cases e : u a
    · simp
    · rw [h a e]
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _
  | ask x k ih => exact ih _
theorem under_le {keep : World E → Prop} (C : Finset Party) (h : ∀ w, keep w → w.Budget C) (F : Primitives E) (T N k A) :
    forgeUnder keep F T N C k A ≤ forge F T N C k A := by
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> exact Finite.to_countable
  unfold forgeUnder forge gameWith game
  refine Hop.on_le _ (fun _ s t => s = t) ?_ ?_ ?_ A
  · exact fun g F F' le => ENNReal.tsum_le_tsum fun y => mul_le_mul_right (le y.1 y.2 y.2 rfl) _
  · rintro g x s _ F F' rfl le
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (le y.1 y.2 y.2 rfl) _
  · rintro g a s _ rfl
    refine fixed_verdict g (fun ok u => ?_) _
    simp only [decide_eq_true_eq] at u ⊢
    exact ⟨u.1, u.2.1, h _ u.2.2.1, u.2.2.2⟩
theorem bound_under (main : Unforgeable) {keep : (E : Evaluator) → World E → Prop} (h : ∀ E w, keep E w → OneStart w) :
    BoundUnder keep := fun E F T N C ε A qH M k a b c d e f =>
  (under_le C (fun w u => budget_of_apart (h E w u) C) F T N k A).trans (main E F T N C ε A qH M k a b c d e f)
theorem reach : RulesReach := fun E w count => by
  refine ⟨fun p m => ?_, fun p h lt => ?_⟩
  · have one : ¬ OneStart { w with procs := w.procs ++ [p] } := fun u => by
      simp only [OneStart, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at u
      exact u.2.2 _ (List.mem_map_of_mem m) _ (List.mem_singleton_self _) rfl
    exact ⟨one, fun u => one (apart_of_counted u)⟩
  · have one : Numbered count { w with procs := w.procs ++ [p] } := by
      simp only [Numbered, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, true_and]
      exact ⟨h, fun a m b e _ => e ▸ (lt a m).ne⟩
    exact ⟨one, apart_of_counted one⟩
open Graupel.Control (sure_map forged_accepted) in
theorem won_under {keep : World E → Prop} (h : ∀ t d, keep ⟨t, d, []⟩) (F : Primitives E) (T N C msg k) :
    forgeUnder keep F T N C k (fun y => Control.breaker y.1.pk msg) = 1 :=
  Control.chance_sure (b := true) fun _ D _ o => (Control.plays_breaker (T := T) (N := N) ..).mono (by
    rintro _ rfl
    have u := Control.unsigned (F := F) (C := C) (w := ⟨D.table, D.state _ T N, []⟩) (k := k) (msg := msg)
      fun _ m => (List.not_mem_nil m).elim
    exact sure_map.2 ((forged_accepted (T := T) (N := N) o).mono fun a (v : a) => by
      simp [u, v, h, Capped, World.blocks, World.attempts]))
theorem won : GoalReached := fun _ F T N C msg _ k =>
  ⟨won_under (fun _ _ => List.nodup_nil) F T N C msg k, won_under (fun _ _ => List.Pairwise.nil) F T N C msg k⟩
end Graupel.Resets.Once
