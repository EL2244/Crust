import Ml87.Nilas.Proof.Steps.EarlySteps
import Ml87.Nilas.Proof.Numbered
-- A copy of `Nilas.Proof.Steps.Early` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The proof of `ToEarly` -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Plan.Early
open scoped ENNReal
namespace Early
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

theorem seq_congr {Q α β : Type} {R : Q → Type} {X : α → Prop} {p : Prog Q R α} (h : Leaves X p) {f f' : α → Prog Q R β}
    (e : ∀ a, X a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
/-- With at most `U` Offers, at most `U` runs are made, so the two events agree. -/
theorem among_eq {n qS w : ℕ} {𝒜 : Adversary P I} (hA : Moves P I 𝒜 qS U w) :
    run P I n 𝒜 >>= passesIf P I (honestApart P I) = run P I n 𝒜 >>= passesIf P I (among P I U (Finset.range U)) := by
  have l : Leaves (fun x : (Rho × Mat) × Output I × State P I => Numbered x.2.2 ∧ x.2.2.next ≤ U) (run P I n 𝒜) :=
    leaves_seq _ fun a => leaves_seq _ fun keys => Hop.leaves_bind
      (via_leaves _ _ (serve_leaves a _ U _ ((hA _).2.1) fun ℓ h => by simp at h)) fun r hr => ⟨hr.1, by simpa using hr.2⟩
  refine seq_congr l fun x hx => ?_
  have e (v) : (∃ ℓ, WinningRun x.1 x.2.1 x.2.2 v ℓ) =
      (x.2.2.next ≤ U ∧ ∃ ℓ ∈ Finset.range U, WinningRun x.1 x.2.1 x.2.2 v ℓ) := by
    refine propext ⟨fun ⟨ℓ, h⟩ => ⟨hx.2, ℓ, ?_, h⟩, fun ⟨_, ℓ, _, h⟩ => ⟨ℓ, h⟩⟩
    obtain ⟨p, -, r, hr, -⟩ := h
    exact Finset.mem_range.2 ((hx.1 ℓ (by simp [hr])).trans_le hx.2)
  unfold passesIf honestApart among
  simp only [e]
/-- Once more than `U` runs are made, the event fails. -/
theorem verdict_over {s : Held P I} (h : U < s.2.next) (runs) (out : Output I) : Leaves (· = false) (verdict P I U runs out s) := by
  refine Hop.leaves_bind (P := fun p => ¬ p) ?_ fun p hp => decide_eq_false hp
  refine leaves_seq _ fun _ => leaves_seq _ fun v => leaves_seq _ fun _ =>
    Hop.leaves_bind (P := fun p => ¬ p) (leaves_seq _ fun _ => ?_) fun e he w => he w.2.2
  exact fun c => absurd c.2.2.1 (not_le.2 h)
end Early
open Early

theorem toEarly : ToEarly := by
  intro P I n qS U w qI 𝒜 giv
  have l : (real P I).prob (run P I n 𝒜 >>= passesIf P I (among P I U (Finset.range U))) =
      (Game.on Point.law (first P I n) (Plan.step P I) (verdict P I U (Finset.range U))).chance 𝒜 := by
    rw [chance_on]
    refine congrArg ENNReal.toReal ?_
    show lazy Point.law (Prog.via call (run P I n 𝒜 >>= passesIf P I (among P I U (Finset.range U)))) (fun _ => none) True = _
    rw [via_self, ← lazy_decide, map_eq_bind, LawfulMonad.bind_assoc, run_play]; rfl
  rw [among_eq giv.2, l, ← on_via (relabel P I) keep]
  refine le_trans ?_ (comp_on (toBox P I U n (Finset.range U)) _ _ _ _ 𝒜).ge
  refine on_le_until (V := Both P I) (bothLaw P I) (fun s : Held P I => s.2.Good ∧ U < s.2.next)
    (fun _ s (t : Held P I × Box P U) => s.2.Good ∧ ∃ C, Steps.Early.Inv C s.2 t.2 ∧ t.1 = (s.1, veil C s.2)) (fun g F F' h => ?_) (fun g x s b y hy => ?_)
    (fun g a s b => ?_) (fun g x s t F F' r nb z h => ?_) (fun g a s t r _ => ?_) 𝒜
  · rw [fixed_relabel]
    refine le_trans ?_ (le_of_eq (congrArg (avg · F') ((fixed_map g _ _).trans (congrArg _ (Steps.Early.boxed_code g _ _))).symm))
    refine le_trans ?_ ((Hop.avg_map ..).trans (Hop.avg_map ..)).ge
    refine avg_le_avg fun y hy => ?_
    obtain ⟨keys, e⟩ := fixed_leaves _ (first_start n) y hy
    refine h y.1 y.2 _ ⟨?_, ∅, ?_, Prod.ext rfl ?_⟩ <;> rw [e]
    · exact fun _ _ n => by cases n
    · exact ⟨fun _ n => n.elim, fun _ n => (nomatch n), fun _ _ n => nomatch n⟩
    · exact congrArg (fun rs => State.mk keys [] rs 0 []) (funext fun ℓ => by simp [veilRuns])
  · rw [fixed_relabel] at hy
    obtain ⟨later, good⟩ := (fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 b.1
    exact ⟨good, b.2.trans_le later.next⟩
  · rw [fixed_relabel, PMF.apply_eq_zero_iff]
    exact fun m => by cases fixed_leaves _ (verdict_over b.2 _ a) true m
  · obtain ⟨s', e⟩ := t
    obtain ⟨good, C, inv, rfl⟩ := r
    rw [fixed_relabel]
    refine le_trans (avg_le_avg (F' := fun y => if y.2.2.Good then F y else 0) fun y hy => ?_)
      ((along g good (not_lt.1 fun c => nb ⟨good, c⟩) inv x _ (fun r => F' (r.1.1, r.1.2, r.2)) (fun r s' c => ?_)
        fun r s' e' C' i => ?_).trans (le_of_eq ((congrArg (avg · F') (fixed_map g _ _)).trans (Hop.avg_map ..)).symm))
    · rw [if_pos ((fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 good).2]
    · split_ifs with k
      · exact z r s' ⟨k, c⟩
      · rfl
    · dsimp only
      split_ifs with k
      · exact h r s' _ ⟨k, C', i, rfl⟩
      · exact zero_le
  · obtain ⟨s', e⟩ := t
    obtain ⟨-, C, -, rfl⟩ := r
    rw [fixed_relabel, ← verdict_veil (C := C)]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    refine Eq.symm ((fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (Steps.Early.boxed_code g _ e)).trans ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _)
    cases b <;> simp <;> rfl
end Nilas.Steps
