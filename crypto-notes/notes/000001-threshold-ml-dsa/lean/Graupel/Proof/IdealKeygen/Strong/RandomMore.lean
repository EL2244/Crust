import Graupel.Proof.IdealKeygen.Strong.Random
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: answered attempts and the solver's calls, with random functions -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Functions
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark sided costs_map costs_serve costs_call)
open Graupel.Solver (Counted)
open Graupel.Tamper.Strong (Course sifting)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ)
theorem pays_shape {d e : ℕ} : Pays (shape F T N C fun _ _ _ => pure false) (fun _ => e) d
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) fun _ => 0) (d * 3) 0 := by
  unfold shape
  have p : Pays (Tamper.late (Graupel.Release.recorded (Tamper.keeping F T N C (Graupel.toPrf F T N .opened C).ν (fun z => call (Sum.inr z)) ()
      (Graupel.toPrf F T N .opened C).host (Graupel.toPrf F T N .opened C).last) []
      (fun x s r l => Tamper.Release.entries F T N Tamper.Release.Opens s.1 s.2.1 x r.1 ++ l) fun (_ : Forgery types) _ _ => pure false) Move.isOracle (Tamper.refusal F T N) false
      fun (d : Tamper.Change) s => pure (decide (Tamper.Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, ()), s.2)) (fun _ => e) d
      (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) (d * 3) 0 := by
    refine Tamper.pays_late ⟨fun i => ?_, fun x s => ?_, fun f s => trivial⟩ fun _ _ => trivial
    · exact costs_map (Tamper.pays_keeping F T N C (fun z => Whole.costs_call (Sum.inr z) le_rfl) i)
    · exact costs_map (costs_map ((Graupel.pays_toPrf F T N .opened C).host x s.1.2))
  refine pays_drawn p (fun i => costs_map (p.first i)) ?_
  exact fun _ _ _ _ _ => trivial
theorem costs_functions {d : ℕ} (y U) : Whole.Costs (fun _ => d) (functions y U) (sided (fun _ => 0) d y) := by
  rcases y with c | z
  · simp only [functions, keeps]; split; exacts [trivial, fun _ _ => trivial]
  · exact costs_map (costs_call _ le_rfl)
theorem costs_random {d : ℕ} (x s) : Whole.Costs (fun _ => d) ((randomly F T N C).answer x s)
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * 0) fun _ => 0) (fun _ => 0) x) := by
  have h := (pays_shape F T N C (d := d) (e := 0)).host x s.1
  have e := host_shape F T N C (fun _ _ _ => pure false) x s.1
  exact costs_map (costs_serve costs_functions (e ▸ h) _)
attribute [local irreducible] Layer.Own in
theorem counted {A : Lister F T N} {M : ℕ} (sends : Sends (isOracle F T N) A M) :
    Counted ((sifting E (Strong.hash F T N) n).comp ((randomly F T N C).toMsis C n)) (isOracle F T N) (fun _ => false) A 1 (2 ^ 14 * (M + 2) + 11 * n) := by
  have prof : ((randomly F T N C).toMsis C n).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := by
    refine Tamper.Strong.Front.profile_course C n _ ?_
    rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
    exact ⟨z, id, answer_oracle F T N C z s⟩
  exact ⟨⟨_, Pass.profile_comp (Tamper.Strong.Front.profile_sifting n) prof, rfl⟩,
    ((Tamper.Strong.Front.pays_sifting n (single F T N)).comp
      (Tamper.Strong.Front.pays_raise (Tamper.Strong.Front.pays_course C n _ (costs_random F T N C (d := 1))) (u := byMark (isOracle F T N) 1 (2 ^ 14))
        (by rintro (((_ | _ | _ | _) | _) | _) <;> simp [byMark, Move.isOracle]))).own (k := 2 ^ 14) sends
        (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
section
open Common (avg avg_pure lazy_map)
open Graupel.Proof.Text (map_twice map_then then_map lazy_of_fixed)
open Graupel.Release.Marks (Mark pointGoal)
open Graupel.Tamper.Release (Opens)
attribute [local irreducible] Tamper.Short
theorem through {β' : Type} {P : β' → Prop} (p : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) β') (hp : Leaves P p) (U) :
    Leaves (fun r => P r.1) (p.serve functions U) := by
  induction p generalizing U with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) U
  | ask y k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem grows (x s) : Leaves (fun r => (randomly F T N C).record r.2 ⊆ answers F T N C s x r.1 ++ (randomly F T N C).record s)
    ((randomly F T N C).answer x s) := by
  have host : Leaves (fun r => r.2.2.2.2 ⊆ answers F T N C s x r.1 ++ s.1.2.2.2) ((toPrf F T N C).host x s.1) := by
    obtain ⟨⟨u, b, ⟨κ, w, _⟩, l⟩, U⟩ := s
    rcases x with (x | d) | c
    · refine leaves_ite' (Text.leaves_then (P := fun r : _ × (Tamper.Strong.toPrf F T N C).σ =>
          r.2.2.2 ⊆ Tamper.Release.entries F T N Tamper.Release.Answered κ w x r.1 ++ l)
        (leaves_ite' ?_ (List.subset_append_right _ _)) fun _ => id) (List.subset_append_right _ _)
      refine Text.leaves_then (P := fun r : _ × (Keys × Config (scheme F T N) × Unit) × List _ => r.2.2 ⊆ Tamper.Release.entries F T N Tamper.Release.Answered κ w x r.1 ++ l)
        (leaves_map _ fun r => ?_) fun _ => id
      exact List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (IdealKeygen.entries_sub F T N Opens _ _ _ _ m),
        List.subset_append_right _ _⟩
    · exact leaves_ite' (Text.leaves_then (P := fun r : _ × (Tamper.Strong.toPrf F T N C).σ => r.2.2.2 ⊆ l)
        (leaves_ite' (List.Subset.refl _) (List.Subset.refl _)) fun _ => id) (List.Subset.refl _)
    · cases u
      exacts [List.Subset.refl _, fun _ => List.Subset.refl _]
  exact Text.leaves_then (through _ host s.2) fun _ => id
theorem succ_eq {Q α : Type} {R : Q → Type} (G : Course F T N R) (win : List Mark → Goal (scheme F T N) α) (A) :
    G.success C win A = (lazy Oracle.dist (Hop.play (G.start <$> Tamper.opening F T N C) G.answer
      (fun a s => (fun b : Prop => decide (G.passed s ∧ b)) <$> win (Tamper.Strong.blank (G.record s)) a (G.config s)) A) (fun _ => none) true).toReal := by
  unfold Tamper.Strong.Course.success Env.Pr
  rw [Out.law_random, ← Hops.Core.map_decide, ← lazy_map]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
  simp only [Hop.play, then_map, map_then, map_twice]
  exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr)
theorem answered_le (A : Lister F T N) :
    (answeredly F T N C).success C (pointGoal F T N) A ≤ (randomly F T N C).success C (pointGoal F T N) A := by
  rw [succ_eq, succ_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun g => Out.play_le g
    (fun s t => s.1 = t ∧ (randomly F T N C).record t ⊆ s.2) (fun G G' le => ?_) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A)
  · rw [fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, List.Subset.refl _⟩
  · obtain ⟨s, l⟩ := s; obtain ⟨rfl, sub⟩ := e
    refine ((congrArg (avg · G) (fixed_map ..)).trans (avg_map ..)).trans_le ?_
    refine avg_le_avg fun r m => le _ _ _ ⟨rfl, List.Subset.trans (Out.leaves_fixed g (grows F T N C x s) r m) ?_⟩
    exact List.append_subset.2 ⟨List.subset_append_left _ _, List.Subset.trans sub (List.subset_append_right _ _)⟩
  · obtain ⟨s, l⟩ := s; obtain ⟨rfl, sub⟩ := e
    rw [fixed_map, fixed_map, Graupel.Release.Marks.Up.fixed_point, Graupel.Release.Marks.Up.fixed_point, PMF.pure_map, PMF.pure_map]
    exact Hops.Core.pure_le fun h => decide_eq_true ((of_decide_eq_true h).imp_right (Longer.off_of F T N g (List.map_subset _ sub)))
end
end Graupel.IdealKeygen.Strong.Functions
namespace Graupel.IdealKeygen.Strong
open Common
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem randomFromStandard : RandomFromStandard := fun x u y v E F T N C ε A qH M n tn most few e ok c => by
  have f (B) : World.rom.nma65 true B ≤ y B := v.elim (fun v => Graupel.Top.key_term v B) fun ⟨passes, pre, S, low, high, v⟩ =>
    v ▸ Graupel.Ending.toStock B passes pre S low high
  refine (random E F T N C ε A qH M n tn most few e ok c).2.trans (add_le_add_right ?_ _)
  have m := names E F T N C n A fun _ m _ => m
  have k := names E F T N C n A fun _ _ k => k
  have s : advMsis F T N C n A = World.rom.msis65 ((Solver.msis F T N C n).run A) := by rw [Solver.run_msis]; rfl
  unfold terms replaced at m k
  dsimp only at m k
  rw [s] at m k
  rw [add_left_cancel m, add_left_cancel k, Solver.run_collision]
  exact (Graupel.Top.rises (Graupel.Top.calls_nonneg _ M) e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg (Graupel.Top.generator_term u _ (Solver.generator_asks F T N C n A)) (f _)).1
theorem randomAnswered : RandomAnswered := fun _ F T N C A => Functions.answered_le F T N C A
theorem randomCounts : RandomCounts := fun _ F T N C n B q d h M caps' sends a => by
  simpa only [one_mul] using (Functions.counted F T N C n sends).row (own := 2 ^ 14 * (M + 2) + 11 * n) caps' le_rfl
    (fun x => by rw [composes]; exact Tamper.Strong.Front.asks_course C n _ _ x) a
end Graupel.IdealKeygen.Strong
