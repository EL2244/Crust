import QuorumLock.Proof.Hiding.Coupling
/-! # Guessing a seed, and the sum of the bounds -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

theorem seed_run (c : Coins P) : ∀ (B : Alg (Query P) (Answer P) Bool) (Q : ℕ) (st : IdealState P) (log : List P.LockInput),
    B.Bound Query.HashCall Q → Ex (unif (P.Honest → P.Seed)) (fun seed => ind (occurs c (SeedHit seed) B st log)) ≤
      Q * (Fintype.card P.Seed : ℝ≥0∞)⁻¹
  | .ret _, Q, st, log, _ => by simp [occurs]
  | .ask q k, Q, st, log, hb => by
    by_cases ho : Query.HashCall q
    · obtain ⟨m, rfl, hk⟩ := (Alg.bound_ask.1 hb).1 ho
      have h1 : Ex (unif (P.Honest → P.Seed)) (fun seed => ind (SeedHit seed st log q)) ≤ (Fintype.card P.Seed : ℝ≥0∞)⁻¹ := by
        cases q with
        | saltHash q =>
          obtain ⟨s, sv, i, g, p⟩ := q
          by_cases hi : i ∈ P.Corrupt
          · simp [SeedHit, hi]
          · refine le_trans (Ex_mono _ fun seed => ind_mono (q := seed ⟨i, hi⟩ = sv) fun ⟨_, h⟩ => h.symm) (le_of_eq ?_)
            rw [Ex_ufun_coord (⟨i, hi⟩ : P.Honest) (fun x => ind (x = sv)), Ex_unif_hit]
        | _ => simp [SeedHit]
      simp only [occurs]
      refine (Ex_mono _ fun seed => ind_or _ _).trans ?_
      rw [Ex_add]
      refine (add_le_add h1 (seed_run c _ m _ _ (hk _))).trans (le_of_eq ?_)
      push_cast; ring
    · have hk := (Alg.bound_ask.1 hb).2 ho
      refine le_trans (Ex_mono _ fun seed => ind_mono ?_) (seed_run c _ Q (idealStep c st q).2 (logAdd q log) (hk (idealStep c st q).1))
      simp only [occurs]
      rintro (h | h)
      · cases q <;> first | exact absurd trivial ho | exact h.elim
      · exact h

theorem bound_seed : BoundSeed := fun _ B Q c hb => seed_run c B Q _ _ hb

theorem treeHiding_of (hH : BoundHit) (hS : BoundSpan) : TreeHiding := by
  intro P B Q Q' hn hg hF hQ hQ'
  have bad : (Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
      Ex (unif (P.Honest → P.Seed)) fun seed => Ex (unif (P.Input → P.Salt × P.Payload)) fun T =>
        Ex (unif (P.Label → P.Salt × P.Payload)) fun e => ind (occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init [])) ≤
      Q * (Fintype.card P.F : ℝ≥0∞)⁻¹ + Q * (Fintype.card P.Seed : ℝ≥0∞)⁻¹ + spanTerm P Q' := by
    have point : ∀ (c : Coins P) seed, ind (occurs c (AnyHit c seed) B IdealState.init []) ≤
        ind (occurs c (fun st log q => ValueHit c st log q ∨ EarlyHit c st log q) B IdealState.init []) +
          ind (occurs c (SeedHit seed) B IdealState.init []) + ind (occurs c (SpanHit c) B IdealState.init []) := by
      intro c seed
      have e : AnyHit c seed = fun st log q => ((ValueHit c st log q ∨ EarlyHit c st log q) ∨ SeedHit seed st log q) ∨ SpanHit c st log q := by
        funext st log q; unfold AnyHit; apply propext; tauto
      rw [e]
      exact (ind_occurs_or c _ _ B _ _).trans (add_le_add (ind_occurs_or c _ _ B _ _) le_rfl)
    refine (Ex_mono _ fun φ => Ex_mono _ fun H => Ex_mono _ fun seed => Ex_mono _ fun T => Ex_mono _ fun e =>
      point ⟨φ, H, T, e⟩ seed).trans ?_
    simp only [Ex_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · simp only [Ex_const]
      rw [Ex_comm]; refine Ex_le_const _ fun H => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun T => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun e => ?_
      exact hH P B Q H T e hQ
    · refine Ex_le_const _ fun φ => Ex_le_const _ fun H => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun T => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun e => ?_
      exact bound_seed P B Q _ hQ
    · simp only [Ex_const]
      refine Ex_le_const _ fun φ => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun T => ?_
      rw [Ex_comm]; refine Ex_le_const _ fun e => ?_
      exact hS P B Q' φ T e hn hg hF hQ'
  have hr : treeReal B = Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
      Ex (unif (P.Honest → P.Seed)) fun seed => Ex (unif (P.Input → P.Salt × P.Payload)) fun T =>
        ind (runWith (World.step ⟨φ, H, T, seed⟩) B {} = true) :=
    Ex_congr _ fun φ => Ex_congr _ fun H => Ex_comm _ _ _
  have hi : treeIdeal B = Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
      Ex (unif (P.Honest → P.Seed)) fun _ => Ex (unif (P.Input → P.Salt × P.Payload)) fun T =>
        Ex (unif (P.Label → P.Salt × P.Payload)) fun e => ind (runWith (idealStep ⟨φ, H, T, e⟩) B IdealState.init = true) := by
    simp only [Ex_const]; rfl
  constructor
  · rw [hr, hi, add_assoc, add_assoc, ← add_assoc (Q * _ : ℝ≥0∞)]
    refine (Ex_mono _ fun φ => Ex_mono _ fun H => Ex_mono _ fun seed => (couple P B φ H seed).1).trans ?_
    simp only [Ex_add]
    exact add_le_add le_rfl bad
  · rw [hr, hi, add_assoc, add_assoc, ← add_assoc (Q * _ : ℝ≥0∞)]
    refine (Ex_mono _ fun φ => Ex_mono _ fun H => Ex_mono _ fun seed => (couple P B φ H seed).2).trans ?_
    simp only [Ex_add]
    exact add_le_add le_rfl bad

theorem treeHidingOneCount_of (h : TreeHiding) : TreeHidingOneCount := by
  intro P B Q hn hg hF hs hQ
  have h1 := h P B Q Q hn hg hF (hQ.of_imp fun _ => Or.inl) (hQ.of_imp fun _ => Or.inr)
  have a : (Q : ℝ≥0∞) * (Fintype.card P.F : ℝ≥0∞)⁻¹ ≤ Q * ((Fintype.card P.F - Q : ℕ) : ℝ≥0∞)⁻¹ := by
    gcongr; exact Nat.sub_le _ _
  have b : (Q : ℝ≥0∞) * (Fintype.card P.Seed : ℝ≥0∞)⁻¹ ≤ Q * (2 : ℝ≥0∞)⁻¹ ^ 255 := by
    rw [hs, ← ENNReal.inv_pow]
    gcongr
    exact_mod_cast (by norm_num : 2 ^ 255 ≤ 2 ^ 256)
  exact ⟨h1.1.trans (by gcongr), h1.2.trans (by gcongr)⟩

end QuorumLock
