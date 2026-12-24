import MoulinMajority.Strong.Marks.Proof.Simulated
import MoulinMajority.Strong.Proof.Algorithm
import MoulinMajority.Strong.Proof.IdealTop
import MoulinMajority.Strong.Marks.Proof.Top
import MoulinMajority.Strong.Proof.Forms
/-! # The claims -/
open Common Common.Hop Shared.Gauss Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Finset Real Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Chain (eCell steps_below)
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem wins_le (O : Oracles) (o : ℕ × Many) (s : State G) :
    fixed O (wins false o s) true ≤ fixed O (wins true o s) true + fixed O (clash o s) true := by
  simp only [clash, wins]
  cases s.stored[o.1]? with
  | none => exact le_self_add
  | some x =>
    obtain ⟨j, key, sh⟩ := x
    simp only [Option.elim, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_digest', Up.fixed_pure, fixed_picks]
    by_cases c : ∃ y ∈ s.sessions, y.2.2.2 = Up.Table.mu O (key.pk (O (.a key.rho))) o.2.1 ∧ y.2.2.1 ≠ o.2.1
    · rw [decide_eq_true c, PMF.pure_apply_self]; exact (PMF.coe_le_one ..).trans le_add_self
    refine le_add_right (Up.bind_true_le _ fun ok => Up.pure_true_le fun z => ?_)
    rw [decide_eq_true_eq] at z ⊢
    exact ⟨z.1, z.2.1, z.2.2.imp_left fun ⟨σ, h, n⟩ => ⟨σ, h, fun ⟨y, hy, k, e, r⟩ => n ⟨y, hy, k, not_not.1 fun n => c ⟨y, hy, e, n⟩, r⟩⟩⟩
theorem clashes (A : Adversary G (ℕ × Many)) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (game (wins false)).chance A ≤ (game (wins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact (last_le'' (P := fun _ => True) (E := fun _ => True) _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun g o z _ _ => wins_le g o z.2) fun _ => tidy_any' _).trans (add_le_add le_rfl (clash_le A v M hv hM))
theorem stronger : Stronger := fun G A => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  refine le_of_le_of_eq ((last_le'' (P := fun _ => True) (E := fun _ => True) (l' := fun o z => wins false (asList o) z.2)
    (l'' := fun _ _ => pure false) _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun g o z _ _ => le_add_right ?_) fun _ => tidy_any' _).trans_eq (by rw [Four.chance_false, add_zero])) (on_map' ..).symm
  · cases o with
    | forged no m σ =>
      simp only [KeyOnly.stock, adversaryWins, wins, asList]
      cases z.2.stored[no]? with
      | none => exact le_rfl
      | some x =>
        simp only [Option.elim, fixed_picks, KeyOnly.accepts, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, PMF.bind_bind, pure_bind, Up.fixed_bind,
          Up.fixed_call, PMF.pure_bind, fixed_digest', Up.fixed_pure]
        refine Up.bind_true_le _ fun ok => Up.pure_true_le fun e => ?_
        refine decide_eq_true ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        exact ⟨List.forall_mem_singleton.2 ⟨e.1.1, e.2⟩, List.nodup_singleton _, .inl ⟨σ, List.mem_singleton_self _,
          fun ⟨w, hw, k, m, sg, _⟩ => e.1.2 w hw k sg m⟩⟩
    | _ => simp [KeyOnly.stock, KeyOnly.Counts, PMF.map_apply]
theorem forgery_le (ok : G.Ok) {M : ℕ} (hs : Clean.Sizes G M) (A : Adversary G (ℕ × Many)) (v : Gains) (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) {e : ℝ} (he : ∀ j ≤ 2 ^ 73 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 73 * (M + 2), ∀ ε ∈ [eCell, 2 * eCell], let E := v.freshE 1 j G.maxAttempts ε
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts ε ≤ √E) :
    forgery G A ≤ loss G A (fun κ => World.rom.nma65 true (forger G.caps (inner G κ A)) + e) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profiles G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulator G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have o := fun c => (tools.owns _ _ _ _ _ _ _ _ (simulator G) _ c A M hM).1 Inv
  have v0 := p.1 ⟨GameState.init⟩ A v _ (o _ _ ⟨(steps_below w).first, (steps_below w).host, fun _ _ _ => trivial⟩) hv
  have s0 := p.2.1 A _ (o _ _ ⟨m.first, m.host, fun _ _ _ => trivial⟩)
  refine (clashes A v M hv hM).trans (add_le_add ((simulated G A ok).trans (add_le_add le_rfl ?_)) le_rfl)
  have hB := hs.2.1
  refine (ideal_le G.caps rfl (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hs.2.2.1 _ _ _ v0 s0 (exp_pos _).le
    (ratio_le hs.1 hB) (fun j hj => he (j + 1 * (1024 * (M + 2))) (by omega)) fun j hj => small (j + 1 * (1024 * (M + 2))) (by omega)).trans_eq ?_
  exact sum_congr rfl fun κ _ => congrArg (keyLoss · _) (congrArg (· + e) (Forms.nma_eq _))
theorem unforgeable_of : Unforgeable := fun G A n M ⟨ok, hs, hn, hA, hM⟩ => by
  have hM' := hs.2.2.2
  refine (forgery_le ok hs A _ ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM (e := fixedPoint n M) (fun j hj => ?_)
    fun j hj ε h => ?_).trans (add_le_add le_rfl ?_)
  · simp only [Gains.counted, fixedPoint]
    have : (j : ℝ) ≤ 2 ^ 73 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.1 h
    simp only [Gains.counted]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, sqrt_nonneg _⟩
  · simp only [Gains.counted, collision]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
theorem quantum_of : UnforgeableQuantum := fun G A n d h M ok hs hn hA hM => by
  have hM' := hs.2.2.2
  refine forgery_le ok hs _ _ ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM (fun j hj => ?_) fun j hj ε e => ?_
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (2 ^ 73 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1 e
    simp only [Gains.quantum]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, le_rfl⟩
theorem fromLattices_of : UnforgeableFromLattices := fun G A n M h => (unforgeable_of G A n M h).trans (add_le_add
  (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (Forms.nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity))
    (add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl))) le_rfl)
theorem fromStock_of : UnforgeableFromStock := fun G A n M h L pre S l₁ l₂ => (unforgeable_of G A n M h).trans (add_le_add
  (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (Forms.nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity))
    (add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans
      (add_le_add le_rfl LowBits.Main.total)) le_rfl))) le_rfl)
theorem quantumLattices_of : UnforgeableQuantumFromLattices := fun G A n d h M ok hs hn hA hM => (quantum_of G A n d h M ok hs hn hA hM).trans
  (add_le_add (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (Forms.nma_eq _ ▸ KeyOnly.nma_nonneg _) (sq_nonneg _))
    (add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl))) le_rfl)
open Common.Hop (tools) in
theorem idealClassical : IdealClassical := fun C B n M ⟨hh, hb, ho, hM⟩ hn hB hS => by
  refine (one_mul _).ge.trans ((Marks.ideal_le C hh hb ho B _ M ((tools.meets ..).1 B n hB) hS zero_le_one (by norm_num) (fun j hj => ?_)
    fun j hj ε h => fresh_counted (by omega) (by omega) ho h).trans_eq (Finset.sum_congr rfl fun κ _ => congrArg (fun x => keyLoss (x + _) _) (Forms.nma_eq _)))
  have : (j : ℝ) ≤ 2 ^ 68 * (M + 8) := by exact_mod_cast (show j ≤ 2 ^ 68 * (M + 8) by omega)
  refine max_le (by positivity) ?_
  simp only [Gains.counted, Nat.cast_one, one_mul, mul_one_div]
  gcongr
open Common.Hop (tools) in
theorem idealQuantum : IdealQuantum := fun C B n d h M ⟨hh, hb, ho, hM⟩ hn hB hS => by
  refine (one_mul _).ge.trans ((Marks.ideal_le C hh hb ho _ _ M ((tools.meets ..).2 B n d h hB) hS zero_le_one (by norm_num) (fun j hj => ?_)
    fun j hj ε h => fresh_quantum (by omega) (by omega) ho h).trans_eq (Finset.sum_congr rfl fun κ _ => congrArg (fun x => keyLoss (x + _) _) (Forms.nma_eq _)))
  replace hj : j ≤ 2 ^ 68 * (M + 8) := by omega
  refine max_le (sq_nonneg _) ?_
  simp only [Gains.quantum]
  gcongr
end MoulinMajority.Strong.Marks
