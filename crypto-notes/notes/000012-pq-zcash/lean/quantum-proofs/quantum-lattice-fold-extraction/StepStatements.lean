import LatticeFold.EarlySteps
/-! Statements that pin the building blocks of the reductions in the extraction theorem. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X : Type} [Fintype X]
/-- The order of the measurements, and the outputs of the finder, for two columns. -/
theorem order_pinned (P Q : E →ₗ[ℂ] E) (C D : X → E →ₗ[ℂ] E) (f : X → E → ℝ) (x : E) :
    seq ![P, Q] = Q * P ∧ (finder ![P, Q] ![C, D]).ex f x = ∑ m, f m (C m x) + ∑ m, f m (D m (P x)) := by
  refine ⟨by simp [seq, Fin.tail], ?_⟩
  rw [finder_succ, finder_succ]; simp [finder, Fin.tail]
/-- The finder is a process: what it outputs and what passes all columns have total weight at most that of the input. -/
theorem finder_weight : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (C : Fin n → X → E →ₗ[ℂ] E),
    (∀ j x, ‖P j x‖ ^ 2 + ∑ m, ‖C j m x‖ ^ 2 ≤ ‖x‖ ^ 2) → ∀ x, (finder P C).wt x + ‖seq P x‖ ^ 2 ≤ ‖x‖ ^ 2
  | 0, _, _, _, x => by simp [finder, Prog.wt, seq]
  | _ + 1, P, C, h, x => by
    have := finder_weight (Fin.tail P) (Fin.tail C) (fun j => h j.succ) (P 0 x)
    rw [Prog.wt, finder_succ, ← Prog.wt, seq_succ]; linarith [h 0 x]
end

variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)
/-- The collision finder wins with a probability, which is at most that of acceptance. -/
theorem collide_le : 0 ≤ 𝔯.collide ∧ 𝔯.collide ≤ ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 := by
  refine ⟨sum_nonneg fun a _ => Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity, ?_⟩
  rw [← Run.w0, 𝔯.w0_eq]
  refine sum_le_sum fun a _ => le_trans (Prog.ex_mono _ _ fun _ => by split_ifs; exacts [le_rfl, sq_nonneg _])
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (finder_weight _ _ (fun j x => ?_) _))
  have := 𝔯.fork_sum univ j a.1 (p := fun (i : Option (𝕊.Msg × 𝕊.Msg)) _ b =>
    i.elim (𝔯.Same a b) fun m => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) fun i _ i' _ _ b x y => by
      cases i <;> cases i' <;> simp_all
  rw [Fintype.sum_option] at this
  have k := ((congrArg (ev · x) this).trans ((𝔯.fork_proj _ _ _).ev_eq x)).trans_le ((𝔯.fork_proj _ _ _).le x)
  simp only [ev_add, ev_sum, (𝔯.fork_proj _ _ _).ev_eq] at k
  exact k
/-- A game built from the prover passes the challenger's check with the weight of acceptance if its register is valid,
and with weight 0 if no value is. -/
theorem built_game_pinned {L Lb Y : Type} [Fintype L] [Fintype Y] (f : 𝔯.Bs → L) (lab : L → Lb) (h : 𝔯.Bs → Y)
    (V : Lb → Y → Prop) : ((∀ b, 𝔯.good b → V (lab (f b)) (h b)) →
      world0 V (𝔯.game f lab h fun _ => 1) 1 = ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2) ∧
    ((∀ l y, ¬ V l y) → ∀ T, world0 V (𝔯.game f lab h T) 1 = 0) := by
  refine ⟨fun k => ?_, fun k T => by simp [world0, keep, filter_false_of_mem fun m _ => k _ m]⟩
  rw [(𝔯.game_worlds f lab h _ k).1, 𝔯.seen_congr (f' := f) (T' := fun _ => 1) (fun _ _ _ _ => Iff.rfl) fun _ => rfl, Run.seen]
  simp only [ev_one]
  rw [← (𝔯.diag_orth (p := fun l _ b => 𝔯.good b ∧ f b = l) fun _ _ _ _ x y => x.2.symm.trans y.2).norm_sum,
    𝔯.diag_sum _ fun _ _ _ _ _ _ x y => x.2.symm.trans y.2,
    𝔯.diag_congr (p := fun _ b => ∃ i ∈ univ, 𝔯.good b ∧ f b = i) (q := fun _ => 𝔯.good) fun _ b => by simp,
    𝔯.diag_start, 𝔯.anc_norm]
end LatticeFold
