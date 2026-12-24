import LatticeFold.Runs
/-! The numbers of runs. Runs and PRuns are defined in the folder quantum-kilian-rewinding, Tests and Staged in
LatticeFold/RunRules.lean, and the gates in LatticeFold/Runs.lean. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- The counted operators are those of the theorem, and the numbers L of gates are at most κ' and κ. -/
theorem counted_run (h : 𝔯.Sane) : 𝔯.use 𝔯.own = 𝔯 ∧ (𝔯.L1 : ℝ) ≤ kappa 𝔯.τ1 𝔯.β1 ∧ (𝔯.L0 : ℝ) ≤ kappa 𝔯.τ0 𝔯.β0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [L1, (amp_spec h.τ1 h.β1 h.β1').1]; push_cast; exact pairs_le h.τ1 h.β1 h.β1'
  · rw [L0, (amp_spec h.τ0 h.β0 h.β0').1]; push_cast; exact pairs_le h.τ0 h.β0 h.β0'

/-- Amp_j takes 2L' runs. Steps 1 and 2 of the extractor (run, copy, and fork with the views measured) take 1 + 4kL', where L' is the number of gates of a fork. -/
theorem extractor_runs : (∀ j y, Runs (X := 𝔯.X) (Y := 𝔯.X) 𝔯.runGates (2 * 𝔯.L1) fun u => (𝔯.use u).Amp j y) ∧
    PRuns (X := ℂ) (Y := Reg 𝕊.Prf 𝔯.X) 𝔯.runGates (1 + 𝕊.k * (4 * 𝔯.L1)) fun u => Prog.meas id fun W : Fin 𝕊.k → 𝕊.Zm =>
      (seq fun j => blk fun a => 𝔯.forkU u j a.1 fun s b => 𝔯.Same a b ∧ viewOf (𝔯.pair a j s b) = W j)
        ∘ₗ col 𝔯.holds ∘ₗ (𝔯.use u).start :=
  ⟨𝔯.runs_Amp1, ((PRuns.one () (𝔯.runs_start.post (col 𝔯.holds) fun x =>
    (col_norm _ _).trans_le (𝔯.holds_orth.sum_le _ x))).bind fun _ => runs_seq fun j => 𝔯.runs_viewsU j
      (fun a z s b => 𝔯.Same a b ∧ viewOf (𝔯.pair a j s b) = z) fun _ _ _ _ _ x y => x.2.symm.trans y.2).same le_rfl
    fun u f _ ψ => by simp only [Prog.ex_bind, Prog.ex_one, Prog.ex_meas]; rfl⟩

/-- Each game on digests or responses makes one run in its first stage and at most 4(2k − 1)L' + L in its second, where
L' and L are the numbers of gates of a fork and of a test. -/
theorem game_runs (r0 : 0 < 𝕊.r) :
    Staged (F := ℂ) (G := 𝔯.X) 𝔯.runGates 1 (𝕊.k * (4 * 𝔯.L1)) (fun u => (𝔯.use u).gameResp) ∧
    (∀ t, Staged (F := ℂ) (G := 𝔯.X) 𝔯.runGates 1 (𝕊.k * (4 * 𝔯.L1)) fun u => (𝔯.use u).gameFork t) ∧
    Staged (F := ℂ) (G := 𝔯.X) 𝔯.runGates 1 ((2 * 𝕊.k - 1) * (4 * 𝔯.L1) + 𝔯.L0) (fun u => (𝔯.use u).gameFirst) ∧
    ∀ j t, Staged (F := ℂ) (G := 𝔯.X) 𝔯.runGates 1 ((2 * 𝕊.k - 1) * (4 * 𝔯.L1) + 𝔯.L0) fun u => (𝔯.use u).gameLate j t := by
  refine ⟨?_, fun t => ?_, ?_, fun j t => ?_⟩
  · unfold gameResp
    exact 𝔯.staged_game (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, (𝔯.out b.1).2.1))
      (fun l => (𝔯.P.star l.2.2 (l.2.1 (Fin.last _)), 𝔯.P.c (l.2.1 (Fin.last _)))) (fun b => (𝔯.out b.1).2.2)
      (T := fun u l => (𝔯.use u).rejects l.1) fun l => 𝔯.tests_rejects l.1
  · unfold gameFork
    exact 𝔯.staged_game (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, 𝔯.before t b)) _ (fun b => (𝔯.out b.1).2.1 t)
      (T := fun u l => (𝔯.use u).rejects l.1) fun l => 𝔯.tests_rejects l.1
  · unfold gameFirst
    exact 𝔯.staged_game (fun b => ((𝔯.out b.1).1.1, (𝔯.out b.1).1.2 0)) _ (fun b => (𝔯.out b.1).2.1 0)
      (T := fun u _ => (𝔯.use u).loop† * (𝔯.use u).staleAny * (𝔯.use u).loop) fun _ => 𝔯.tests_first r0
  · unfold gameLate
    exact 𝔯.staged_game (fun b => (pt j.castSucc (𝔯.out b.1).1, (𝔯.out b.1).1.2 t,
      (fun i : Fin 𝕊.r => if i < j then some (chal (𝔯.out b.1).1 b.2 i.castSucc) else none), 𝔯.before t b)) _
      (fun b => (𝔯.out b.1).2.1 t)
      (T := fun u _ => ∑ W, ((𝔯.use u).lost W)† * (blk fun _ => (𝔯.use u).stale j) * (𝔯.use u).lost W) fun _ => 𝔯.tests_late j

/-- The collision finder outputs the copy a after one run, and its second stage makes at most 4kL' more. -/
theorem finder_runs : ∃ (p : Prover → Prog ℂ 𝔯.X 𝕊.Prf) (q : Prover → 𝕊.Prf → Prog 𝔯.X 𝔯.X (𝕊.Msg × 𝕊.Msg)),
    PRuns 𝔯.runGates 1 p ∧ (∀ a, PRuns 𝔯.runGates (𝕊.k * (4 * 𝔯.L1)) fun u => q u a) ∧
    ∀ u, (𝔯.use u).collide = (p u).ex (fun a x => (q u a).pr (𝔯.P.Collide a) x) 1 :=
  ⟨_, _, (PRuns.one () 𝔯.runs_start).bind fun _ => PRuns.free id 𝔯.holds (𝔯.holds_orth.sum_le _), 𝔯.runs_Amp_finder,
    fun u => by simp only [Prog.ex_bind, Prog.ex_one, Prog.ex_meas, id]; rfl⟩

/-- The counts bind. If the runs of two provers differ by at most e in norm, then a circuit with n runs moves by at most
ne, and a program or a test with n runs changes a probability by at most 2ne. -/
theorem counts_bind (u v : Prover) {e : ℝ} (e0 : 0 ≤ e)
    (he : ∀ o x, ‖𝔯.runGates.W o u x - 𝔯.runGates.W o v x‖ ≤ e * ‖x‖) (n : ℕ) {F G α : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] (x : F) :
    (∀ B : Prover → F →ₗ[ℂ] G, Runs 𝔯.runGates n B → ‖B u x - B v x‖ ≤ n * e * ‖x‖) ∧
    (∀ p : Prover → Prog F G α, PRuns 𝔯.runGates n p → ∀ T : α → G →ₗ[ℂ] G, (∀ a, Pos (T a) ∧ T a ≼ 1) →
      |(p u).ex (fun a => ev (T a)) x - (p v).ex (fun a => ev (T a)) x| ≤ 2 * n * e * ‖x‖ ^ 2) ∧
    ∀ T : Prover → F →ₗ[ℂ] F, Tests 𝔯.runGates n T → |ev (T u) x - ev (T v) x| ≤ 2 * n * e * ‖x‖ ^ 2 := by
  refine ⟨fun B h => h.near 𝔯.runGates_uni e0 he x, fun p h T k => h.near 𝔯.runGates_uni e0 he T k x, ?_⟩
  rintro T ⟨H, _, _, _, p, h, k⟩
  have := h.near 𝔯.runGates_uni e0 he (fun _ => 1) (fun _ => ⟨Proj.one.pos, fun _ => le_rfl⟩) x
  rw [k, k]
  simpa only [Prog.wt, Prog.ex, ev_one] using this

/-- The count of the first stage binds by itself: with a runs in the first stage, the chance that the label has a
property moves by at most 2ae, however long the second stage is. -/
theorem first_stage_binds (u v : Prover) {e : ℝ} (e0 : 0 ≤ e)
    (he : ∀ o x, ‖𝔯.runGates.W o u x - 𝔯.runGates.W o v x‖ ≤ e * ‖x‖) {a b : ℕ} {F G X Lb : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {g : Prover → Game F G X Lb}
    (h : Staged 𝔯.runGates a b g) (Z : Lb → Prop) (x : F) :
    |(g u).pr (fun o => Z o.dig) x - (g v).pr (fun o => Z o.dig) x| ≤ 2 * a * e * ‖x‖ ^ 2 := by
  obtain ⟨_, p, lab, B, T, h, -, k⟩ := h
  have := h.near 𝔯.runGates_uni e0 he (fun l => if Z (lab l) then 1 else 0) (fun l => by
    split_ifs; exacts [⟨Proj.one.pos, fun _ => le_rfl⟩, ⟨Pos.zero, fun x => by simp⟩]) x
  rw [Prog.pr, Prog.pr, k u _ fun _ => by simp, k v _ fun _ => by simp]
  simp only [Prog.ex_bind, Prog.ex_one, Module.End.one_apply]
  convert this using 3 <;> (congr; funext l y; split_ifs <;> simp [ev_one])
end Run
end LatticeFold
