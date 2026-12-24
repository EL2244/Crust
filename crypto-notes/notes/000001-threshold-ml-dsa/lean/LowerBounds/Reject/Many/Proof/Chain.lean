import LowerBounds.Reject.Many.Statement
import LowerBounds.Reject.Check.Proof.Play
/-! # Many challenges with an error

Let `R j` be the best pass rate with one challenge, over the challenges and over plays in which the parties before `j`
feed states of their choice. Each such play passes with chance at most `K R j` in all, so the error of party `j` is at
most `ε K R j`, and `R j ≤ ρ_j R (j + 1) + λ_j K ε R j`. -/
noncomputable section
namespace LowerBounds.Reject.Many
open Classical Common Function Finset LowerBounds.Reject.Check
open scoped ENNReal

variable {U R Z D : Type} {T K : ℕ}

/-- One step of the chain in a game of one challenge. -/
theorem game_step (G : Game D U R Z T) (j : Fin T) (s : D → Fin T → U × R) (hs : ∀ d, Possible (G.party d) (s d))
    (S : ℝ≥0∞) (hS : ∀ s' : D → Fin T → U × R, (∀ d, Possible (G.party d) (s' d)) →
      G.passWith (fun d => σk (G.party d) (j + 1) (s' d)) ≤ S) :
    G.passWith (fun d => σk (G.party d) j (s d)) ≤ S ∧
    ∀ (E : D → ErrorMeasure U Z) (ρ lam : ℝ≥0∞), (∀ d, OneParty (G.party d j) (E d) ρ lam) →
      G.passWith (fun d => σk (G.party d) j (s d)) ≤ ρ * S + lam * mean G.chal fun d =>
        mean (each T (σk (G.party d) j (s d))) fun x => (E d).err ((G.party d j).shown fun y => G.acc d (update x j y)) := by
  let f : D → U × R → ℝ≥0∞ := fun d y => passUnder (σk (G.party d) (j + 1) (update (s d) j y)) (G.acc d)
  have hM : mean G.chal (fun d => ⨆ y : (G.party d j).state.support, f d y) ≤ S :=
    mean_iSup_le G.chal (fun d => (G.party d j).state.support) (fun d => PMF.support_nonempty _) f
      (fun d y => passUnder_le_one _ (G.acc_le d)) S fun t ht =>
        hS (fun d => update (s d) j (t d)) fun d => possible_update _ _ (hs d) j _ (ht d)
  have hf : ∀ d, ∀ y ∈ (G.party d j).state.support, f d y ≤ ⨆ y : (G.party d j).state.support, f d y :=
    fun d y hy => le_iSup (fun y : (G.party d j).state.support => f d y) ⟨y, hy⟩
  have hp : G.passWith (fun d => σk (G.party d) j (s d)) = mean G.chal fun d => mean (G.party d j).state (f d) := by
    unfold Game.passWith
    congr 1; funext d
    exact step_eq _ j j rfl _ _
  rw [hp]
  refine ⟨le_trans (mean_mono _ fun d _ => (mean_mono _ (hf d)).trans (mean_const _ _).le) hM, fun E ρ lam h => ?_⟩
  refine (mean_mono _ fun d _ => (h d _ _ (hf d)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (err_step (G.party d) j (s d) (G.acc d) (E d)) zero_le))).trans ?_
  rw [mean_add, mean_mul_left, mean_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left hM zero_le) le_rfl

theorem manyFreeInputs_holds : ManyFreeInputs := by
  intro D U R Z T K g E ρ lam ε hone hlt hkf
  let Adm := {s : D → Fin T → U × R // ∀ d, PossibleM (g.party d) (s d)}
  obtain ⟨s₀⟩ : Nonempty Adm := ⟨⟨fun d i => (g.party d i).state.support_nonempty.some,
    fun d i => (g.party d i).state.support_nonempty.some_mem⟩⟩
  let σ : ℕ → Adm → D → Fin T → PMF (U × R) := fun m s d i =>
    if (i : ℕ) < m then PMF.pure (s.1 d i) else (g.party d i).state
  let S : ℕ → ℝ≥0∞ := fun m => ⨆ s : Adm, ⨆ k, (g.only k).passWith (σ m s)
  have hle : ∀ m s k, (g.only k).passWith (σ m s) ≤ S m := fun m s k =>
    le_iSup_of_le s (le_iSup (fun k => (g.only k).passWith (σ m s)) k)
  have hS1 : ∀ m, S m ≤ 1 := fun m => iSup_le fun s => iSup_le fun k => pass_le_one _ _
  have hall : ∀ m s, g.passWith (σ m s) ≤ K * S m := fun m s =>
    (sum_le_sum fun k _ => hle m s k).trans (by simp)
  have step := fun (j : Fin T) (s : Adm) k =>
    game_step (g.only k) j s.1 s.2 (S (j + 1)) fun s' hs' => hle (j + 1) ⟨s', hs'⟩ k
  have hmono : ∀ j : Fin T, S j ≤ S (j + 1) := fun j => iSup_le fun s => iSup_le fun k => (step j s k).1
  have h0 : g.pass ≤ K * S 0 := by
    refine le_trans (le_of_eq ?_) (hall 0 s₀)
    refine sum_congr rfl fun k _ => ?_
    unfold Game.pass
    congr 1
  have hlow : ∀ m, m ≤ T → S 0 ≤ S m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hmono ⟨m, by omega⟩)
  have hstep : ∀ j : Fin T, S j ≤ ρ j / (1 - lam j * (K * ε)) * S (j + 1) := by
    intro j
    have h1 : S j ≤ ρ j * S (j + 1) + lam j * (K * ε) * S j := iSup_le fun s => iSup_le fun k => by
      refine ((step j s k).2 (fun d => E d k j) (ρ j) (lam j) fun d => hone d k j).trans (add_le_add le_rfl ?_)
      have h3 := hkf k j (σ j s) (fun d i => σk_free ((g.only k).party d) j (s.1 d) (s.2 d) i) fun d => by simp [σ]
      have h4 : max g.pass (g.passWith (σ j s)) ≤ K * S j :=
        max_le (h0.trans (mul_le_mul_of_nonneg_left (hlow j j.2.le) zero_le)) (hall j s)
      rw [mul_assoc, mul_comm (K : ℝ≥0∞) ε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 zero_le)) zero_le
    have hpos : 1 - lam j * (K * ε) ≠ 0 := (tsub_pos_iff_lt.2 (hlt j)).ne'
    have htop : 1 - lam j * (K * ε) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hfin : S j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hS1 j)
    have h5 : S j * (1 - lam j * (K * ε)) ≤ ρ j * S (j + 1) := by
      rw [ENNReal.mul_sub (fun _ _ => hfin), mul_one, tsub_le_iff_right, mul_comm (S j)]
      exact h1
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).2 h5
  have key : ∀ m, m ≤ T →
      S 0 ≤ (∏ j ∈ univ.filter (fun j : Fin T => (j : ℕ) < m), ρ j / (1 - lam j * (K * ε))) * S m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hset : univ.filter (fun j : Fin T => (j : ℕ) < m + 1) =
          insert ⟨m, by omega⟩ (univ.filter fun j : Fin T => (j : ℕ) < m) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hset, prod_insert (by simp), mul_comm (ρ _ / _), mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (hstep ⟨m, by omega⟩) zero_le)
  have hT := key T le_rfl
  rw [filter_true_of_mem (fun j _ => j.2)] at hT
  exact h0.trans (mul_le_mul_of_nonneg_left (hT.trans (mul_le_of_le_one_right' (hS1 T))) zero_le)

theorem oneOfMany_holds : OneOfMany := by
  intro D U R Z T K _ g E ε hkf
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k : Fin K => (g.only k).pass) univ_nonempty
  have hp : g.pass ≤ K * (g.only k).pass := (sum_le_sum fun k' h => hk k' h).trans (by simp)
  refine ⟨k, hp, fun j σ hfree hj => (hkf k j σ hfree hj).trans ?_⟩
  rw [mul_comm (K : ℝ≥0∞) ε, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)) zero_le

end LowerBounds.Reject.Many
