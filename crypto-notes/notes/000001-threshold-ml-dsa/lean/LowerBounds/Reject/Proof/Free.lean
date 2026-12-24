import LowerBounds.Reject.Proof.Basic
/-! # Free inputs: bounds for one party multiply

Let `S k` be the best pass rate when parties `i < k` feed states of their choice. Party `k` must stay hidden in each such
play, so `S k ≤ ρ_k S (k + 1) + λ_k ε S k`. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z Y D : Type} {T : ℕ}

/-- The mean over the states of all parties but `j`, whose place is held at `y₀`. -/
def others (σ : Fin T → PMF Y) (j : Fin T) (y₀ : Y) (H : (Fin T → Y) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : Fin T → Y, (if x j = y₀ then ∏ i ∈ univ.erase j, σ i (x i) else 0) * H x

theorem mean_each_split (σ : Fin T → PMF Y) (j : Fin T) (y₀ : Y) (F : (Fin T → Y) → ℝ≥0∞) :
    mean (each T σ) F = others σ j y₀ fun x => mean (σ j) fun y => F (update x j y) := by
  rw [mean_each, tsum_split j y₀]
  refine tsum_congr fun x => ?_
  split_ifs with hx
  · unfold mean
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [← mul_prod_erase univ (fun i => σ i (update x j y i)) (mem_univ j), update_self]
    rw [prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    ring
  · rw [zero_mul]

theorem mean_const (p : PMF Y) (a : ℝ≥0∞) : mean p (fun _ => a) = a := by
  unfold mean; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mean_pure (y : Y) (f : Y → ℝ≥0∞) : mean (PMF.pure y) f = f y := by
  unfold mean
  rw [tsum_eq_single y]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem mean_mono (p : PMF Y) {f g : Y → ℝ≥0∞} (h : ∀ y ∈ p.support, f y ≤ g y) : mean p f ≤ mean p g := by
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : p y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy) zero_le

/-- The pass chance given party `j`'s state, in the mean over the others. -/
def slice (σ : Fin T → PMF Y) (j : Fin T) (F : (Fin T → Y) → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  mean (each T σ) fun x => F (update x j y)

theorem slice_eq (σ : Fin T → PMF Y) (j : Fin T) (y₀ : Y) (F : (Fin T → Y) → ℝ≥0∞) (y : Y) :
    slice σ j F y = others σ j y₀ fun x => F (update x j y) := by
  unfold slice
  rw [mean_each_split σ j y₀]
  simp only [update_idem, mean_const]

theorem mean_slice (σ : Fin T → PMF Y) (j : Fin T) (F : (Fin T → Y) → ℝ≥0∞) :
    mean (each T σ) F = mean (σ j) (slice σ j F) := by
  obtain ⟨y₀, -⟩ := (σ j).support_nonempty
  rw [mean_each_split σ j y₀]
  unfold mean
  simp only [slice_eq σ j y₀, others, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

theorem slice_pure (σ : Fin T → PMF Y) (j : Fin T) (F : (Fin T → Y) → ℝ≥0∞) (y : Y) :
    slice σ j F y = mean (each T (update σ j (PMF.pure y))) F := by
  rw [slice_eq σ j y, mean_each_split _ j y]
  simp only [update_self, mean_pure, others]
  refine tsum_congr fun x => ?_
  congr 1
  split_ifs
  · exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  · rfl

theorem shown_slice (A : Party U R Z) (σ : Fin T → PMF (U × R)) (j : Fin T) (F : (Fin T → U × R) → ℝ≥0∞) :
    A.shown (slice σ j F) = fun u z => ∑' x, each T σ x * A.shown (fun y => F (update x j y)) u z := by
  funext u z
  simp only [← Party.tsum_cut, slice, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => tsum_congr fun y => by ring

/-- A near-best state can be chosen for each value of the data. -/
theorem mean_iSup_le (w : PMF D) (A : D → Set Y) (hA : ∀ d, (A d).Nonempty) (f : D → Y → ℝ≥0∞) (hf : ∀ d y, f d y ≤ 1)
    (S : ℝ≥0∞) (h : ∀ s : D → Y, (∀ d, s d ∈ A d) → mean w (fun d => f d (s d)) ≤ S) :
    mean w (fun d => ⨆ y : A d, f d y) ≤ S := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  have pick : ∀ d, ∃ y ∈ A d, a * (⨆ y : A d, f d y) ≤ f d y := by
    intro d
    by_cases h0 : (⨆ y : A d, f d y) = 0
    · obtain ⟨y, hy⟩ := hA d; exact ⟨y, hy, by simp [h0]⟩
    · have ht : (⨆ y : A d, f d y) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun y => hf d y)
      have : a * (⨆ y : A d, f d y) < ⨆ y : A d, f d y := by
        conv_rhs => rw [← one_mul (⨆ y : A d, f d y)]
        exact ENNReal.mul_lt_mul_left h0 ht ha
      obtain ⟨y, hy⟩ := lt_iSup_iff.1 this
      exact ⟨y, y.2, hy.le⟩
  choose s hs hle using pick
  refine le_trans ?_ (h s hs)
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle d) zero_le

theorem mean_le_one (p : PMF Y) {f : Y → ℝ≥0∞} (h : ∀ y, f y ≤ 1) : mean p f ≤ 1 :=
  (mean_mono p fun y _ => h y).trans (mean_const p 1).le

theorem freeInputs_holds : FreeInputs := by
  intro D U R Z T g E ρ lam ε hone hlt hkf
  let Adm := {s : D → Fin T → U × R // ∀ d, Possible (g.party d) (s d)}
  have hne : Nonempty Adm := ⟨⟨fun d i => (g.party d i).state.support_nonempty.some,
    fun d i => (g.party d i).state.support_nonempty.some_mem⟩⟩
  let σ : ℕ → Adm → D → Fin T → PMF (U × R) := fun k s d i =>
    if (i : ℕ) < k then PMF.pure (s.1 d i) else (g.party d i).state
  let S : ℕ → ℝ≥0∞ := fun k => ⨆ s : Adm, g.passWith (σ k s)
  have hS1 : ∀ k, S k ≤ 1 := fun k => iSup_le fun s =>
    mean_le_one _ fun d => mean_le_one _ fun x => g.acc_le d x
  have hS0 : S 0 = g.pass := by
    have : ∀ s, g.passWith (σ 0 s) = g.pass := fun s => by simp [σ, Game.pass]
    simp only [S, this, iSup_const]
  have hj : ∀ (j : Fin T) s d, σ j s d j = (g.party d j).state := fun j s d => by simp [σ]
  have hfree : ∀ k s, g.Free (σ k s) := by
    intro k s d i y hy
    simp only [σ] at hy
    split_ifs at hy
    · rw [PMF.support_pure] at hy; rw [hy]; exact s.2 d i
    · exact hy
  have hM : ∀ (j : Fin T) s, mean g.chal (fun d => ⨆ y : (g.party d j).state.support,
      slice (σ j s d) j (g.acc d) y) ≤ S (j + 1) := by
    intro j s
    refine mean_iSup_le g.chal (fun d => (g.party d j).state.support) (fun d => PMF.support_nonempty _)
      (fun d y => slice (σ j s d) j (g.acc d) y) (fun d y => mean_le_one _ fun x => g.acc_le d _) _ fun t ht => ?_
    let s' : Adm := ⟨fun d => update (s.1 d) j (t d), fun d i => by
      by_cases h : i = j
      · subst h; simpa using ht d
      · simpa [update_of_ne h] using s.2 d i⟩
    refine le_trans (le_of_eq ?_) (le_iSup (fun s : Adm => g.passWith (σ (j + 1) s)) s')
    unfold Game.passWith passUnder
    congr 1; funext d
    rw [slice_pure]
    congr 2; funext i
    by_cases h : i = j
    · subst h; simp [σ, s']
    · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      have : ((i : ℕ) < j + 1) = ((i : ℕ) < j) := propext (by omega)
      simp [σ, s', update_of_ne h, this]
  have hpass : ∀ (j : Fin T) s, g.passWith (σ j s) =
      mean g.chal fun d => mean (g.party d j).state (slice (σ j s d) j (g.acc d)) := by
    intro j s
    unfold Game.passWith passUnder
    congr 1; funext d
    rw [mean_slice _ j, hj]
  have hmono : ∀ j : Fin T, S j ≤ S (j + 1) := fun j => iSup_le fun s => by
    rw [hpass]
    refine le_trans (mean_mono _ fun d _ => ?_) (hM j s)
    exact (mean_mono _ fun y hy => le_iSup (fun y : (g.party d j).state.support =>
      slice (σ j s d) j (g.acc d) y) ⟨y, hy⟩).trans (mean_const _ _).le
  have hlow : ∀ k, k ≤ T → g.pass ≤ S k := by
    intro k
    induction k with
    | zero => intro _; exact hS0.ge
    | succ k ih => intro hk; exact (ih (by omega)).trans (hmono ⟨k, by omega⟩)
  have hstep : ∀ j : Fin T, S j ≤ ρ j / (1 - lam j * ε) * S (j + 1) := by
    intro j
    have h1 : S j ≤ ρ j * S (j + 1) + lam j * ε * S j := iSup_le fun s => by
      have h2 : ∀ d, mean (g.party d j).state (slice (σ j s d) j (g.acc d)) ≤
          ρ j * (⨆ y : (g.party d j).state.support, slice (σ j s d) j (g.acc d) y) + lam j *
            mean (each T (σ j s d)) fun x => (E d j).err ((g.party d j).shown fun y => g.acc d (update x j y)) := by
        intro d
        refine (hone d j _ _ fun y hy => le_iSup (fun y : (g.party d j).state.support =>
          slice (σ j s d) j (g.acc d) y) ⟨y, hy⟩).trans ?_
        gcongr
        rw [shown_slice]
        exact (E d j).mix _ _ _
      have h3 := hkf j (σ j s) (hfree j s) (hj j s)
      have h4 : max g.pass (g.passWith (σ j s)) ≤ S j :=
        max_le (hlow j j.2.le) (le_iSup (fun s : Adm => g.passWith (σ j s)) s)
      rw [hpass]
      refine (mean_mono _ fun d _ => h2 d).trans ?_
      unfold mean at h3 ⊢
      simp only [mul_add, ENNReal.tsum_add, mul_left_comm (g.chal _), ENNReal.tsum_mul_left]
      refine add_le_add (mul_le_mul_of_nonneg_left (hM j s) zero_le) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 zero_le)) zero_le
    have hpos : 1 - lam j * ε ≠ 0 := (tsub_pos_iff_lt.2 (hlt j)).ne'
    have htop : 1 - lam j * ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hfin : S j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hS1 j)
    have h5 : S j * (1 - lam j * ε) ≤ ρ j * S (j + 1) := by
      rw [ENNReal.mul_sub (fun _ _ => hfin), mul_one, tsub_le_iff_right, mul_comm (S j)]
      exact h1
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).2 h5
  have key : ∀ k, k ≤ T → S 0 ≤ (∏ j ∈ univ.filter (fun j : Fin T => (j : ℕ) < k), ρ j / (1 - lam j * ε)) * S k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hset : univ.filter (fun j : Fin T => (j : ℕ) < k + 1) =
          insert ⟨k, by omega⟩ (univ.filter fun j : Fin T => (j : ℕ) < k) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hset, prod_insert (by simp), mul_comm (ρ _ / _), mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (hstep ⟨k, by omega⟩) zero_le)
  have h0 := key T le_rfl
  rw [filter_true_of_mem (fun j _ => j.2), hS0] at h0
  exact h0.trans (mul_le_of_le_one_right' (hS1 T))

end LowerBounds.Reject
