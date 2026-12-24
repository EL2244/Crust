import Aggregate.Advice.Proof.Programs
/-! Many rounds on one function, and the choice of their number. -/
noncomputable section
namespace Aggregate.Advice.Proof
open Classical Common Finset Function Real
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
variable {C S A α : Type} {V : C → Type} [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]

theorem pr_eq (μ : PMF α) (E : α → Prop) : pr μ E = (mean μ fun a => ind (E a)).toReal := by rw [pr, mean_ind]
theorem pr_nonneg (μ : PMF α) (E : α → Prop) : 0 ≤ pr μ E := ENNReal.toReal_nonneg
theorem toReal_mean [Fintype α] [Nonempty α] {g : α → ℝ≥0∞} (h : ∀ a, g a ≠ ⊤) :
    (mean (unif α) g).toReal = 𝔼 a, (g a).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => h a, Fintype.expect_eq_sum_div_card,
    ENNReal.toReal_natCast]
theorem mean_each_at {J : ℕ} (μ : PMF α) (i : Fin J) (g : α → ℝ≥0∞) :
    mean (each J fun _ => μ) (fun ω => g (ω i)) = mean μ g := by
  rw [mean_each_update _ i]; simp

variable (G : Round C S A V) (names : C → Finset S) (f : Table V → A)
/-- The two chances, in `ℝ≥0∞`. -/
def realWin : ℝ≥0∞ := mean (unif (Table V)) fun O => mean G.coins fun x => win O (G.play x (f O))
@[inherit_doc realWin]
def freshWin : ℝ≥0∞ := mean (unif (Table V)) fun O => mean G.coins fun x => mean (unif (Table V)) fun O' =>
  win (mix (fun c => ∃ s ∈ names c, s ∈ G.drawn x) O O') (G.play x (f O))
theorem wins_eq (P : A → Prog C V Prop) : wins f P = (mean (unif (Table V)) fun O => win O (P (f O))).toReal := by
  rw [wins, pr_eq, mean_bind]; rfl
theorem wins_real : wins f G.real = (realWin G f).toReal := by
  rw [wins_eq]; exact congrArg _ (congrArg _ (funext fun O => win_draw O G.coins _))
theorem wins_fresh : wins f (G.fresh names) = (freshWin G names f).toReal := by
  rw [wins_eq]
  exact congrArg _ (congrArg _ (funext fun O => (win_draw O G.coins _).trans
    (congrArg _ (funext fun x => win_redraw _ O _))))
theorem realWin_le : realWin G f ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => win_le_one _ _
theorem freshWin_le : freshWin G names f ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => win_le_one _ _

variable {J : ℕ}
/-- The strings of the rounds other than `j`. -/
def others (j : Fin J) (ω : Fin J → G.Coins) : Set S := {s | ∃ i ∈ univ.erase j, s ∈ G.drawn (ω i)}
/-- Round `j` is won with no call that names a string of another round. -/
def score (ω : Fin J → G.Coins) (j : Fin J) (a : A) (O : Table V) : ℝ≥0∞ :=
  safe (fun c => ∃ s ∈ names c, s ∈ others G j ω) O (G.play (ω j) a)
theorem score_le (ω : Fin J → G.Coins) (j a O) : score G names ω j a O ≤ 1 := (safe_le_win _ _ _).trans (win_le_one _ _)
theorem others_update (j : Fin J) (ω : Fin J → G.Coins) (x) : others G j (update ω j x) = others G j ω := by
  ext s
  exact exists_congr fun i => and_congr_right fun hi => by rw [update_of_ne (ne_of_mem_erase hi)]

theorem real_le_score {n : ℕ} {δ : ℝ≥0∞} (hn : ∀ ω a, Names names n (G.play ω a) ∅)
    (hδ : ∀ N : Finset S, #N ≤ n → mean G.coins (fun ω => ind (∃ s ∈ N, s ∈ G.drawn ω)) ≤ δ) (j : Fin J) :
    realWin G f ≤ mean (each J fun _ => G.coins) (fun ω => mean (unif (Table V)) fun O => score G names ω j (f O) O) +
      (J - 1 : ℕ) * δ * realWin G f := by
  rw [mean_comm, realWin, ← mean_mul, ← mean_add]
  refine mean_mono _ fun O _ => ?_
  rw [mean_each_update _ j, ← mean_mul, ← mean_add]
  refine mean_mono _ fun x _ => (win_le_safe (each J fun _ => G.coins) (others G j) (fun N hN => ?_) O _ ∅
    (hn x _)).trans (add_le_add_left (mean_mono _ fun ω _ => ?_) _)
  · calc _ ≤ mean (each J fun _ => G.coins) fun ω => ind (∃ i ∈ univ.erase j, ∃ s ∈ N, s ∈ G.drawn (ω i)) :=
          mean_ind_mono _ fun ω _ ⟨s, hs, i, hi, h⟩ => ⟨i, hi, s, hs, h⟩
      _ ≤ ∑ _i ∈ univ.erase j, δ := (mean_ind_exists_le ..).trans (sum_le_sum fun i _ =>
          (mean_each_at G.coins i fun x => ind (∃ s ∈ N, s ∈ G.drawn x)).le.trans (hδ N hN))
      _ = _ := by simp
  · simp only [score, others_update, update_self]
    exact mul_le_of_le_one_left zero_le (ind_le_one _)

theorem score_le_fresh (j : Fin J) : mean (each J fun _ => G.coins) (fun ω => mean (unif (Table V)) fun O =>
    mean (unif (Table V)) fun O' => score G names ω j (f O) (mix (fun c => ∃ s ∈ names c, s ∈ G.drawn (ω j)) O O')) ≤
      freshWin G names f := by
  rw [freshWin, mean_comm (unif _) G.coins, ← mean_each_at G.coins j]
  exact mean_mono _ fun ω _ => mean_mono _ fun O _ => mean_mono _ fun O' _ => safe_le_win _ _ _

variable [Fintype A]
theorem shared (ω : Fin J → G.Coins) {t : ℝ} (ht : 0 < t) :
    .ofReal t * ∑ j, mean (unif (Table V)) (fun O => score G names ω j (f O) O) ≤ .ofReal (log (Fintype.card A)) +
      .ofReal (exp t - 1) * ∑ j, mean (unif (Table V)) fun O => mean (unif (Table V)) fun O' =>
        score G names ω j (f O) (mix (fun c => ∃ s ∈ names c, s ∈ G.drawn (ω j)) O O') := by
  have top : ∀ {x : ℝ≥0∞}, x ≤ 1 → x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
  have h := blocks f (fun j c => ∃ s ∈ names c, s ∈ G.drawn (ω j)) (fun j a O => (score G names ω j a O).toReal) t
    (fun j a O => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using score_le G names ω j a O)⟩)
    fun i j hij a O O' => congrArg _ (safe_mix (fun c ⟨s, h1, h2⟩ => ⟨s, h1, j, by simp [hij.symm], h2⟩) O O' _)
  have hk : 0 ≤ exp t - 1 := sub_nonneg.2 (one_le_exp ht.le)
  have hl : 0 ≤ log (Fintype.card A) := log_natCast_nonneg _
  have a1 := fun j => mean_ne_top (unif (Table V)) fun O => score_le G names ω j (f O) O
  have a2 := fun j => mean_ne_top (unif (Table V)) fun O => mean_le_one (unif (Table V)) fun O' =>
    score_le G names ω j (f O) (mix (fun c => ∃ s ∈ names c, s ∈ G.drawn (ω j)) O O')
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun j _ => a1 j))
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun j _ => a2 j)⟩), ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun j _ => a2 j)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => a1 j, ENNReal.toReal_sum fun j _ => a2 j,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hl]
  simp only [toReal_mean fun O => top (score_le G names ω _ _ _),
    toReal_mean fun O => top (mean_le_one _ fun O' => score_le G names ω _ _ _)]
  simpa only [expect_sum_comm] using h

theorem rounds {n : ℕ} {δ t : ℝ} (h : G.Sparse names n δ) (hJ : 1 ≤ J) (ht : 0 < t) :
    t * (J * wins f G.real) ≤ log (Fintype.card A) + (exp t - 1) * (J * wins f (G.fresh names)) +
      t * (J * ((J - 1) * δ * wins f G.real)) := by
  have hδ : 0 ≤ δ := (pr_nonneg _ _).trans (h.2 ∅ (by simp))
  have hk : 0 ≤ exp t - 1 := sub_nonneg.2 (one_le_exp ht.le)
  have hl : 0 ≤ log (Fintype.card A) := log_natCast_nonneg _
  have h1 := sum_le_sum (s := univ) fun (j : Fin J) _ => real_le_score G names f (δ := .ofReal δ) h.1 (fun N hN =>
    (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) hδ).2 (pr_eq G.coins _ ▸ h.2 N hN)) j
  have h2 := sum_le_sum (s := univ) fun (j : Fin J) _ => score_le_fresh G names f j
  have h3 := mean_mono (each J fun _ => G.coins) fun ω _ => shared G names f ω ht
  rw [mean_add, mean_const, mean_mul, mean_mul, mean_sum, mean_sum] at h3
  rw [sum_add_distrib] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  have h4 : .ofReal t * (J * realWin G f) ≤ .ofReal (log (Fintype.card A)) + .ofReal (exp t - 1) * (J * freshWin G names f) +
      .ofReal t * (J * ((J - 1 : ℕ) * .ofReal δ * realWin G f)) :=
    (mul_le_mul_right h1 _).trans ((mul_add ..).le.trans (add_le_add_left (h3.trans (by gcongr)) _))
  have t1 := ne_top_of_le_ne_top ENNReal.one_ne_top (realWin_le G f)
  have t2 := ne_top_of_le_ne_top ENNReal.one_ne_top (freshWin_le G names f)
  have h5 := ENNReal.toReal_mono (by finiteness) h4
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h5
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal hδ, ENNReal.toReal_natCast, Nat.cast_sub hJ, Nat.cast_one, ← wins_real, ← wins_fresh] using h5

variable (m n : ℕ)
theorem fresh : Fresh G names f m n := by
  intro δ t J hm h hJ ht
  have h1 := rounds G names f h hJ ht
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h2 : log (Fintype.card A) ≤ m * log 2 := by
    have : Nonempty A := ⟨f (Classical.arbitrary _)⟩
    rw [← log_pow]
    exact log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hm)
  refine le_of_mul_le_mul_left ?_ (mul_pos hJ' ht)
  have : J * t * (m * log 2 / (J * t) + (exp t - 1) / t * wins f (G.fresh names)) =
      m * log 2 + (exp t - 1) * (J * wins f (G.fresh names)) := by field_simp
  rw [this]; linarith

theorem sparse_of_pointwise {p : ℝ} (hn : ∀ ω a, Names names n (G.play ω a) ∅) (h : ∀ s, pr G.coins (s ∈ G.drawn ·) ≤ p)
    (hp : 0 ≤ p) : G.Sparse names n (n * p) := by
  refine ⟨hn, fun N hN => ?_⟩
  rw [pr_eq]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) (mean_ind_exists_le ..)).trans ?_
  rw [ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _]
  refine (sum_le_sum fun s _ => (pr_eq G.coins _).ge.trans (h s)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  gcongr

theorem freshPointwise : FreshPointwise G names f m n := fun p t J hm hn h hp hJ ht => by
  rw [mul_assoc]
  exact fresh G names f m n _ t J hm (sparse_of_pointwise G names n hn h hp) hJ ht

theorem linear : Linear G names f m n := by
  intro δ t θ hm h ht hθ
  have hδ : 0 ≤ δ := (pr_nonneg _ _).trans (h.2 ∅ (by simp))
  have hε : 0 ≤ wins f G.real := pr_nonneg _ _
  have hl : 0 ≤ m * log 2 := by positivity
  have pos : ∀ δ' > 0, δ ≤ δ' → wins f G.real * (1 - θ) ≤
      m * δ' * log 2 / (θ * t) + (exp t - 1) / t * wins f (G.fresh names) := fun δ' h0 h1 => by
    have hJ : 1 ≤ ⌈θ / δ'⌉₊ := Nat.one_le_ceil_iff.2 (div_pos hθ h0)
    have a1 : θ / δ' ≤ ⌈θ / δ'⌉₊ := Nat.le_ceil _
    have a2 : (⌈θ / δ'⌉₊ : ℝ) - 1 ≤ θ / δ' := by linarith [Nat.ceil_lt_add_one (div_pos hθ h0).le]
    refine le_trans ?_ ((fresh G names f m n δ' t _ hm ⟨h.1, fun N hN => (h.2 N hN).trans h1⟩ hJ ht).trans ?_)
    · gcongr
      exact (le_div_iff₀ h0).1 a2
    · refine add_le_add_left ?_ _
      calc _ ≤ m * log 2 / (θ / δ' * t) := by gcongr
        _ = _ := by field_simp
  refine le_of_forall_pos_le_add fun e he => ?_
  have hc : 0 < m * log 2 / (θ * t) + 1 := by positivity
  refine (pos (δ + e / (m * log 2 / (θ * t) + 1)) (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
  have : e / (m * log 2 / (θ * t) + 1) * (m * log 2 / (θ * t)) ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]; nlinarith
  have e2 : m * (δ + e / (m * log 2 / (θ * t) + 1)) * log 2 / (θ * t) =
      m * δ * log 2 / (θ * t) + e / (m * log 2 / (θ * t) + 1) * (m * log 2 / (θ * t)) := by ring
  linarith

theorem figures : Figures G names f m n := by
  intro δ hm h
  have hδ : 0 ≤ m * δ := mul_nonneg (Nat.cast_nonneg _) ((pr_nonneg _ _).trans (h.2 ∅ (by simp)))
  have hε : 0 ≤ wins f (G.fresh names) := pr_nonneg _ _
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  constructor
  · have h1 := linear G names f m n δ (log 2) (1 / 4) hm h (by linarith) (by norm_num)
    have e1 : m * δ * log 2 / (1 / 4 * log 2) = 4 * (m * δ) := by field_simp
    have e2 : (exp (log 2) - 1) / log 2 ≤ 1.443 := by
      rw [exp_log two_pos, div_le_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_right e2 hε
    nlinarith
  · have h1 := linear G names f m n δ (1 / 64) (1 / 64) hm h (by norm_num) (by norm_num)
    have e1 : m * δ * log 2 / (1 / 64 * (1 / 64)) = 4096 * log 2 * (m * δ) := by ring
    have e2 : (exp (1 / 64) - 1) / (1 / 64) ≤ 1.008 := by
      have := exp_bound' (x := 1 / 64) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have := mul_le_mul_of_nonneg_right e2 hε
    nlinarith

theorem outer (W : Type) [Fintype W] : Outer C S A V W := fun G names f δ m n t θ hm h ht hθ => by
  have := expect_le_expect (s := univ) fun w _ => linear (G w) (names w) (f w) m n (δ w) t θ hm (h w) ht hθ
  simpa only [expect_add_distrib, ← expect_mul, ← mul_expect, ← expect_div] using this

omit [Fintype A] in
theorem lazy (p : Prog C V Prop) : Lazy f p := by
  refine ⟨?_, fun D O => ?_⟩
  · rw [wins_eq, Env.Pr, Env.law_random, ← mean_ind_true, lazy_eq]; rfl
  · rw [Env.Pr, Env.Pr, Env.law_random, Env.law_fixed, ← mean_ind_true, ← mean_ind_true, lazy_eq]
    exact congrArg _ ((win_redraw D O p).trans (congrArg _ (funext fun O' => congrArg (mean · ind) (fixed_beside D O O' p).symm)))
end Aggregate.Advice.Proof
