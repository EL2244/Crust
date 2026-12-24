import Extraction.ReaderOnLine
/-! The reader: one line averaged over the main run; one stage (lines, decoding). -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
namespace FiniteLaws
open _root_.FiniteLaws.Comp
variable {Ω K V L Z Wd : Type} [Finite Ω]
lemma loop_w {c : Comp Ω} {P a} (h : (c.loop P).w a ≠ 0) : c.w a ≠ 0 := by
  unfold loop at h; split_ifs at h
  · exact h
  · intro e; simp [e] at h
lemma Pr_mem (c : Comp Ω) (ξ : Ω → K) {κ : ℝ} (h : ∀ x, (c.Pr fun ω => ξ ω = x) ≤ κ) (S : Finset K) :
    (c.Pr fun ω => ξ ω ∈ S) ≤ #S * κ := by
  rw [← nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (sum_le_card_nsmul S _ κ fun x _ => h x)
  simp only [Pr, ← E_sum]; exact c.E_congr fun ω => by simp [ind]
lemma cost_le (o : Option V) (v : V) : (LinearAlgebraFacts.cost o v : ℝ) ≤ 2 := by unfold LinearAlgebraFacts.cost; split_ifs <;> norm_num
theorem line_le (c : Comp Ω) (Lv T : Ω → Prop) (ξ : Ω → K) (rt : Ω → Ω → Finset K) (vt : Ω → Ω → V) (vs : Ω → V)
    {κ δ : ℝ} (m : ℕ) (hm : 6 ≤ m) (κ0 : 0 ≤ κ) (δ1 : 1 ≤ δ) (hδ : ∀ a b, (#(rt a b) : ℝ) ≤ δ)
    (hκ : ∀ x, (c.Pr fun ω => ξ ω = x) ≤ κ)
    (ha : ∀ o ω, c.w o ≠ 0 → c.w ω ≠ 0 → T o → ξ ω ≠ ξ o → (T ω ↔ vt o ω = vs o))
    (hc : ∀ o ω ω', c.w o ≠ 0 → c.w ω ≠ 0 → c.w ω' ≠ 0 → T o → ¬ T ω → ¬ T ω' → ξ ω ≠ ξ o → ξ ω' ≠ ξ o →
      ξ ω' ≠ ξ ω → vt o ω' = vt o ω → ξ o ∈ rt ω ω') :
    (c.E fun o => ind (Lv o ∧ T o) * Em (c.loop Lv) m fun l => LinearAlgebraFacts.cost (lval ξ (ξ o) (vt o) l) (vs o)) ≤
      0.84 / (m - 2) * (c.Pr fun ω => Lv ω ∧ ¬ T ω) + δ * (m ^ 2 / 2) * κ := by
  set τ := c.Pr fun ω => Lv ω ∧ T ω with hτ
  have τ0 : 0 ≤ τ := c.Pr0 _
  have lp : ∀ P : Ω → Prop, c.Pr Lv * (c.loop Lv).Pr P = c.Pr fun ω => Lv ω ∧ P ω := fun P => by
    rw [Pr.eq_1 _ P, loop_E]; simp only [Pr, ind_and]
  have s0 := (c.loop Lv).Pr0 T; have s1 := (c.loop Lv).Pr1 T
  simp only [← Em_mul]
  rw [Em_comm]
  refine (Em_mono _ m (G := fun l => τ * (ind (nT T l = 0) + ind (nT T l = 1)) + (δ * (m ^ 2 / 2) * κ +
    (τ * ind (co T ξ l) + -κ * ind ¬ nT T l ≤ 1))) fun l len hl => ?_).trans ?_
  · have zf := (Pr_mem c ξ hκ (Za T rt l)).trans (mul_le_mul_of_nonneg_right (Za_card (by linarith) hδ l) κ0)
    have zt := (Pr_mem c ξ hκ (Zt T ξ l)).trans (mul_le_mul_of_nonneg_right (show (#(Zt T ξ l) : ℝ) ≤ 2 by
      exact_mod_cast (Zt_card l).trans (min_le_right _ _)) κ0)
    unfold Pr at zf zt hτ
    refine (c.E_mono' (g := fun o => ind (ξ o ∈ Za T rt l) + (ind (ξ o ∈ Zt T ξ l) + ind (Lv o ∧ T o) *
      (ind (nT T l = 0) + ind (nT T l = 1) + ind (co T ξ l)))) fun o ho => ?_).trans ?_
    · have := ind0 (ξ o ∈ Za T rt l); have := ind0 (ξ o ∈ Zt T ξ l); have := ind0 (co T ξ l)
      have := ind0 (nT T l = 0); have := ind0 (nT T l = 1)
      by_cases t : Lv o ∧ T o
      swap; · rw [ind_neg t]; linarith
      have ha' := fun ω h => ha o ω ho (loop_w (hl ω h)) t.2
      have hc' := fun ω h ω' h' => hc o ω ω' ho (loop_w (hl ω h)) (loop_w (hl ω' h')) t.2
      rw [ind_pos t, one_mul, one_mul]
      refine (lval_cost _ _ _ _).trans (add_le_add (ind_mono ?_) ?_)
      · rintro ⟨v, n, ω, h, ω', h', a, a', d, e, e'⟩
        have f : ¬ T ω := fun t => n (e.symm.trans ((ha' ω h a).1 t))
        have f' : ¬ T ω' := fun t => n (e'.symm.trans ((ha' ω' h' a').1 t))
        exact Za_mem h h' (fun c => d (congrArg ξ c)) f f' (hc' ω h ω' h' f f' a a' d (e'.trans e.symm))
          (hc' ω' h' ω h f' f a' a d.symm (e.trans e'.symm))
      · have := ind1 (¬ Twice ξ (ξ o) (vt o) l (vs o))
        by_cases n : nT T l ≤ 1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 n with e | e <;> rw [ind_pos e] <;> linarith
        by_cases y : ξ o ∈ Zt T ξ l
        · rw [ind_pos y]; linarith
        by_cases k : co T ξ l
        · rw [ind_pos k]; linarith
        obtain ⟨ω, h, ω', h', a, a', d, e, e'⟩ := two_true n y k
        rw [ind_neg (not_not.2 ⟨ω, h, ω', h', a, a', d, (ha' ω h a).1 e, (ha' ω' h' a').1 e'⟩)]; linarith
    · have m6 : (6:ℝ) ≤ m := by exact_mod_cast hm
      rw [E_add, E_add, E_mul', ← hτ]
      rw [len] at zf
      nlinarith [mul_le_mul_of_nonneg_left (ind1 (¬ nT T l ≤ 1)) κ0,
        mul_le_mul_of_nonneg_right (mul_le_mul δ1 m6 (by norm_num) (by linarith)) κ0]
  · have a := co_le (c.loop Lv) (T := T) (ξ := ξ) τ0 κ0 (fun x => by
      rw [hτ, ← lp, mul_right_comm, lp]
      exact mul_le_mul_of_nonneg_right ((c.Pr_mono fun ω a => a.2.2).trans (hκ x)) s0) m
    have d := mul_le_mul_of_nonneg_left (LinearAlgebraFacts.g_bound m hm _ s0 s1) (c.Pr0 Lv)
    have e : (c.loop Lv).Pr (fun ω => ¬ T ω) = 1 - (c.loop Lv).Pr T := by simp only [Pr, ind_not, E_sub, E_const]
    rw [Em_add, Em_add, Em_mul, Em_const, Em_add, A0_eq, A1_eq, ← lp fun ω => ¬ T ω, e]
    rw [← mul_assoc, lp] at d
    linarith
variable [Finite L] (D : Comp Ω) (t : ℝ) (Lv : Ω → Prop)
/-- a draw with the coin uniform on the line l: one run, time t -/
noncomputable def ld (cl : Ω → L) (l : L) : Comp Ω := (D.loop fun ω => cl ω = l).time t
lemma tower (cl : Ω → L) (F : L → Ω → ℝ) :
    (D.E fun ω => F (cl ω) ω) = D.E fun o => (ld D t cl (cl o)).E (F (cl o)) := by
  have e : ∀ g : L → Ω → ℝ, (D.E fun ω => g (cl ω) ω) = ∑ l ∈ U L, D.E fun ω => ind (cl ω = l) * g l ω :=
    fun g => by rw [← E_sum]; exact D.E_congr fun ω => by simp [ind]
  rw [e, e fun l _ => (ld D t cl l).E (F l)]
  exact sum_congr rfl fun l _ => by rw [E_mul', ← loop_E]; rfl
variable [Fintype Z] [Finite V] [Finite Wd] [Zero Wd]
/-- decoding with errors (2) and erasures (1), as a specification; 0 on failure -/
noncomputable def dec (ev : Wd → Z → V) (d : ℕ) (r : Z → Option V) : Wd :=
  if h : ∃ W, ∑ z, LinearAlgebraFacts.cost (r z) (ev W z) < d then h.choose else 0
lemma dec_eq {ev : Wd → Z → V} {d} (hd : ∀ W W', W ≠ W' → d ≤ #{z | ev W z ≠ ev W' z}) {r W}
    (h : ∑ z, LinearAlgebraFacts.cost (r z) (ev W z) < d) : dec ev d r = W := by
  by_contra n
  have a : ∑ z, LinearAlgebraFacts.cost (r z) (ev (dec ev d r) z) < d := by
    rw [dec, dif_pos ⟨W, h⟩]; exact Exists.choose_spec (p := fun W => ∑ z, LinearAlgebraFacts.cost (r z) (ev W z) < d) _
  have b := (card_nsmul_le_sum _ _ 2 fun z (hz : z ∈ ({z | ev (dec ev d r) z ≠ ev W z} : Finset Z)) =>
    LinearAlgebraFacts.cost_add (r z) _ _ (mem_filter.1 hz).2).trans (sum_le_sum_of_subset (subset_univ _))
  have := hd _ _ n
  rw [sum_add_distrib, smul_eq_mul] at b; omega
noncomputable def stage (cl : Z → Ω → L) (ξ : Ω → K) (m : ℕ) (ev : Wd → Z → V) (d : ℕ) (o : Ω)
    (vt : Z → Ω → V) : Comp Wd :=
  (pi fun z => rep ((ld D t (cl z) (cl z o)).loop Lv) m fun l => .pure (lval ξ (ξ o) (vt z) l)).map (dec ev d)
/-- the time of a stage does not depend on the votes -/
noncomputable def scost (cl : Z → Ω → L) (m : ℕ) (o : Ω) : ℝ := ∑ z, m * ((ld D t (cl z) (cl z o)).loop Lv).cost
lemma stage_cost (cl : Z → Ω → L) (ξ : Ω → K) (m) (ev : Wd → Z → V) (d o vt) :
    (stage D t Lv cl ξ m ev d o vt).cost = scost D t Lv cl m o := by
  simp [stage, scost, rep_cost, Em_const]
theorem scost_le (t0 : 0 ≤ t) (cl : Z → Ω → L) (m) :
    (D.E fun o => ind (Lv o) * scost D t Lv cl m o) ≤ Fintype.card Z * m * t := by
  simp only [scost, mul_sum, E_sum]
  refine (sum_le_card_nsmul _ _ (m * t) fun z _ => ?_).trans (by simp [mul_assoc])
  rw [tower D t (cl z) fun l o => ind (Lv o) * (m * ((ld D t (cl z) l).loop Lv).cost)]
  refine D.E_le fun o => ?_
  rw [E_mul', mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((loop_cost _ _).trans (cost_time _ t0).le) (by positivity)
theorem stage_le (T : Ω → Prop) (cl : Z → Ω → L) (ξ : Ω → K) (m : ℕ) (ev : Wd → Z → V) (d : ℕ)
    (vt : Ω → Z → Ω → V) (Ws : Ω → Wd) (rt : Ω → Ω → Finset K) {κ δ : ℝ} (hm : 6 ≤ m) (κ0 : 0 ≤ κ) (δ1 : 1 ≤ δ)
    (d0 : 0 < d) (hd : ∀ W W', W ≠ W' → d ≤ #{z | ev W z ≠ ev W' z}) (hδ : ∀ a b, (#(rt a b) : ℝ) ≤ δ)
    (hκ : ∀ z l x, (D.Pr fun ω => cl z ω = l ∧ ξ ω = x) ≤ (D.Pr fun ω => cl z ω = l) * κ)
    (ha : ∀ z o ω, cl z ω = cl z o → T o → ξ ω ≠ ξ o → (T ω ↔ vt o z ω = ev (Ws o) z))
    (hc : ∀ z o ω ω', cl z ω = cl z o → cl z ω' = cl z o → T o → ¬ T ω → ¬ T ω' → ξ ω ≠ ξ o → ξ ω' ≠ ξ o →
      ξ ω' ≠ ξ ω → vt o z ω' = vt o z ω → ξ o ∈ rt ω ω') :
    (D.E fun o => ind (Lv o ∧ T o) * (stage D t Lv cl ξ m ev d o (vt o)).Pr (· ≠ Ws o)) ≤
      Fintype.card Z / d * (0.84 / (m - 2) * (D.Pr fun ω => Lv ω ∧ ¬ T ω) + δ * (m ^ 2 / 2) * κ) := by
  have d0' : (0:ℝ) < d := by exact_mod_cast d0
  refine (D.E_mono (g := fun o => (∑ z, ind (Lv o ∧ T o) * Em ((ld D t (cl z) (cl z o)).loop Lv) m fun l =>
    LinearAlgebraFacts.cost (lval ξ (ξ o) (vt o z) l) (ev (Ws o) z)) * (d:ℝ)⁻¹) fun o => ?_).trans ?_
  · rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (ind0 _)
    rw [stage, Pr, E_map]
    refine (E_mono _ (g := fun r => (∑ z, (LinearAlgebraFacts.cost (r z) (ev (Ws o) z) : ℝ)) * (d:ℝ)⁻¹) fun r => ?_).trans (le_of_eq ?_)
    · by_cases n : dec ev d r ≠ Ws o
      · rw [ind_pos n, ← div_eq_mul_inv, one_le_div d0']
        exact_mod_cast not_lt.1 fun h => n (dec_eq hd h)
      · rw [ind_neg n]; positivity
    · rw [E_mul', E_sum]
      congr 1
      exact sum_congr rfl fun z _ => by
        rw [pi_one _ z fun a => (LinearAlgebraFacts.cost a (ev (Ws o) z) : ℝ), rep_E]; simp
  · rw [E_mul', E_sum, div_mul_eq_mul_div, div_eq_mul_inv, ← nsmul_eq_mul, ← card_univ]
    refine mul_le_mul_of_nonneg_right (sum_le_card_nsmul _ _ _ fun z _ => ?_) (by positivity)
    rw [tower D t (cl z) fun l o => ind (Lv o ∧ T o) * Em ((ld D t (cl z) l).loop Lv) m fun l =>
      LinearAlgebraFacts.cost (lval ξ (ξ o) (vt o z) l) (ev (Ws o) z), Pr, tower D t (cl z) fun _ ω => ind (Lv ω ∧ ¬ T ω),
      ← E_mul, add_comm, ← E_cadd]
    refine D.E_mono' fun o1 h1 => ?_
    have p : 0 < D.Pr fun ω => cl z ω = cl z o1 := E_pos _ (fun _ => ind0 _) h1 (by simp)
    have s : ∀ ω, (ld D t (cl z) (cl z o1)).w ω ≠ 0 → cl z ω = cl z o1 := fun ω h => loop_supp D p.ne' h
    rw [add_comm]
    refine line_le _ Lv T ξ rt (fun o => vt o z) (fun o => ev (Ws o) z) m hm κ0 δ1 hδ (fun x => ?_)
      (fun o ω a b => ha z o ω ((s _ b).trans (s _ a).symm))
      fun o ω ω' a b c => hc z o ω ω' ((s _ b).trans (s _ a).symm) ((s _ c).trans (s _ a).symm)
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hκ z _ x)) p
    exact (D.loop_E _ _).trans (by simp only [Pr, ind_and])
end FiniteLaws
