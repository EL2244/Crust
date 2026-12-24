import Mathlib
import AnchoredLineReader
import ReaderTrialCounts

open Classical Finset

namespace RawDrawReader
open ReaderTrials
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {Ω : Type*} [Fintype Ω] {C : Type*}

/-! ### raw draws -/
lemma ex_fn (w : Ω → ℝ) (n : ℕ) : ∀ f : List Ω → ℝ,
    Ex w n f = AnchoredLines.Ex w n (fun r => f (List.ofFn r)) := by
  induction n with
  | zero => intro f; simp [Ex, AnchoredLines.Ex]
  | succ n ih => intro f; rw [AnchoredLines.Ex_succ, Ex]; simp [ih, List.ofFn_succ]

/-- the first m entries of a list, if there are m -/
def hd (m : ℕ) (l : List Ω) : Option (Fin m → Ω) :=
  if h : m ≤ l.length then some (fun i => l[i.1]'(lt_of_lt_of_le i.2 h)) else none

/-- the first m useful draws among n raw draws, if there are m -/
noncomputable def first (U : Ω → Prop) (m : ℕ) {n : ℕ} (r : Fin n → Ω) : Option (Fin m → Ω) :=
  hd m ((List.ofFn r).filter (fun ω => U ω))

lemma first_some (U : Ω → Prop) (m : ℕ) {n : ℕ} (r : Fin n → Ω) (s : Fin m → Ω) :
    ind (first U m r = some s) = kept U m (fun l => ind (l = List.ofFn s)) (List.ofFn r) := by
  unfold first kept
  generalize (List.ofFn r).filter (fun ω => U ω) = l
  unfold hd
  split_ifs with h
  · congr 1
    apply propext
    rw [Option.some_inj]
    constructor
    · rintro rfl
      apply List.ext_getElem <;> simp [h]
    · intro e
      funext i
      have : (l.take m)[i.1]'(by simp [h]) = (List.ofFn s)[i.1]'(by simp) := by simp only [e]
      simpa using this
  · simp [ind]

lemma first_none (U : Ω → Prop) (m : ℕ) {n : ℕ} (r : Fin n → Ω) :
    ind (first U m r = none) = 1 + (-1) * kept U m (fun _ => 1) (List.ofFn r) := by
  unfold first kept hd
  split_ifs with h <;> simp [ind]

lemma law_some {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (U : Ω → Prop) (hP : mass w U ≠ 0)
    (n m : ℕ) (s : Fin m → Ω) :
    ∑ r : Fin n → Ω, (∏ i, w (r i)) * ind (first U m r = some s) ≤ ∏ i, condOn w U (s i) := by
  have e := useful_iid h1 U hP n m (fun l => ind (l = List.ofFn s))
  rw [ex_fn w n (kept U m fun l => ind (l = List.ofFn s)), ex_fn (condOn w U)] at e
  have e2 : AnchoredLines.Ex (condOn w U) m (fun r => ind (List.ofFn r = List.ofFn s)) = ∏ i, condOn w U (s i) := by
    simp [AnchoredLines.Ex, ind, List.ofFn_inj]
  rw [e2] at e
  simp only [first_some]
  refine le_of_eq_of_le e (mul_le_of_le_one_left (prod_nonneg fun i _ => ?_) ?_)
  · unfold condOn; split_ifs; exacts [div_nonneg (hw _) (mass_nonneg hw _), le_rfl]
  · rw [← Ex_const h1 1 n]
    refine Ex_mono hw n _ _ fun l _ => ?_
    unfold kept; split_ifs <;> simp [Ex_const h1]

lemma law_none {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (U : Ω → Prop)
    (n m : ℕ) (hn : 0 < n) :
    mass w U * ∑ r : Fin n → Ω, (∏ i, w (r i)) * ind (first U m r = none) ≤ m / n := by
  have e := Ex_affine h1 1 (-1) n (kept U m fun _ => 1)
  rw [ex_fn] at e
  simp only [first_none]
  have e' : ∑ r : Fin n → Ω, (∏ i, w (r i)) * (1 + (-1) * kept U m (fun _ => 1) (List.ofFn r)) = _ := e
  rw [e', le_div_iff₀ (by exact_mod_cast hn)]
  have := cap_small hw h1 U n m
  linarith

lemma cond_eq {ν : Ω → ℝ} (cls : Ω → C) (U : Ω → Prop) (c : C)
    (hP : mass ν (fun ω => cls ω = c) ≠ 0) (ω : Ω) :
    condOn (line ν cls c) U ω = AnchoredLines.cond ν U cls c ω := by
  have : ∑ ω', ν ω' * AnchoredLines.ind (cls ω' = c ∧ U ω') = mass ν (fun ω => cls ω = c ∧ U ω) := by
    refine sum_congr rfl fun ω _ => ?_
    by_cases a : cls ω = c ∧ U ω <;> simp [AnchoredLines.ind, a]
  rw [condOn, mass_line, AnchoredLines.cond, this, line, condOn]
  by_cases a : cls ω = c <;> by_cases b : U ω <;> simp [AnchoredLines.ind, a, b, div_div_div_cancel_right₀ hP]

lemma ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

section Bounds
variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J] [DecidableEq J] {k : ℕ}

/-- Pr[anchor needed and true, the reader does not return om] for the reader on RAW draws: for each direction j,
n draws iid from ν conditioned on the coset a0 + A u_j only (independent over j); line j gives its
output out j ω0 (R j). -/
noncomputable def rawFail (ν : Ω → ℝ) (U : Ω → Prop)
    (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F) (z : J → F) (n : ℕ)
    (out : J → Ω → (Fin n → Ω) → Option V) (dec : (J → Option V) → Option (Fin k → V)) (om : Fin k → V) : ℝ :=
  ∑ ω0, ν ω0 * ind (U ω0 ∧ sg ω0 = AnchoredLines.Enc (a ω0) om) *
    ∑ R : J → Fin n → Ω,
      (∏ j, ∏ i, line ν (fun ω => AnchoredLines.coset A (AnchoredLines.dir k (z j)) (a ω)) (AnchoredLines.coset A (AnchoredLines.dir k (z j)) (a ω0)) (R j i))
        * ind (dec (fun j => out j ω0 (R j)) ≠ some om)

theorem raw_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) (U : Ω → Prop)
    (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F) (z : J → F) (m n : ℕ) (hn : 0 < n)
    (sel : J → Ω → (Fin m → Ω) → Option V) (out : J → Ω → (Fin n → Ω) → Option V)
    (ho : ∀ j ω0 r s, first U m r = some s → out j ω0 r = sel j ω0 s)
    (dec : (J → Option V) → Option (Fin k → V)) (om : Fin k → V) :
    rawFail ν U a sg A z n out dec om ≤
      AnchoredLines.failMass ν U a sg A z m sel dec om + Fintype.card J * (m / n) := by
  set cls : ∀ j, Ω → _ := fun j ω => AnchoredLines.coset A (AnchoredLines.dir k (z j)) (a ω) with hcls
  have cap : ∑ ω0, ∑ j, ν ω0 * ind (U ω0) *
      ∑ r : Fin n → Ω, (∏ i, line ν (cls j) (cls j ω0) (r i)) * ind (first U m r = none)
      ≤ Fintype.card J * ((m:ℝ) / n) := by
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (m:ℝ)/n) fun j _ => ?_).trans (by simp)
    exact entry hν h1 (cls j) U _ _ (by positivity) fun ω0 h _ =>
      law_none (line_nonneg hν _ _) (line_sum hν (cls j) ω0 h) U n m hn
  refine le_trans ?_ (add_le_add_right cap _)
  unfold rawFail AnchoredLines.failMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω0 _ => ?_
  have hW : ∀ j (r : Fin n → Ω), 0 ≤ ∏ i, line ν (cls j) (cls j ω0) (r i) :=
    fun j r => prod_nonneg fun _ _ => line_nonneg hν _ _ _
  rcases (hν ω0).eq_or_lt with h | h
  · simp [← h]
  by_cases ht : U ω0 ∧ sg ω0 = AnchoredLines.Enc (a ω0) om
  swap
  · rw [AnchoredLines.ind_neg ht, show ind (U ω0 ∧ sg ω0 = AnchoredLines.Enc (a ω0) om) = 0 by simp only [ind, ht, ite_false]]
    simp only [mul_zero, zero_mul, zero_add]
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg h.le (ind_nn _))
      (sum_nonneg fun r _ => mul_nonneg (hW j r) (ind_nn _))
  rw [AnchoredLines.ind_pos ht, show ind (U ω0 ∧ sg ω0 = AnchoredLines.Enc (a ω0) om) = 1 by simp only [ind, ht, and_self, ite_true],
    show ind (U ω0) = 1 by simp only [ind, ht.1, ite_true], ← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hs := fun j => line_sum hν (cls j) ω0 h
  have hP : ∀ j, 0 < mass ν (fun ω => cls j ω = cls j ω0) :=
    fun j => lt_of_lt_of_le h (le_mass hν (fun ω => cls j ω = cls j ω0) ω0 rfl)
  have hPU : ∀ j, mass (line ν (cls j) (cls j ω0)) U ≠ 0 := by
    intro j; rw [mass_line]
    exact (div_pos (lt_of_lt_of_le h (le_mass hν (fun ω => cls j ω = cls j ω0 ∧ U ω) ω0 ⟨rfl, ht.1⟩)) (hP j)).ne'
  have pt : ∀ R : J → Fin n → Ω, ind (dec (fun j => out j ω0 (R j)) ≠ some om) ≤
      ∑ S : J → Fin m → Ω, (∏ j, ind (first U m (R j) = some (S j))) *
        AnchoredLines.ind (dec (fun j => sel j ω0 (S j)) ≠ some om) + ∑ j, ind (first U m (R j) = none) := by
    intro R
    have n1 : ∀ S : J → Fin m → Ω, 0 ≤ (∏ j, ind (first U m (R j) = some (S j))) *
        AnchoredLines.ind (dec (fun j => sel j ω0 (S j)) ≠ some om) :=
      fun S => mul_nonneg (prod_nonneg fun _ _ => ind_nn _) (AnchoredLines.ind_nonneg _)
    by_cases hx : ∃ j, first U m (R j) = none
    · obtain ⟨j, hj⟩ := hx
      have := single_le_sum (f := fun j => ind (first U m (R j) = none)) (fun _ _ => ind_nn _) (mem_univ j)
      simp only [hj, show ind ((none : Option (Fin m → Ω)) = none) = 1 by simp [ind], show ind True = 1 by simp [ind]] at this
      have a1 : ind (dec (fun j => out j ω0 (R j)) ≠ some om) ≤ 1 := AnchoredLines.ind_le_one _
      linarith [sum_nonneg (s := univ) fun S _ => n1 S]
    · have : ∀ j, ∃ s, first U m (R j) = some s := fun j =>
        Option.ne_none_iff_exists'.1 fun e => hx ⟨j, e⟩
      choose S hS using this
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nn _))
      refine le_trans (le_of_eq ?_) (single_le_sum (fun S _ => n1 S) (mem_univ S))
      simp [hS, fun j => ho j ω0 _ _ (hS j), ind, AnchoredLines.ind]
  refine (sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (pt R) (prod_nonneg fun j _ => hW j _)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_sum]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [sum_comm]
    refine sum_le_sum fun S _ => ?_
    simp only [← mul_assoc, ← sum_mul, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (AnchoredLines.ind_nonneg _)
    have := Finset.prod_univ_sum (fun _ : J => (univ : Finset (Fin n → Ω)))
      (fun j r => (∏ i, line ν (cls j) (cls j ω0) (r i)) * ind (first U m r = some (S j)))
    rw [Fintype.piFinset_univ] at this
    refine le_of_eq_of_le this.symm (prod_le_prod₀ (fun j _ => sum_nonneg fun r _ => mul_nonneg (hW j r) (ind_nn _)) fun j _ => ?_)
    refine (law_some (line_nonneg hν _ _) (hs j) U (hPU j) n m (S j)).trans (le_of_eq ?_)
    exact prod_congr rfl fun i _ => cond_eq (cls j) U _ (hP j).ne' _
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    exact AnchoredLines.marginal (fun j (r : Fin n → Ω) => ∏ i, line ν (cls j) (cls j ω0) (r i))
      (fun j => AnchoredLines.sum_w (hs j) n) j (fun r => ind (first U m r = none))

/-- failure bound for the reader on raw draws, cap n per line, μ as in get_fail_bound'. -/
theorem get_fail_raw (hk : 0 < k) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1)
    (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F)
    (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k)
    (M : ∀ j, ((Fin k → F) ⧸ AnchoredLines.lineGrp A (AnchoredLines.dir k (z j))) → ℝ)
    (hM : ∀ j p, ∑ ω, ν ω * AnchoredLines.ind (a ω = p) ≤ M j (AnchoredLines.coset A (AnchoredLines.dir k (z j)) p))
    (μ : ℝ) (hμ : ∀ j, ∑ l ∈ univ.image (fun ω => AnchoredLines.coset A (AnchoredLines.dir k (z j)) (a ω)), M j l ≤ μ)
    {m : ℕ} (hm : 6 ≤ m) (n : ℕ) (hn : 0 < n) (sel : J → Ω → (Fin m → Ω) → Option V)
    (hs : ∀ j, AnchoredLines.Sel (fun ω => a ω ⟨0, hk⟩) sg (sel j)) (out : J → Ω → (Fin n → Ω) → Option V)
    (ho : ∀ j ω0 r s, first U m r = some s → out j ω0 r = sel j ω0 s)
    (dec : (J → Option V) → Option (Fin k → V)) (hd : AnchoredLines.Dec z dec) (om : Fin k → V) :
    rawFail ν U a sg A z n out dec om
      ≤ 1.68/((m:ℝ)-2) * (∑ ω, ν ω * AnchoredLines.ind (U ω ∧ ¬ sg ω = AnchoredLines.Enc (a ω) om)) + 2.5 * m^2 * μ
        + 2 * k * (m / n) := by
  have := raw_le hν h1 U a sg A z m n hn sel out ho dec om
  rw [hJ] at this; push_cast at this
  exact this.trans (add_le_add_left
    (AnchoredLines.get_fail_bound' hk hν U a sg A z hz hJ M hM μ hμ hm sel hs dec hd om) _)

/-! the concrete line rule: first confirmed slope, with early stop -/
noncomputable def slope (pos : Ω → F) (sg : Ω → V) (ω0 ω : Ω) : V := (pos ω - pos ω0)⁻¹ • (sg ω - sg ω0)
def Mt (pos : Ω → F) (sg : Ω → V) (ω0 ω ω' : Ω) : Prop :=
  pos ω ≠ pos ω0 ∧ pos ω' ≠ pos ω0 ∧ pos ω ≠ pos ω' ∧ slope pos sg ω0 ω = slope pos sg ω0 ω'
/-- stop at the first useful draw matching an earlier one and output its slope;
erase after m useful draws or at the end of the stream -/
noncomputable def run (U : Ω → Prop) (pos : Ω → F) (sg : Ω → V) (ω0 : Ω) : List Ω → ℕ → List Ω → Option V
  | _, 0, _ => none
  | _, _+1, [] => none
  | seen, m+1, ω :: l => if U ω then
      (if ∃ ω' ∈ seen, Mt pos sg ω0 ω ω' then some (slope pos sg ω0 ω) else run U pos sg ω0 (ω :: seen) m l)
      else run U pos sg ω0 seen (m+1) l

lemma run_filter (U : Ω → Prop) (pos : Ω → F) (sg : Ω → V) (ω0 : Ω) : ∀ (l seen : List Ω) m,
    run U pos sg ω0 seen m l = run (fun _ => True) pos sg ω0 seen m ((l.filter (fun ω => U ω)).take m) := by
  intro l; induction l with
  | nil => intro seen m; cases m <;> simp [run]
  | cons ω l ih =>
    intro seen m
    cases m with
    | zero => simp [run]
    | succ m =>
      by_cases h : U ω
      · simp only [run, h, ite_true, List.filter_cons, decide_true, List.take_succ_cons, ih]
      · simp only [run, h, ite_false, List.filter_cons, decide_false, Bool.false_eq_true, ih]

lemma run_some (pos : Ω → F) (sg : Ω → V) (ω0 : Ω) (v : V) : ∀ (l seen : List Ω) m,
    run (fun _ => True) pos sg ω0 seen m l = some v →
      ∃ ω ω', (ω ∈ seen ∨ ω ∈ l) ∧ (ω' ∈ seen ∨ ω' ∈ l) ∧ Mt pos sg ω0 ω ω' ∧ slope pos sg ω0 ω = v := by
  intro l; induction l with
  | nil => intro seen m; cases m <;> simp [run]
  | cons ω l ih =>
    intro seen m
    cases m with
    | zero => simp [run]
    | succ m =>
      simp only [run, ite_true]
      split_ifs with h
      · intro e; obtain ⟨ω', h1, h2⟩ := h
        exact ⟨ω, ω', by simp, Or.inl h1, h2, Option.some.inj e⟩
      · intro e; obtain ⟨x, y, h1, h2, h3⟩ := ih _ _ e
        simp only [List.mem_cons] at h1 h2 ⊢
        exact ⟨x, y, by tauto, by tauto, h3⟩

lemma run_none (pos : Ω → F) (sg : Ω → V) (ω0 : Ω) : ∀ (l seen : List Ω) m, l.length ≤ m →
    (∀ x ∈ seen, ∀ y ∈ seen, ¬ Mt pos sg ω0 x y) → run (fun _ => True) pos sg ω0 seen m l = none →
      ∀ x y, (x ∈ seen ∨ x ∈ l) → (y ∈ seen ∨ y ∈ l) → ¬ Mt pos sg ω0 x y := by
  intro l; induction l with
  | nil => intro seen m _ h _ x y hx hy; exact h x (by simpa using hx) y (by simpa using hy)
  | cons ω l ih =>
    intro seen m hl hs
    cases m with
    | zero => simp at hl
    | succ m =>
      simp only [run, ite_true]
      split_ifs with h
      · simp
      · intro e x y hx hy
        refine ih (ω :: seen) m (by simpa using hl) ?_ e x y ?_ ?_
        · intro x hx y hy hM
          rcases List.mem_cons.1 hx with e1 | hx <;> rcases List.mem_cons.1 hy with e2 | hy
          · exact hM.2.2.1 (by rw [e1, e2])
          · exact h ⟨y, hy, e1 ▸ hM⟩
          · exact h ⟨x, hx, e2 ▸ ⟨hM.2.1, hM.1, hM.2.2.1.symm, hM.2.2.2.symm⟩⟩
          · exact hs x hx y hy hM
        · simp only [List.mem_cons] at hx ⊢; tauto
        · simp only [List.mem_cons] at hy ⊢; tauto

lemma slope_iff (pos : Ω → F) (sg : Ω → V) (ω0 ω : Ω) (h : pos ω ≠ pos ω0) (v : V) :
    slope pos sg ω0 ω = v ↔ sg ω - sg ω0 = (pos ω - pos ω0) • v := by
  unfold slope; exact inv_smul_eq_iff₀ (sub_ne_zero.2 h)

lemma run_sel (pos : Ω → F) (sg : Ω → V) (m : ℕ) :
    AnchoredLines.Sel pos sg (fun ω0 (s : Fin m → Ω) => run (fun _ => True) pos sg ω0 [] m (List.ofFn s)) := by
  intro ω0 s
  constructor
  · intro v e
    obtain ⟨x, y, h1, h2, h3, h4⟩ := run_some pos sg ω0 v _ _ _ e
    simp only [List.not_mem_nil, false_or, List.mem_ofFn] at h1 h2
    obtain ⟨i, rfl⟩ := h1; obtain ⟨i', rfl⟩ := h2
    exact ⟨i, i', h3.1, h3.2.1, h3.2.2.1, (slope_iff _ _ _ _ h3.1 v).1 h4,
      (slope_iff _ _ _ _ h3.2.1 v).1 (h3.2.2.2.symm.trans h4)⟩
  · rintro e v ⟨i, i', a, b, c, d, f⟩
    exact run_none pos sg ω0 _ [] m (by simp) (by simp) e (s i) (s i') (by simp) (by simp)
      ⟨a, b, c, ((slope_iff _ _ _ _ a v).2 d).trans ((slope_iff _ _ _ _ b v).2 f).symm⟩

/-- failure bound for the concrete reader: raw draws, first confirmed slope, early stop, cap n per line. -/
theorem get_fail_concrete (hk : 0 < k) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1)
    (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F)
    (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k)
    (M : ∀ j, ((Fin k → F) ⧸ AnchoredLines.lineGrp A (AnchoredLines.dir k (z j))) → ℝ)
    (hM : ∀ j p, ∑ ω, ν ω * AnchoredLines.ind (a ω = p) ≤ M j (AnchoredLines.coset A (AnchoredLines.dir k (z j)) p))
    (μ : ℝ) (hμ : ∀ j, ∑ l ∈ univ.image (fun ω => AnchoredLines.coset A (AnchoredLines.dir k (z j)) (a ω)), M j l ≤ μ)
    {m : ℕ} (hm : 6 ≤ m) (n : ℕ) (hn : 0 < n)
    (dec : (J → Option V) → Option (Fin k → V)) (hd : AnchoredLines.Dec z dec) (om : Fin k → V) :
    rawFail ν U a sg A z n (fun _ ω0 r => run U (fun ω => a ω ⟨0, hk⟩) sg ω0 [] m (List.ofFn r)) dec om
      ≤ 1.68/((m:ℝ)-2) * (∑ ω, ν ω * AnchoredLines.ind (U ω ∧ ¬ sg ω = AnchoredLines.Enc (a ω) om)) + 2.5 * m^2 * μ
        + 2 * k * (m / n) := by
  refine get_fail_raw hk hν h1 U a sg A z hz hJ M hM μ hμ hm n hn _ (fun _ => run_sel _ sg m) _ ?_ dec hd om
  intro j ω0 r s e
  have := first_some U m r s
  rw [run_filter]
  have e2 : ((List.ofFn r).filter (fun ω => U ω)).take m = List.ofFn s := by
    by_contra hne
    unfold kept at this
    split_ifs at this <;> simp [ind, e, hne] at this
  rw [e2]
end Bounds
end RawDrawReader
#print axioms RawDrawReader.raw_le
#print axioms RawDrawReader.get_fail_raw
#print axioms RawDrawReader.get_fail_concrete
