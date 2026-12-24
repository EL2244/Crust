import QuantumEngine.NearCommutingProjectors
/-! Queries in layers, with a budget for one set of points: frames and the fork lemma with labels. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
/-- A program with q layers.  U_t acts on A.  Layer t+1 acts on A, controlled by the cells, and on a basis state a
it reads the cells in asks t a only.  Cells start in the uniform state. -/
structure Lay (A Pt Val : Type) [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] where
  q : ℕ
  u : ℕ → Matrix A A ℂ
  o : ℕ → (Pt → Val) → Matrix A A ℂ
  asks : ℕ → A → Finset Pt
  loc : ∀ t g z v a a', z ∉ asks t a' → o t (Function.update g z v) a a' = o t g a a'
  uniU : ∀ t, Uni (ctrl fun _ : Pt → Val => u t)
  uniO : ∀ t, Uni (ctrl (o t))
  init : Sp A Pt Val
  unit : ‖init‖ = 1
  unif : ∀ a g g', init (a, g) = init (a, g')
namespace Lay
variable (𝒜 : Lay A Pt Val)
def U (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := ctrl fun _ => 𝒜.u t
def O (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := ctrl (𝒜.o t)
/-- The final state φ. -/
def φ : Sp A Pt Val := At 𝒜.U 𝒜.O 𝒜.q 0 (𝒜.U 0 𝒜.init)
theorem φ_norm : ‖𝒜.φ‖ ^ 2 = 1 := by
  have u : Uni (At 𝒜.U 𝒜.O 𝒜.q 0) := run_uni 𝒜.uniU 𝒜.uniO _ _
  have u0 : Uni (𝒜.U 0) := 𝒜.uniU 0
  rw [φ, u.norm, u0.norm, 𝒜.unit, one_pow]
theorem query_cell (t : ℕ) (z : Pt) (m : Matrix Val Val ℂ) :
    cell z m * 𝒜.O t * (1 - pj fun b => z ∈ 𝒜.asks t b.1) = 𝒜.O t * cell z m * (1 - pj fun b => z ∈ 𝒜.asks t b.1) := by
  ext x b
  simp only [O, Module.End.mul_apply, cell_ap, ctrl_ap, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases k : z ∈ 𝒜.asks t a
  · simp [pj_ap, k]
  · rw [𝒜.loc _ _ _ _ _ _ k]; ring
theorem init_unif [Nonempty Val] (z : Pt) : cell z (avg univ) 𝒜.init = 𝒜.init := by
  ext b
  have c : (Fintype.card Val : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cell_ap, avg, Matrix.of_apply, fun v => 𝒜.unif b.1 (Function.update b.2 z v) b.2]
  simp [← mul_assoc, c]
end Lay
/-- Flags.  cl t is the register of layer t+1: none if the flag is unset, else a set of addresses.  That layer and all
later operations are diagonal in it.  On φ at most d flags are unset. -/
structure Flags (𝒜 : Lay A Pt Val) (d : ℕ) where
  cl : ℕ → A → Option (Finset Pt)
  diag : ∀ i t, i ≤ t → t < 𝒜.q → ∀ v, Commute (pj fun b : Bas A Pt Val => cl i b.1 = v) (𝒜.O t) ∧
    Commute (pj fun b : Bas A Pt Val => cl i b.1 = v) (𝒜.U (t + 1))
  unset : ∀ b, 𝒜.φ b ≠ 0 → ((range 𝒜.q).filter fun t => cl t b.1 = none).card ≤ d
namespace Flags
variable {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d)
/-- A set flag tells whether the layer asks z. -/
def Use (z : Pt) : Prop := ∀ t a s, L.cl t a = some s → (z ∈ 𝒜.asks t a ↔ z ∈ s)
def Hit (z : Pt) (t : ℕ) (a : A) : Prop := ∃ s, L.cl t a = some s ∧ z ∈ s
def No (z : Pt) (t : ℕ) (a : A) : Prop := ∀ i < t, ¬ L.Hit z i a
def Fi (z : Pt) (t : ℕ) (a : A) : Prop := L.No z t a ∧ L.Hit z t a
/-- The budget for the points in 𝒵.  Set flags are true on 𝒵; layer t+1 asks at most wd t points of 𝒵, Q in all;
on φ the layers with unset flag have widths of sum at most q, and those with set flag ask at most qc points of 𝒵. -/
structure Bud (𝒵 : Finset Pt) (q qc Q : ℕ) : Prop where
  use : ∀ z ∈ 𝒵, L.Use z
  wd : ∃ wd : ℕ → ℕ, (∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ wd t) ∧ ∑ t ∈ range 𝒜.q, wd t ≤ Q ∧
    ∀ b, 𝒜.φ b ≠ 0 → ∑ t ∈ (range 𝒜.q).filter fun t => L.cl t b.1 = none, wd t ≤ q
  few : ∀ b, 𝒜.φ b ≠ 0 → (𝒵.filter fun z => ∃ t < 𝒜.q, L.Hit z t b.1).card ≤ qc
def Qu (n t : ℕ) (a : A) : Prop := L.cl t a = none ∧ ((range t).filter fun i => L.cl i a = none).card = n
/-- The event that names query t+1 in a frame, and the time to which the frame rewinds. -/
def Ev (z : Pt) : Option (Fin d × Bool) → ℕ → A → Prop
  | none => L.Fi z
  | some x => L.Qu x.1
def tm : Option (Fin d × Bool) → ℕ → ℕ
  | some (_, true), t => t + 1
  | _, t => t
def N (z : Pt) (τ : Option (Fin d × Bool)) (i : Option (Fin 𝒜.q)) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  pj fun b => i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1
def W (𝒜 : Lay A Pt Val) (τ : Option (Fin d × Bool)) (i : Option (Fin 𝒜.q)) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  i.elim 1 fun t => At 𝒜.U 𝒜.O 𝒜.q (tm τ t)
theorem At_comm {p : A → Prop} {t t' : ℕ} (h : t ≤ t') (hp : ∀ a a', (∀ i < t + 1, L.cl i a = L.cl i a') → p a → p a') :
    Commute (pj fun b : Bas A Pt Val => p b.1) (At 𝒜.U 𝒜.O 𝒜.q t') :=
  com_dep (fun i b => L.cl i b.1) (t + 1) (fun i hi v => run_comm' _ _ fun s a b => L.diag i s (by omega) (by omega) v)
    fun b b' => hp b.1 b'.1
theorem No_dep (z : Pt) (t : ℕ) (a a' : A) (e : ∀ i < t, L.cl i a = L.cl i a') (h : L.No z t a) : L.No z t a' :=
  fun i hi k => h i hi (by rwa [Hit, e i hi])
theorem Hit_dep (z : Pt) (t : ℕ) (a a' : A) (e : ∀ i < t + 1, L.cl i a = L.cl i a') (h : L.Hit z t a) : L.Hit z t a' := by
  rwa [Hit, ← e t (by omega)]
theorem Qu_dep (n t : ℕ) (a a' : A) (e : ∀ i < t + 1, L.cl i a = L.cl i a') (h : L.Qu n t a) : L.Qu n t a' :=
  ⟨e t (by omega) ▸ h.1, by
    rw [← h.2]; congr 1
    exact Finset.filter_congr fun i hi => by rw [e i (by have := mem_range.1 hi; omega)]⟩
theorem Qu_lt {n n' t t' : ℕ} {a : A} (h : L.Qu n t a) (e : ((range t').filter fun i => L.cl i a = none).card ≤ n')
    (lt : t < t') : n < n' := by
  refine lt_of_lt_of_le (h.2 ▸ Finset.card_lt_card ⟨Finset.filter_subset_filter _ (range_subset_range.2 lt.le), fun s => ?_⟩) e
  simpa using (mem_filter.1 (s (mem_filter.2 ⟨mem_range.2 lt, h.1⟩))).1
theorem Ev_uniq {z : Pt} {τ : Option (Fin d × Bool)} {t t' : ℕ} {a : A} (h : L.Ev z τ t a) (h' : L.Ev z τ t' a) : t = t' := by
  rcases lt_trichotomy t t' with l | l | l
  · cases τ; exacts [absurd h.2 (h'.1 t l), absurd (L.Qu_lt h h'.2.le l) (lt_irrefl _)]
  · exact l
  · cases τ; exacts [absurd h'.2 (h.1 t' l), absurd (L.Qu_lt h' h.2.le l) (lt_irrefl _)]
theorem N_uq (z : Pt) (τ : Option (Fin d × Bool)) (i j : Option (Fin 𝒜.q)) (b : Bas A Pt Val)
    (h : i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1)
    (k : j.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1) : i = j := by
  cases i <;> cases j
  exacts [rfl, absurd k (h _), absurd h (k _), congrArg some (Fin.ext (L.Ev_uniq h k))]
theorem N_orth (z : Pt) (τ : Option (Fin d × Bool)) : Orth (L.N z τ) := pj_orth (L.N_uq z τ)
theorem N_sum (z : Pt) (τ : Option (Fin d × Bool)) : ∑ i, L.N z τ i = 1 :=
  (pj_sum univ fun i _ j _ => L.N_uq z τ i j).trans (pj_true fun b => by
    by_cases h : ∃ t : Fin 𝒜.q, L.Ev z τ t b.1
    · exact ⟨some h.choose, mem_univ _, h.choose_spec⟩
    · exact ⟨none, mem_univ _, not_exists.1 h⟩)
theorem N_W (z : Pt) (τ : Option (Fin d × Bool)) (i : Option (Fin 𝒜.q)) : L.N z τ i * W 𝒜 τ i = W 𝒜 τ i * L.N z τ i := by
  cases i with
  | none => exact Commute.one_right _
  | some t =>
    refine L.At_comm (p := L.Ev z τ t) (t := t) (by rcases τ with _ | ⟨_, _ | _⟩ <;> simp [tm]) fun a a' e h => ?_
    cases τ
    exacts [⟨L.No_dep z t a a' (fun i hi => e i (by omega)) h.1, L.Hit_dep z t a a' e h.2⟩, L.Qu_dep _ _ a a' e h]
theorem W_uni (τ : Option (Fin d × Bool)) (i : Option (Fin 𝒜.q)) : Uni (W 𝒜 τ i) := by
  cases i; exacts [Uni.one, run_uni 𝒜.uniU 𝒜.uniO _ _]
/-- I_(t+1): layer t+1 asks z. -/
def It (𝒜 : Lay A Pt Val) (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  fr (At 𝒜.U 𝒜.O 𝒜.q t) (pj fun b => z ∈ 𝒜.asks t b.1)
def y (z : Pt) (n t : ℕ) : Sp A Pt Val :=
  pj (fun b => L.Qu n t b.1) (pj (fun b => L.No z (t + 1) b.1) (It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)))
theorem y_sum {z : Pt} (us : L.Use z) {t : ℕ} (ht : t < 𝒜.q) :
    ∑ n : Fin d, L.y z n t = It 𝒜 z t (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ) := by
  have u : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
  have cN := L.At_comm (t' := t) le_rfl (L.No_dep z (t + 1))
  have cM := L.At_comm (t' := t) (p := fun a => L.No z (t + 1) a ∧ L.cl t a = none) le_rfl
    fun a a' e h => ⟨L.No_dep z _ a a' e h.1, e t (by omega) ▸ h.2⟩
  have e1 : ∀ n, L.y z n t = It 𝒜 z t (pj (fun b => L.No z (t + 1) b.1 ∧ L.Qu n t b.1) 𝒜.φ) := fun n => by
    have cQ := L.At_comm (t' := t) (p := fun a => L.Qu n t a ∧ L.No z (t + 1) a) le_rfl
      fun a a' e h => ⟨L.Qu_dep _ _ a a' e h.1, L.No_dep z _ a a' e h.2⟩
    rw [y, ← Module.End.mul_apply, pj_mul, ← Module.End.mul_apply, It, fr_comm u cQ (pj_comm _ _), Module.End.mul_apply,
      ← Module.End.mul_apply (pj _), pj_mul]
    congr 2; exact pj_congr fun b => by tauto
  have e2 : It 𝒜 z t * pj (fun b => L.No z (t + 1) b.1)
      = It 𝒜 z t * pj (fun b => L.No z (t + 1) b.1 ∧ L.cl t b.1 = none) := by
    rw [← fr_fix u cN, ← fr_fix u cM, It, fr_mul u, fr_mul u, pj_mul, pj_mul]
    congr 1
    refine pj_congr fun b => and_congr_right fun a => (and_iff_left_of_imp fun n => ?_).symm
    cases e : L.cl t b.1 with
    | none => rfl
    | some s => exact absurd ⟨s, e, (us t _ _ e).1 a⟩ (n t (by omega))
  simp only [e1]
  rw [← map_sum, ← LinearMap.sum_apply, pj_sum univ (p := fun (n : Fin d) (b : Bas A Pt Val) =>
    L.No z (t + 1) b.1 ∧ L.Qu n t b.1) fun n _ n' _ b h k => Fin.ext (h.2.2.symm.trans k.2.2),
    ← Module.End.mul_apply _ (pj fun b : Bas A Pt Val => L.No z (t + 1) b.1), e2, Module.End.mul_apply]
  congr 1
  exact pj_supp fun b hb => ⟨fun ⟨_, _, h⟩ => ⟨h.1, h.2.1⟩, fun h =>
    ⟨⟨_, L.Qu_lt ⟨h.2, rfl⟩ (L.unset b hb) ht⟩, mem_univ _, h.1, h.2, rfl⟩⟩
theorem none_iff (z : Pt) (a : A) : (∀ t : Fin 𝒜.q, ¬ L.Fi z t a) ↔ L.No z 𝒜.q a := by
  refine ⟨fun h i => ?_, fun h t k => h t t.2 k.2⟩
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun hi e => h ⟨i, hi⟩ ⟨fun j hj => ih j hj (hj.trans hi), e⟩

end Flags
open Flags
variable {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d)
/-- The frames at z: * with weight √R/Λ and two for each n < d with weight g/Λ, Λ = 2dg + √R. -/
def fw {R g : ℝ} (hR : 0 < R) (hg : 0 < g) (z : Pt) : Frames (Option (Fin d × Bool)) (Sp A Pt Val) where
  A τ := mix (L.N z τ) (W 𝒜 τ)
  w τ := τ.elim √R (fun _ => g) / (2 * d * g + √R)
  uni τ := mix_uni (L.N_orth z τ) (L.N_W z τ) (L.N_sum z τ) (W_uni τ)
  pos τ := div_pos (by cases τ; exacts [Real.sqrt_pos.2 hR, hg]) (by have := Real.sqrt_pos.2 hR; positivity)
  sum := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (by have := Real.sqrt_pos.2 hR; positivity), Fintype.sum_option]
    simp; ring
theorem fw_diag {R g : ℝ} (hR : 0 < R) (hg : 0 < g) (z : Pt) : (fw L hR hg z).Diag := fun f τ =>
  Commute.sum_right _ _ _ fun i _ => Commute.mul_right (pj_dg_comm _ _).symm (by
    cases i
    exacts [Commute.one_right _, run_comm (fun t => dg_ctrl f _) (fun t => dg_ctrl f _) _ _])
theorem uA (𝒜 : Lay A Pt Val) (t : ℕ) : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
/-- P^(t) for the cell at z. -/
def Qt (𝒜 : Lay A Pt Val) (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  fr (At 𝒜.U 𝒜.O 𝒜.q t) (cell z (avg univ))
/-- The part of φ in which z has been asked by time t: (1 − P^(t) No_t) φ. -/
def asked (z : Pt) (t : ℕ) : Sp A Pt Val := 𝒜.φ - Qt 𝒜 z t (pj (fun b => L.No z t b.1) 𝒜.φ)
theorem asked_zero [Nonempty Val] (z : Pt) : asked L z 0 = 0 := by
  rw [asked, pj_true (p := fun b : Bas A Pt Val => L.No z 0 b.1) fun b i hi => absurd hi (Nat.not_lt_zero i), sub_eq_zero]
  symm
  show (At 𝒜.U 𝒜.O 𝒜.q 0 * (cell z (avg univ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val) * (At 𝒜.U 𝒜.O 𝒜.q 0)† * At 𝒜.U 𝒜.O 𝒜.q 0 * 𝒜.U 0) 𝒜.init = _
  rw [mul_assoc _ _ (At 𝒜.U 𝒜.O 𝒜.q 0), (uA 𝒜 0).left, mul_one, mul_assoc,
    show cell z (avg univ) * 𝒜.U 0 = 𝒜.U 0 * cell z (avg univ) from cell_ctrl _ _ _]
  simp only [Module.End.mul_apply, 𝒜.init_unif, Lay.φ]
theorem asked_step {z : Pt} (us : L.Use z) {t : ℕ} (ht : t < 𝒜.q) : asked L z (t + 1) - asked L z t
    = Qt 𝒜 z t (pj (fun b => L.Fi z t b.1) 𝒜.φ) + ∑ n : Fin d, (Qt 𝒜 z t (L.y z n t) - Qt 𝒜 z (t + 1) (L.y z n t)) := by
  have k := LinearMap.congr_fun (fork_step 𝒜.uniU 𝒜.uniO (U := 𝒜.U) (O := 𝒜.O) ht (cell_ctrl z (avg univ) _)
    (𝒜.query_cell t z _)) (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ)
  rw [asked, asked, sub_sub_sub_cancel_left, Finset.sum_sub_distrib, ← map_sum, ← map_sum, L.y_sum us ht,
    pj_split (fun b : Bas A Pt Val => L.No z t b.1) fun b => L.Hit z t b.1,
    pj_congr (p := fun b : Bas A Pt Val => L.No z t b.1 ∧ ¬ L.Hit z t b.1) (q := fun b => L.No z (t + 1) b.1)
      fun b => Nat.forall_lt_succ_right.symm, LinearMap.add_apply, map_add, add_sub_assoc]
  exact congrArg _ k

theorem span {Z T : E →ₗ[ℂ] E} (hZ : Proj Z) (hT : Proj T) {p : ℝ} (p0 : 0 ≤ p) (h : ∀ x, ‖Z (T x)‖ ^ 2 ≤ p * ‖x‖ ^ 2) (u : E) :
    ‖Z u‖ ^ 2 - (√p + p) * ‖u‖ ^ 2 ≤ ‖Z ((1 - T) u)‖ ^ 2 ∧ ‖Z ((1 - T) u)‖ ^ 2 ≤ ‖Z u‖ ^ 2 + √p * ‖u‖ ^ 2 := by
  have e : Z u = Z (T u) + Z ((1 - T) u) := by simp
  have a := h (T u)
  rw [hT.ap] at a
  have a' : ‖Z (T u)‖ ≤ √p * ‖T u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (Z _)), ← Real.sqrt_sq (norm_nonneg (T u)), ← Real.sqrt_mul p0]
    exact Real.sqrt_le_sqrt a
  have b := mul_le_mul a' (hZ.le' ((1 - T) u)) (norm_nonneg _) (by positivity)
  have c : √p * (2 * (‖T u‖ * ‖(1 - T) u‖)) ≤ √p * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hT.pyth u, sq_nonneg (‖T u‖ - ‖(1 - T) u‖)]) (Real.sqrt_nonneg _)
  have r1 := re_le (Z (T u)) (Z ((1 - T) u))
  have r2 := re_le (Z (T u)) (-Z ((1 - T) u))
  rw [inner_neg_right, Complex.neg_re, norm_neg] at r2
  have n := sq_nonneg ‖Z (T u)‖
  have a2 := h u
  rw [e, nadd]
  constructor <;> linarith
/-- A layer adds at most min(1, 2√p + p) for each point asked to the number of asked points with a value in S. -/
theorem asked_succ [Nonempty Val] {z : Pt} (us : L.Use z) {S : Finset Val} {p : ℝ} (p0 : 0 ≤ p)
    (hp : (S.card : ℝ) ≤ p * Fintype.card Val) {t : ℕ} (ht : t < 𝒜.q) :
    ‖pj (fun b => b.2 z ∈ S) (asked L z (t + 1))‖ ^ 2
      ≤ ‖pj (fun b => b.2 z ∈ S) (asked L z t)‖ ^ 2 + min 1 (2 * √p + p) * ‖It 𝒜 z t 𝒜.φ‖ ^ 2 := by
  have cP : ∀ p : A → Prop, Commute (pj fun b : Bas A Pt Val => p b.1) (cell z (avg univ)) := fun p =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have pT : ∀ t, Proj (Qt 𝒜 z t * pj fun b => L.No z t b.1) := fun t =>
    (fr_proj (uA 𝒜 t) (avg_proj z univ_nonempty)).mul (pj_proj _) (fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl
      fun a a' e => L.No_dep z t a a' fun i hi => e i (by omega)) (cP _)).symm
  have pI : Proj (It 𝒜 z t) := fr_proj (uA 𝒜 t) (pj_proj _)
  have k : Qt 𝒜 z t - Qt 𝒜 z (t + 1) = (Qt 𝒜 z t - Qt 𝒜 z (t + 1)) * It 𝒜 z t :=
    fork_step 𝒜.uniU 𝒜.uniO (U := 𝒜.U) (O := 𝒜.O) ht (cell_ctrl z (avg univ) _) (𝒜.query_cell t z _)
  have c1 : (pj fun b => L.No z (t + 1) b.1) * It 𝒜 z t = It 𝒜 z t * pj fun b => L.No z (t + 1) b.1 :=
    fr_comm (uA 𝒜 t) (L.At_comm le_rfl (L.No_dep z (t + 1))) (pj_comm _ _)
  have c2 : (pj fun b => L.Fi z t b.1) * It 𝒜 z t = pj fun b => L.Fi z t b.1 := by
    have c := L.At_comm (t := t) (t' := t) (p := L.Fi z t) le_rfl fun a a' e h =>
      ⟨L.No_dep z t a a' (fun i hi => e i (by omega)) h.1, L.Hit_dep z t a a' e h.2⟩
    rw [← fr_fix (uA 𝒜 t) c, It, fr_mul (uA 𝒜 t), pj_mul_of fun b h => (us t _ _ h.2.choose_spec.1).2 h.2.choose_spec.2]
  have sp : (pj fun b : Bas A Pt Val => L.No z t b.1) = (pj fun b => L.Fi z t b.1) + pj fun b => L.No z (t + 1) b.1 := by
    rw [pj_split (fun b : Bas A Pt Val => L.No z t b.1) fun b => L.Hit z t b.1,
      pj_congr (p := fun b : Bas A Pt Val => L.No z t b.1 ∧ ¬ L.Hit z t b.1) (q := fun b => L.No z (t + 1) b.1)
        fun b => Nat.forall_lt_succ_right.symm]; rfl
  set D := Qt 𝒜 z t * (pj fun b => L.No z t b.1) - Qt 𝒜 z (t + 1) * pj fun b => L.No z (t + 1) b.1 with hD
  have d1 : D * It 𝒜 z t = D := by
    rw [hD, sp, mul_add, add_sub_assoc, ← sub_mul, add_mul, mul_assoc, c2, mul_assoc, c1, ← mul_assoc, ← k]
  have d2 : It 𝒜 z t * D = D := by
    have := congrArg LinearMap.adjoint d1
    rwa [adj_mul, sym_adj pI.sym, sym_adj ((pT t).sym.sub (pT (t + 1)).sym)] at this
  have cZ : ∀ s, Commute (pj fun b : Bas A Pt Val => b.2 z ∈ S) (At 𝒜.U 𝒜.O 𝒜.q s) := fun s =>
    run_comm (fun _ => pj_ctrl (fun g => g z ∈ S) _) (fun _ => pj_ctrl (fun g => g z ∈ S) _) _ _
  have zT : ∀ s x, ‖pj (fun b => b.2 z ∈ S) (Qt 𝒜 z s (pj (fun b => L.No z s b.1) x))‖ ^ 2 ≤ p * ‖x‖ ^ 2 := fun s x => by
    rw [← Module.End.mul_apply, ← fr_fix (uA 𝒜 s) (cZ s), Qt, fr_mul (uA 𝒜 s), fr_norm (uA 𝒜 s)]
    refine (dens_bound z univ_nonempty S (by simpa using hp) _).trans (mul_le_mul_of_nonneg_left ?_ p0)
    rw [(uA 𝒜 s).adj.norm]; exact (pj_proj _).le x
  have i0 : Commute (It 𝒜 z t) (Qt 𝒜 z t * pj fun b => L.No z t b.1) :=
    (fr_comm2 (uA 𝒜 t) (cP fun a => z ∈ 𝒜.asks t a)).mul_right (Commute.symm (fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl
      fun a a' e => L.No_dep z t a a' fun i hi => e i (by omega)) (pj_comm _ _)))
  have iZ : Commute (It 𝒜 z t) (pj fun b : Bas A Pt Val => b.2 z ∈ S) := Commute.symm (fr_comm (uA 𝒜 t) (cZ t) (pj_comm _ _))
  have s0 := (span (pj_proj _) (pT t) p0 (zT t) (It 𝒜 z t 𝒜.φ)).1
  have s1 := (span (pj_proj _) (pT (t + 1)) p0 (zT (t + 1)) (It 𝒜 z t 𝒜.φ)).2
  have s2 := ((pj_proj fun b : Bas A Pt Val => b.2 z ∈ S).le _).trans ((pT (t + 1)).compl.le (It 𝒜 z t 𝒜.φ))
  change ‖pj _ ((1 - Qt 𝒜 z (t + 1) * pj fun b : Bas A Pt Val => L.No z (t + 1) b.1 : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val) 𝒜.φ)‖ ^ 2
    ≤ ‖pj _ ((1 - Qt 𝒜 z t * pj fun b : Bas A Pt Val => L.No z t b.1 : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val) 𝒜.φ)‖ ^ 2 + _
  rw [hD] at d1 d2
  clear_value D
  generalize (Qt 𝒜 z (t + 1) * pj fun b => L.No z (t + 1) b.1) = T' at *
  generalize (Qt 𝒜 z t * pj fun b => L.No z t b.1) = T at *
  generalize (pj fun b : Bas A Pt Val => b.2 z ∈ S) = Z at *
  generalize It 𝒜 z t = I at *
  have i1 : Commute I T' := by
    have : Commute I (T - (T - T')) := i0.sub_right (d2.trans d1.symm)
    rwa [sub_sub_cancel] at this
  have e : ∀ {X : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val}, Commute I X → I (Z ((1 - X) 𝒜.φ)) = Z ((1 - X) (I 𝒜.φ)) := fun c =>
    LinearMap.congr_fun (iZ.mul_right ((Commute.one_right I).sub_right c)).eq 𝒜.φ
  have e' : (1 - I) (Z ((1 - T') 𝒜.φ)) = (1 - I) (Z ((1 - T) 𝒜.φ)) := by
    have x : I (Z ((T - T') 𝒜.φ)) = Z ((T - T') 𝒜.φ) :=
      (LinearMap.congr_fun iZ.eq _).trans (congrArg Z (LinearMap.congr_fun d2 _))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.sub_apply, sub_sub_sub_cancel_left, LinearMap.sub_apply (1 : _ →ₗ[ℂ] _), x]
    simp
  have n := sq_nonneg ‖Z ((1 - T) (I 𝒜.φ))‖
  rw [← pI.pyth (Z ((1 - T') 𝒜.φ)), ← pI.pyth (Z ((1 - T) 𝒜.φ)), e', e i0, e i1, min_mul_of_nonneg _ _ (sq_nonneg _),
    ← min_add_add_left]
  exact le_min (by linarith) (by linarith)
theorem It_sum (𝒵 : Finset Pt) (t : ℕ) {k : ℕ} (h : ∀ a, (𝒵 ∩ 𝒜.asks t a).card ≤ k) (x : Sp A Pt Val) :
    ∑ z ∈ 𝒵, ‖It 𝒜 z t x‖ ^ 2 ≤ k * ‖x‖ ^ 2 := by
  simp only [It, fr_norm (uA 𝒜 t)]
  rw [← (uA 𝒜 t).adj.norm x, ← Finset.sum_coe_sort]
  exact pj_count (fun (z : 𝒵) (b : Bas A Pt Val) => z.1 ∈ 𝒜.asks t b.1) (fun b => Nat.cast_le.2 (le_trans
    (Finset.card_le_card_of_injOn Subtype.val (fun β h => by simpa using h) Subtype.val_injective.injOn) (h b.1))) _
theorem asked_le [Nonempty Val] {𝒵 : Finset Pt} {q qc Q : ℕ} (B : L.Bud 𝒵 q qc Q) {S : Pt → Finset Val} {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ z, ((S z).card : ℝ) ≤ p * Fintype.card Val) (t : ℕ) (ht : t ≤ 𝒜.q) :
    ∑ z ∈ 𝒵, ‖pj (fun b => b.2 z ∈ S z) (asked L z t)‖ ^ 2 ≤ min 1 (2 * √p + p) * Q := by
  obtain ⟨wd, w1, w2, -⟩ := B.wd
  have m0 : 0 ≤ min 1 (2 * √p + p) := le_min one_pos.le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2
    ((Finset.sum_le_sum_of_subset (range_subset_range.2 ht)).trans w2)) m0)
  induction t with
  | zero => simp [asked_zero]
  | succ t ih =>
    refine (Finset.sum_le_sum fun z hz => asked_succ L (B.use z hz) p0 (hp z) ht).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ, Nat.cast_add, mul_add]
    exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (by simpa [𝒜.φ_norm] using It_sum 𝒵 t (w1 t) 𝒜.φ) m0)

/-- A label for each point.  It does not read the cell of its point, the queries keep it, and the step U_t
between two queries moves it by at most c t. -/
structure Labels (𝒜 : Lay A Pt Val) (Lab : Type) [Fintype Lab] (c : ℕ → ℝ) where
  lab : Pt → Bas A Pt Val → Lab
  own : ∀ z a g v, lab z (a, Function.update g z v) = lab z (a, g)
  query : ∀ t < 𝒜.q, ∀ z l, Commute (pj fun b => lab z b = l) (𝒜.O t)
  step : ∀ t < 𝒜.q, ∀ z, Near (fun l => pj fun b => lab z b = l) (𝒜.U (t + 1)) (c (t + 1))

namespace Labels
variable {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
def M (z : Pt) (l : Lab) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => Λ.lab z b = l
def Mt (z : Pt) (t : ℕ) (l : Lab) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := fr (At 𝒜.U 𝒜.O 𝒜.q t) (Λ.M z l)
theorem M_orth (z : Pt) : Orth (Λ.M z) := pj_orth fun _ _ _ h k => h.symm.trans k
theorem M_cell (z : Pt) (l : Lab) (m : Matrix Val Val ℂ) : Commute (Λ.M z l) (cell z m) :=
  pj_cell_comm _ _ _ fun a g v => by rw [Λ.own]
theorem Mt_Q (z : Pt) (t : ℕ) (l : Lab) : Commute (Λ.Mt z t l) (Qt 𝒜 z t) := fr_comm2 (uA 𝒜 t) (Λ.M_cell z l _)
theorem Mt_Q' (z : Pt) {t : ℕ} (ht : t < 𝒜.q) (l : Lab) : Commute (Λ.Mt z t l) (Qt 𝒜 z (t + 1)) := by
  rw [Mt, Qt, At_step ht, fr_fr, fr_fr, fr_fix (A := 𝒜.O t) (D := Λ.M z l) (𝒜.uniO t) (Λ.query t ht z l)]
  exact fr_comm2 (uA 𝒜 _) (Commute.symm (fr_comm (A := 𝒜.U (t + 1)) (𝒜.uniU _) (cell_ctrl _ _ _) (Λ.M_cell z l _).symm))
/-- The rest: the jumps of the label on the part where z has been asked. -/
def rest (z : Pt) (l : Lab) (t : ℕ) : Sp A Pt Val := Λ.Mt z (t + 1) l (asked L z (t + 1)) - Λ.Mt z t l (asked L z (t + 1))
theorem tel [Nonempty Val] {z : Pt} (us : L.Use z) (l : Lab) : Λ.M z l 𝒜.φ
    = cell z (avg univ) (Λ.M z l (pj (fun b => L.No z 𝒜.q b.1) 𝒜.φ))
      + ∑ t : Fin 𝒜.q, (Qt 𝒜 z t (Λ.Mt z t l (pj (fun b => L.Fi z t b.1) 𝒜.φ))
        + ∑ n : Fin d, (Qt 𝒜 z t (Λ.Mt z t l (L.y z n t)) - Qt 𝒜 z (t + 1) (Λ.Mt z t l (L.y z n t))))
      + ∑ t ∈ range 𝒜.q, Λ.rest L z l t := by
  have s : ∀ t : Fin 𝒜.q, Qt 𝒜 z t (Λ.Mt z t l (pj (fun b => L.Fi z t b.1) 𝒜.φ))
        + ∑ n : Fin d, (Qt 𝒜 z t (Λ.Mt z t l (L.y z n t)) - Qt 𝒜 z (t + 1) (Λ.Mt z t l (L.y z n t)))
      = Λ.Mt z t l (asked L z (t + 1)) - Λ.Mt z t l (asked L z t) := fun t => by
    have c1 : ∀ x, Λ.Mt z t l (Qt 𝒜 z t x) = Qt 𝒜 z t (Λ.Mt z t l x) := LinearMap.congr_fun (Λ.Mt_Q z t l)
    have c2 : ∀ x, Λ.Mt z t l (Qt 𝒜 z (t + 1) x) = Qt 𝒜 z (t + 1) (Λ.Mt z t l x) := LinearMap.congr_fun (Λ.Mt_Q' z t.2 l)
    rw [← map_sub, asked_step L us t.2]
    simp only [map_add, map_sum, map_sub, c1, c2]
  simp only [s]
  rw [Fin.sum_univ_eq_sum_range (fun t => Λ.Mt z t l (asked L z (t + 1)) - Λ.Mt z t l (asked L z t)), add_assoc,
    ← Finset.sum_add_distrib]
  simp only [rest, sub_add_sub_cancel']
  rw [Finset.sum_range_sub (fun t => Λ.Mt z t l (asked L z t)), asked_zero, map_zero, sub_zero,
    ← show Λ.M z l (cell z (avg univ) _) = cell z (avg univ) (Λ.M z l _) from LinearMap.congr_fun (Λ.M_cell z l _) _]
  simp [Mt, asked, Qt, At_end, fr, adj_one]

theorem site [Nonempty Val] {R g : ℝ} (hr : 0 < R) (hg : 0 < g) {z : Pt} (us : L.Use z) {S : Lab → Finset Val} (hS : ∀ l, (S l).Nonempty)
    {τ w : Lab → ℝ} {e cb : ℝ} (hτ : ∀ l, 0 < τ l) (w0 : ∀ l, 0 ≤ w l) (w1 : ∀ l, w l ≤ cb) (e0 : 0 ≤ e)
    (he : ∀ l, w l * (τ l * dens S l) ≤ e)
    (acc : Lab → Bas A Pt Val → Prop) (sh : A → Prop) (hz : ∀ l b, acc l b → sh b.1 → b.2 z ∈ S l)
    {S0 : Finset Val} (h0 : ∀ l, S l ⊆ S0) :
    ∑ l, w l * ev ((fw L hr hg z).filt (pj fun b => acc l b ∧ sh b.1) (cell z (avg (S l))) (τ l)) (Λ.M z l 𝒜.φ) ≤
      e * ((2 * d * g + √R) * ((‖pj (fun b => ¬ L.No z 𝒜.q b.1) 𝒜.φ‖ ^ 2 / √R
          + 2 * ((∑ n : Fin d, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2) / g))
        + ‖pj (fun b => sh b.1) 𝒜.φ‖ ^ 2 / √R))
      + cb * ∑ l, ‖pj (fun b => b.2 z ∈ S0) (∑ t ∈ range 𝒜.q, Λ.rest L z l t)‖ ^ 2 := by
  have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have hs := Real.sqrt_pos.2 hr
  have hL : 0 < 2 * d * g + √R := by positivity
  set P : Sp A Pt Val →ₗ[ℂ] _ := cell z (avg univ) with hP
  have cP : ∀ p : A → Prop, pj (fun b : Bas A Pt Val => p b.1) * P = P * pj (fun b => p b.1) := fun p =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have mf : ∀ τ i x, fr ((fw L hr hg z).A τ) P (L.N z τ i x) = fr (W 𝒜 τ i) P (L.N z τ i x) := fun τ i x =>
    mix_fr (L.N_orth z τ) (L.N_W z τ) i (cP fun a => i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t a) fun t => L.Ev z τ t a) x
  set v0 := pj (fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) 𝒜.φ with hv0
  set Mi : Option (Fin 𝒜.q) → Lab → Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := fun i l => fr (W (d := d) 𝒜 none i) (Λ.M z l) with hMi
  have cN : ∀ i l, Commute (L.N z none i) (Mi i l) := fun i l => fr_comm (W_uni _ _) (L.N_W z none i) (pj_comm _ _)
  have cQ : ∀ (n : Fin d) (t : Fin 𝒜.q) l, Commute (pj fun b : Bas A Pt Val => L.Qu n t b.1) (Λ.Mt z t l) := fun n t l =>
    fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl (L.Qu_dep _ _)) (pj_comm _ _)
  have oQ : ∀ n : Fin d, Orth fun t : Fin 𝒜.q => pj fun b : Bas A Pt Val => L.Qu n t b.1 := fun n =>
    pj_orth fun t t' b h k => Fin.ext (L.Ev_uniq (z := z) (τ := some (n, true)) h k)
  have ey : ∀ (n : Fin d) (t : Fin 𝒜.q) l, Λ.Mt z t l (L.y z n t) = pj (fun b : Bas A Pt Val => L.Qu n t b.1) (Λ.Mt z t l
      (pj (fun b => L.No z (t + 1) b.1) (It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)))) := fun n t l =>
    (LinearMap.congr_fun (cQ n t l) _).symm
  have f0 : ∀ l, fr ((fw L hr hg z).A none) P (∑ i, L.N z none i (Mi i l v0))
      = P (pj (fun b => sh b.1) (Λ.M z l (pj (fun b => L.No z 𝒜.q b.1) 𝒜.φ)))
      + ∑ t : Fin 𝒜.q, Qt 𝒜 z t (Λ.Mt z t l (pj (fun b => L.Fi z t b.1) 𝒜.φ)) := fun l => by
    rw [map_sum, Fintype.sum_option]
    simp only [mf]
    congr 1
    · simp only [hMi, M, W, Option.elim, fr, adj_one, one_mul, mul_one, N, hv0, ← Module.End.mul_apply (pj _), pj_mul, Ev,
        none_iff]
      congr 2; exact pj_congr fun b => by tauto
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show L.N z none (some t) (Mi (some t) l v0) = Mi (some t) l (L.N z none (some t) v0) from
        LinearMap.congr_fun (cN _ l) _, hv0, ← Module.End.mul_apply (L.N _ _ _), N,
        pj_mul_of fun b h => Or.inl fun k => k t t.2 h.2]; rfl
  have f1 : ∀ l n e, fr ((fw L hr hg z).A (some (n, e))) P (∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z n t))
      = ∑ t : Fin 𝒜.q, Qt 𝒜 z (tm (some (n, e)) t) (Λ.Mt z t l (L.y z n t)) := fun l n e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [ey]; exact mf (some (n, e)) (some t) _
  have h := fun l => decomp_res (fw L hr hg z) (Pi := pj fun b => acc l b ∧ sh b.1) (P := P)
    (Z := pj fun b => b.2 z ∈ S l) (pj_proj _) (avg_proj z (hS l)) (hτ l) (p := dens S l)
    (pj_mul_of fun b k => hz l b k.1 k.2) ((fw_diag L hr hg z).pjc fun g => g z ∈ S l) (avg_absorb _ (hS l))
    (dens_bound _ univ_nonempty _ (by simp [QuantumRewinding.dens, cv.ne'])) (Λ.M z l 𝒜.φ)
    (pj (fun b => acc l b ∧ sh b.1) (∑ t ∈ range 𝒜.q, Λ.rest L z l t))
    (fun τ => τ.elim (∑ i, L.N z none i (Mi i l v0)) fun x => if x.2 then -∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z x.1 t)
      else ∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z x.1 t)) (by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, map_neg, f0, f1, tm]
      rw [Λ.tel L us l, map_add]
      congr 1
      rw [add_assoc, map_add, map_add, ← Module.End.mul_apply P (pj fun b => sh b.1), ← cP, Module.End.mul_apply,
        ← Module.End.mul_apply (pj _) (pj fun b : Bas A Pt Val => sh b.1),
        pj_mul_of (p := fun b : Bas A Pt Val => acc l b ∧ sh b.1) fun b k => k.2, Finset.sum_add_distrib,
        Finset.sum_comm]
      simp only [Finset.sum_sub_distrib (s := (univ : Finset (Fin 𝒜.q))), neg_add_eq_sub, hP])
  refine (Finset.sum_le_sum fun l _ => (mul_le_mul_of_nonneg_left (h l) (w0 l)).trans ((mul_add _ _ _).le.trans
    (add_le_add ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (he l) (Finset.sum_nonneg fun t _ =>
      div_nonneg (sq_nonneg _) ((fw L hr hg z).pos t).le))) (mul_le_mul (w1 l) ((pj_proj _).le_of
        (pj_proj fun b : Bas A Pt Val => b.2 z ∈ S0) (pj_mul_of' fun b k => h0 l (hz l b k.1 k.2)) _) (sq_nonneg _)
        ((w0 l).trans (w1 l)))))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ e0) le_rfl
  have n0 := ((mix_lab (L.N_orth z none) (fun i => fr_orth (W_uni _ _) (Λ.M_orth z)) cN fun _ => v0).trans
    ((L.N_orth z none).sum_le _ _)).trans
    (pj_le_or (p := fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) (fun b k => k) 𝒜.φ)
  have n1 : ∀ n : Fin d, ∑ l, ‖∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z n t)‖ ^ 2
      ≤ ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 := fun n => by
    simp only [ey]
    exact (mix_lab (oQ n) (M := fun t : Fin 𝒜.q => Λ.Mt z t) (fun t => fr_orth (uA 𝒜 t) (Λ.M_orth z)) (cQ n) _).trans
      (Finset.sum_le_sum fun t _ => ((pj_proj _).le _).trans ((pj_proj _).le _))
  have n2 := Finset.sum_le_sum fun n (_ : n ∈ univ) => n1 n
  rw [Finset.sum_comm] at n2
  simp only [Fintype.sum_option (α := Fin d × Bool), Fintype.sum_prod_type]
  simp only [fw, Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, norm_neg, div_div_eq_mul_div,
    div_one, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have n3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n0 hs.le) hL.le
  rw [add_div, ← mul_div_assoc, mul_comm] at n3
  have n4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n2 hg.le) hL.le
  rw [← mul_div_assoc, mul_comm] at n4
  simp only [hMi]
  generalize 2 * d * g + √R = Lm at n3 n4 ⊢
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at n3 n4 ⊢
  linarith

theorem rest_le {𝒵 : Finset Pt} {S : Pt → Finset Val} {m : ℝ} (g0 : 0 ≤ m)
    (hm : ∀ t ≤ 𝒜.q, ∑ z ∈ 𝒵, ‖pj (fun b => b.2 z ∈ S z) (asked L z t)‖ ^ 2 ≤ m) [Nonempty Pt] :
    ∑ z ∈ 𝒵, ∑ l, ‖pj (fun b => b.2 z ∈ S z) (∑ t ∈ range 𝒜.q, Λ.rest L z l t)‖ ^ 2
      ≤ (∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * m := by
  have c0 : ∀ t ∈ range 𝒜.q, 0 ≤ c (t + 1) := fun t ht => (Λ.step t (mem_range.1 ht) (Classical.arbitrary _)).1
  have := tri (range 𝒜.q) (fun t (x : 𝒵 × Lab) => pj (fun b => b.2 x.1 ∈ S x.1) (Λ.rest L x.1 x.2 t))
    (fun t => c (t + 1) * √m) (fun t ht => mul_nonneg (c0 t ht) (Real.sqrt_nonneg _)) fun t ht => by
      have ht := mem_range.1 ht
      have cz : ∀ z s l x, pj (fun b => b.2 z ∈ S z) (Λ.Mt z s l x) = Λ.Mt z s l (pj (fun b => b.2 z ∈ S z) x) :=
        fun z s l => LinearMap.congr_fun (fr_comm (uA 𝒜 s) (run_comm (fun _ => pj_ctrl (fun g => g z ∈ S z) _)
          (fun _ => pj_ctrl (fun g => g z ∈ S z) _) _ _) (pj_comm _ _))
      have a := hm (t + 1) ht
      rw [← Finset.sum_coe_sort] at a
      rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt g0]
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
        (mul_le_mul_of_nonneg_left a (sq_nonneg _)))
      simp only [rest, map_sub, cz]
      simp only [Mt, At_step ht]
      exact (Λ.step t ht z).jump (uA 𝒜 _) (𝒜.uniU _) (𝒜.uniO _) (Λ.query t ht z) _
  rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt g0, Fintype.sum_prod_type] at this
  rw [← Finset.sum_coe_sort]
  simpa only [map_sum] using this

/-- The fork bound.  Sites (z, l), z ∈ 𝒵; all zero-bit sets at z lie in ok0 z, of density at most p. -/
theorem forks [Nonempty Val] {rb e g p : ℝ} {q qc Q : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) (e0 : 0 ≤ e) {𝒵 : Finset Pt}
    (B : L.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l)
    {τ w : Pt → Lab → ℝ} {cb : ℝ} (t0 : ∀ z l, 0 < τ z l) (w0 : ∀ z l, 0 ≤ w z l) (w1 : ∀ z l, w z l ≤ cb) (c0 : 0 ≤ cb)
    (he : ∀ z l, w z l * (τ z l * dens (ok z) l) ≤ e) :
    ∑ z ∈ 𝒵, ∑ l, w z l * ev ((fw L hr hg z).filt (pj fun b => acc z l b ∧ shows z b.1) (cell z (avg (ok z l))) (τ z l))
      (Λ.M z l 𝒜.φ) ≤ e * (2 * d * g + √(qc + rb)) ^ 2
        + cb * ((∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q)) := by
  have hsq := Real.sqrt_pos.2 hr
  have m0 : 0 ≤ min 1 (2 * √p + p) := le_min one_pos.le (by positivity)
  rcases isEmpty_or_nonempty Pt with i | i
  · rw [Finset.eq_empty_of_isEmpty 𝒵, Finset.sum_empty]; positivity
  refine (Finset.sum_le_sum fun z hz' => Λ.site L hr hg (B.use z hz') (hok z) (t0 z) (w0 z) (w1 z) e0 (he z) (acc z)
    (shows z) (hz z) (h0 z)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sq (_ + _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) e0)
    (mul_le_mul_of_nonneg_left (Λ.rest_le L (by positivity) (asked_le L B p0 hp)) c0)
  have cnt : ∀ (r : Pt → Bas A Pt Val → Prop) (k : ℝ), (∀ b, 𝒜.φ b ≠ 0 → ((𝒵.filter fun z => r z b).card : ℝ) ≤ k) →
      ∑ z ∈ 𝒵, ‖pj (r z) 𝒜.φ‖ ^ 2 ≤ k := fun r k h => by
    simp only [pj_norm]
    rw [Finset.sum_comm, ← mul_one k, ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : 𝒜.φ b = 0
    · simp [hb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h b hb) (sq_nonneg _)
  have k1 := cnt (fun z b => ¬ L.No z 𝒜.q b.1) qc fun b hb => Nat.cast_le.2 (le_trans (Finset.card_le_card fun z h => by
    simpa [No] using h) (B.few b hb))
  have k3 := cnt (fun z b => shows z b.1) rb fun b _ => by convert hshow b.1
  have k2 : ∑ z ∈ 𝒵, ∑ n : Fin d, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 ≤ q := by
    obtain ⟨wd, w1, -, w3⟩ := B.wd
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun n _ => Finset.sum_comm.le.trans
      (Finset.sum_le_sum fun (t : Fin 𝒜.q) _ => It_sum 𝒵 t (w1 t) _)).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun t : Fin 𝒜.q => wd t * ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2)
      fun t _ => ?_).trans ?_
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        ((pj_orth (p := fun (n : Fin d) (b : Bas A Pt Val) => L.Qu n t b.1)
          fun n n' b h k => Fin.ext (h.2.symm.trans k.2)).sum_le univ _)) (Nat.cast_nonneg _)
      rw [← Module.End.mul_apply, pj_mul_of fun b h => h.1]
    · rw [Fin.sum_univ_eq_sum_range fun t => wd t * ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2]
      simp only [pj_norm, Finset.mul_sum]
      rw [Finset.sum_comm, ← mul_one (q : ℝ), ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : 𝒜.φ b = 0
      · simp [hb]
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := w3 b hb
      rw [← Nat.cast_sum]
      exact Nat.cast_le.2 (by convert this)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have k4 := div_le_div_of_nonneg_right (add_le_add k1 k3) hsq.le
  rw [Real.div_sqrt, add_div] at k4
  have k5 := (div_le_iff₀ hg).2 (k2.trans (hq.trans_eq (show d * g ^ 2 = d * g * g by ring)))
  linarith
end Labels

end QueryEngine.LayerBudget
