import RerandomisableKeys.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! The i.i.d. fork on programs: rewind to the first read of the output point, rerun on fresh answers and coins. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Finset Function
variable {Sg : Sig} {α ι : Type} [Fintype ι]
abbrev Fin3 (Sg : Sig) (α : Type) := Sg.Pt × α × Sg.Ct
noncomputable def Prog.ex (φ : Fin3 Sg α → ℝ) : Prog Sg α → (Sg.Pt → Option Sg.Ct) → ℝ
  | ask x k, τ => look τ x id fun c τ => (k c).ex φ τ
  | coin k, τ => avg fun c => avg fun y => (k y c).ex φ τ
  | out x a, τ => look τ x id fun c _ => φ (x, a, c)
  | stop, _ => 0
variable (R : Fin3 Sg α → Fin3 Sg α → Prop)
/-- sn u = chance that the rerun from the snapshot kept for u's point matches u; a snapshot is taken at a first read -/
noncomputable def snap (B : Prog Sg α) (x : Sg.Pt) (τ : Sg.Pt → Option Sg.Ct) (sn : Fin3 Sg α → ℝ) (u : Fin3 Sg α) : ℝ :=
  if τ x = none ∧ u.1 = x then B.ex (fun u' => ind (u'.1 = x ∧ R u u')) τ else sn u
/-- chance that the rewinding solver finds two outputs at one point in relation R -/
noncomputable def Prog.fork : Prog Sg α → (Sg.Pt → Option Sg.Ct) → (Fin3 Sg α → ℝ) → ℝ
  | ask x k, τ, sn => look τ x id fun c τ' => (k c).fork τ' (snap R (ask x k) x τ sn)
  | coin k, τ, sn => avg fun c => avg fun y => (k y c).fork τ sn
  | out x a, τ, sn => look τ x id fun c _ => snap R (out x a) x τ sn (x, a, c)
  | stop, _, _ => 0
/-- both win, other answers, vectors within sqrt(17/8) β -/
def Close (φ : Sg.Pt → α → Sg.Ct → Prop) (e : Fin3 Sg α → ι → ℝ) (β : ℝ) (u u' : Fin3 Sg α) : Prop :=
  φ u.1 u.2.1 u.2.2 ∧ φ u'.1 u'.2.1 u'.2.2 ∧ u'.2.2 ≠ u.2.2 ∧ ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2

theorem val_ex (φ) (B : Prog Sg α) : ∀ τ, B.val φ τ = B.ex (fun u => ind (φ u.1 u.2.1 u.2.2)) τ := by
  induction B <;> intro τ <;> simp only [Prog.val, Prog.ex, *]
noncomputable def Prog.lin (B : Prog Sg α) (τ : Sg.Pt → Option Sg.Ct) : (Fin3 Sg α → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := B.ex φ τ
  map_add' φ ψ := by
    induction B generalizing τ <;> simp only [Prog.ex, look, *, avg_add, Pi.add_apply, add_zero] <;> split <;> rfl
  map_smul' c φ := by
    induction B generalizing τ <;> simp only [Prog.ex, *, mul_avg, mul_look, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]
theorem ex_mono {φ ψ} (h : ∀ u, φ u ≤ ψ u) (B : Prog Sg α) : ∀ τ, B.ex φ τ ≤ B.ex ψ τ := by
  induction B with
  | ask x k ih => intro τ; simp only [Prog.ex, look]; split; exact ih ..; exact avg_mono fun _ => ih ..
  | coin k ih => exact fun τ => avg_mono fun _ => avg_mono fun _ => ih ..
  | out => intro τ; simp only [Prog.ex, look]; split; exact h _; exact avg_mono fun _ => h _
  | stop => exact fun _ => le_rfl
theorem same (x c) (B : Prog Sg α) : ∀ τ, B.ex (fun u => ind (u.1 = x ∧ u.2.2 = c)) τ ≤
    (τ x).elim (1 / Fintype.card Sg.Ct : ℝ) fun d => ind (d = c) := by
  have nn : ∀ o : Option Sg.Ct, (0 : ℝ) ≤ o.elim (1 / Fintype.card Sg.Ct : ℝ) fun d => ind (d = c) := fun o => by
    cases o; (show (0 : ℝ) ≤ 1 / _; positivity); exact ind_nonneg _
  induction B with
  | ask y k ih =>
    intro τ; simp only [Prog.ex, look]; split
    · exact ih ..
    · next e =>
      by_cases a : x = y
      · subst a; rw [e]; exact (avg_mono fun d => (ih ..).trans_eq (by rw [update_self]; rfl)).trans_eq (avg_eq c)
      · exact avg_le fun d => (ih ..).trans_eq (by rw [update_of_ne a])
  | coin k ih => exact fun τ => avg_le fun _ => avg_le fun _ => ih ..
  | out y a =>
    intro τ
    by_cases b : y = x
    · subst b; simp only [Prog.ex, look, true_and]; split <;> rename_i e <;> rw [e]; exact le_rfl; exact (avg_eq c).le
    · simp only [Prog.ex, b, false_and, ind_neg not_false, look_const]; exact nn _
  | stop => exact fun τ => nn _
/-- two independent draws under a positive functional -/
theorem iid {Ω : Type} (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (mono : ∀ f g, (∀ u, f u ≤ g u) → L f ≤ L g) (G : Ω → Prop) (e : Ω → ι → ℝ) {β p : ℝ}
    (β0 : 0 < β) (hb : ∀ u, G u → ∑ i, e u i ^ 2 ≤ β ^ 2) (S : Ω → Ω → Prop) (hs : ∀ u, L (fun u' => ind (G u' ∧ S u u')) ≤ p) :
    L (fun u => ind (G u)) ^ 2 / 17 - p * L (fun u => ind (G u)) ≤
      L fun u => L fun u' => ind (G u ∧ G u' ∧ ¬ S u u' ∧ ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2) := by
  set g : Ω → ℝ := fun u => ind (G u)
  set m : ι → Ω → ℝ := fun i u => g u * e u i
  have a : ∀ u u', ((g u / 17) • g + (16 / 17 / β ^ 2) • ∑ i, m i u • m i - g u • fun u' => ind (G u' ∧ S u u')) u' ≤
      ind (G u ∧ G u' ∧ ¬ S u u' ∧ ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2) := fun u u' => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, m, g]
    by_cases h : G u; swap; · simp [ind, h]
    by_cases h' : G u'; swap; · simp [ind, h']
    have d : ∑ i, (e u i - e u' i) ^ 2 = ∑ i, e u i ^ 2 + ∑ i, e u' i ^ 2 - 2 * ∑ i, e u i * e u' i := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have := hb u h; have := hb u' h'
    have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (e u i - e u' i)
    have k : ∀ t, ∑ i, e u i * e u' i ≤ t * β ^ 2 → 16 / 17 / β ^ 2 * ∑ i, e u i * e u' i ≤ 16 / 17 * t := fun t l =>
      (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by field_simp)
    have := k 1 (by linarith)
    simp only [ind_pos trivial, one_mul, mul_one, h, h', true_and]
    by_cases s : S u u'
    · rw [ind_pos s]; linarith [ind_nonneg (¬ S u u' ∧ ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2)]
    · rw [ind_neg s]
      by_cases c : ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2
      · rw [ind_pos ⟨s, c⟩]; linarith
      · rw [ind_neg fun w => c w.2]; linarith [k (-1 / 16) (by linarith)]
  refine le_trans ?_ (mono ((L g / 17) • g + (16 / 17 / β ^ 2) • ∑ i, L (m i) • m i - p • g) _ fun u => le_trans ?_ (mono _ _ (a u)))
  · simp only [map_add, map_sub, map_smul, map_sum, smul_eq_mul]
    have := mul_nonneg (show 0 ≤ 16 / 17 / β ^ 2 by positivity) (sum_nonneg fun i (_ : i ∈ univ) => mul_self_nonneg (L (m i)))
    linarith
  · simp only [map_add, map_sub, map_smul, map_sum, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, mul_comm (L (m _))]
    have := mul_le_mul_of_nonneg_left (hs u) (ind_nonneg (G u))
    linarith
variable {φ : Sg.Pt → α → Sg.Ct → Prop} {e : Fin3 Sg α → ι → ℝ} {β : ℝ} (β0 : 0 < β) (hb : ∀ u, φ u.1 u.2.1 u.2.2 → ∑ i, e u i ^ 2 ≤ β ^ 2)
include β0 hb
theorem node (l : ℝ) (B : Prog Sg α) (x τ sn) : B.ex (fun u => if τ u.1 = none then (2 * l / 17 - 1 / Fintype.card Sg.Ct) *
      ind (φ u.1 u.2.1 u.2.2) else sn u) τ ≤ B.ex (fun u => if τ u.1 = none ∧ u.1 ≠ x then (2 * l / 17 - 1 / Fintype.card Sg.Ct) *
      ind (φ u.1 u.2.1 u.2.2) else snap (Close φ e β) B x τ sn u) τ + l ^ 2 / 17 := by
  by_cases h : τ x = none
  swap
  · refine le_add_of_le_of_nonneg (ex_mono (fun u => le_of_eq ?_) B τ) (by positivity)
    by_cases a : u.1 = x <;> simp [snap, h, a]
  have k := iid (B.lin τ) (fun _ _ h => ex_mono h B τ) (fun u => u.1 = x ∧ φ u.1 u.2.1 u.2.2) e β0 (fun u h => hb u h.2)
    (fun u u' => u'.2.2 = u.2.2) (p := 1 / Fintype.card Sg.Ct) fun u =>
      (ex_mono (fun _ => ind_mono fun w => ⟨w.1.1, w.2⟩) B τ).trans ((same x u.2.2 B τ).trans_eq (by rw [h]; rfl))
  generalize (1 : ℝ) / Fintype.card Sg.Ct = p at *
  generalize eg : (fun u : Fin3 Sg α => ind (u.1 = x ∧ φ u.1 u.2.1 u.2.2)) = g at k
  generalize eq : (fun u : Fin3 Sg α => B.lin τ _) = q at k
  generalize er : (fun u : Fin3 Sg α => if τ u.1 = none ∧ u.1 ≠ x then _ else _) = r
  refine (ex_mono (ψ := r + (2 * l / 17 - p) • g - q) (fun u => le_of_eq ?_) B τ).trans ?_
  · subst eg eq er
    by_cases a : u.1 = x
    · have : B.lin τ (fun u' => ind ((u.1 = x ∧ φ u.1 u.2.1 u.2.2) ∧ (u'.1 = x ∧ φ u'.1 u'.2.1 u'.2.2) ∧ ¬ u'.2.2 = u.2.2 ∧
          ∑ i, (e u i - e u' i) ^ 2 ≤ 17 / 8 * β ^ 2)) = B.ex (fun u' => ind (u'.1 = x ∧ Close φ e β u u')) τ :=
        congrArg (B.ex · τ) (funext fun u' => congrArg ind (propext (by unfold Close; tauto)))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]; simp [snap, h, a]
    · have : B.lin τ (fun _ => 0) = 0 := map_zero _
      simp [snap, a, ind, this]
  · show B.lin τ _ ≤ B.lin τ r + _
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    nlinarith [sq_nonneg (B.lin τ g - l)]
theorem fork_lin (l : ℝ) (B : Prog Sg α) : ∀ M τ sn, B.Le M → B.ex (fun u => if τ u.1 = none then (2 * l / 17 - 1 / Fintype.card Sg.Ct) *
      ind (φ u.1 u.2.1 u.2.2) else sn u) τ ≤ B.fork (Close φ e β) τ sn + M * (l ^ 2 / 17) := by
  induction B with
  | ask x k ih =>
    rintro (_ | M) τ sn b; cases b.1
    refine (node β0 hb l _ x τ sn).trans ((add_le_add_left (look_le (mk := id) (e := M * (l ^ 2 / 17))
      (k' := fun c τ' => (k c).fork _ τ' (snap (Close φ e β) (.ask x k) x τ sn)) (fun c a => le_trans (le_of_eq ?_) (ih c M _ _ (b.2 c)))
      fun a c => le_trans (le_of_eq ?_) (ih c M _ _ (b.2 c))) _).trans_eq (by simp only [Prog.fork]; push_cast; ring))
    all_goals congr 1; funext u; by_cases q : u.1 = x <;> simp [q, a, update_of_ne]
  | coin k ih => exact fun M τ sn b => avg_le_add fun c => avg_le_add fun y => ih y c M τ sn (b y c)
  | out x a =>
    rintro (_ | M) τ sn b; cases b
    refine (node β0 hb l _ x τ sn).trans (add_le_add (le_of_eq (by simp [Prog.ex, Prog.fork])) (le_mul_of_one_le_left (by positivity) (by simp)))
  | stop => intro M τ sn _; simp only [Prog.ex, Prog.fork]; positivity
omit β0 hb in
/-- the forking bound: eps <= 17 M / |Ct| + sqrt(17 M F), over any instance and tape ω -/
theorem fork17 {Ω : Type} [Fintype Ω] [Nonempty Ω] (B : Ω → Prog Sg α) (φ : Ω → Sg.Pt → α → Sg.Ct → Prop) (β0 : 0 < β) {M} (M0 : 0 < M) (b : ∀ ω, (B ω).Le M)
    (hb : ∀ ω (u : Fin3 Sg α), φ ω u.1 u.2.1 u.2.2 → ∑ i, e u i ^ 2 ≤ β ^ 2) : avg (fun ω => (B ω).val (φ ω) fun _ => none) ≤
      17 * M / Fintype.card Sg.Ct + √(17 * M * avg fun ω => (B ω).fork (Close (φ ω) e β) (fun _ => none) 0) := by
  generalize ee : avg (fun ω => (B ω).val (φ ω) fun _ => none) = ε
  have m : (0 : ℝ) < M := by exact_mod_cast M0
  have k := avg_le_add fun ω => fork_lin β0 (hb ω) (ε / M) (B ω) M (fun _ => none) 0 (b ω)
  have : ∀ ω c, (B ω).ex (fun u => c * ind (φ ω u.1 u.2.1 u.2.2)) (fun _ => none) = c * (B ω).val (φ ω) fun _ => none :=
    fun ω c => by rw [val_ex]; exact ((B ω).lin _).map_smul c _
  simp only [if_true, this, ← mul_avg, ee] at k
  rw [← sub_le_iff_le_add', div_eq_mul_one_div]
  have p0 : (0 : ℝ) ≤ 1 / Fintype.card Sg.Ct := by positivity
  generalize (1 : ℝ) / Fintype.card Sg.Ct = p at *
  rcases le_total (ε - 17 * M * p) 0 with c | c
  · exact c.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    have k := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 17 * M by positivity)
    field_simp at k
    nlinarith [mul_nonneg c (show 0 ≤ 17 * M * p by positivity)]
end EitherOrderSigning
#print axioms EitherOrderSigning.fork17
