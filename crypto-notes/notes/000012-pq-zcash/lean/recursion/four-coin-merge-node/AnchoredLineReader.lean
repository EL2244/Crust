import Mathlib
import ReaderCostBounds
namespace AnchoredLines
open Finset

open Classical in
/-- indicator -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg _

section line
variable {Ω : Type*} [Fintype Ω]
/-- expectation over m i.i.d. draws from q -/
noncomputable def Ex (q : Ω → ℝ) (m : ℕ) (f : (Fin m → Ω) → ℝ) : ℝ :=
  ∑ s : Fin m → Ω, (∏ i, q (s i)) * f s

lemma Ex_succ (q : Ω → ℝ) (m : ℕ) (f : (Fin (m+1) → Ω) → ℝ) :
    Ex q (m+1) f = ∑ ω, q ω * Ex q m (fun s => f (Fin.cons ω s)) := by
  unfold Ex
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

lemma Ex_mono {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) {m : ℕ} {f g : (Fin m → Ω) → ℝ} (h : ∀ s, f s ≤ g s) :
    Ex q m f ≤ Ex q m g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (prod_nonneg fun _ _ => hq _)

lemma sum_w {q : Ω → ℝ} (h1 : ∑ ω, q ω = 1) (m : ℕ) : ∑ s : Fin m → Ω, ∏ i, q (s i) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; simp [h1]

lemma Ex_const {q : Ω → ℝ} (h1 : ∑ ω, q ω = 1) (m : ℕ) (c : ℝ) : Ex q m (fun _ => c) = c := by
  unfold Ex; rw [← sum_mul, sum_w h1, one_mul]

variable {F : Type*}
lemma fixed_pos_bound {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (h1 : ∑ ω, q ω = 1) (T : Ω → Prop) (pos : Ω → F)
    (μ τ : ℝ) (hτ : τ = ∑ ω, q ω * ind (T ω)) (hμ : ∀ x, ∑ ω, q ω * ind (pos ω = x) ≤ μ) (x : F) (m : ℕ) :
    τ * Ex q m (fun s => ind (∀ i, T (s i) → pos (s i) = x)) ≤ τ * (1-τ)^m + μ := by
  have hμ0 : 0 ≤ μ := le_trans (sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)) (hμ x)
  have hτ0 : 0 ≤ τ := hτ ▸ sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)
  have hc : ∑ ω, q ω * (1 - ind (T ω)) = 1 - τ := by
    simp only [mul_sub, mul_one, sum_sub_distrib, h1, hτ]
  have hτ1 : 0 ≤ 1 - τ := hc ▸ sum_nonneg fun ω _ => mul_nonneg (hq ω) (sub_nonneg.2 (ind_le_one _))
  induction m with
  | zero =>
    have := Ex_mono hq (m := 0) (f := fun s => ind (∀ i, T (s i) → pos (s i) = x)) (g := fun _ => 1) (fun s => ind_le_one _)
    rw [Ex_const h1] at this
    nlinarith
  | succ m ih =>
    set E := Ex q m (fun s => ind (∀ i, T (s i) → pos (s i) = x)) with hE
    have key : Ex q (m+1) (fun s => ind (∀ i, T (s i) → pos (s i) = x)) ≤ μ + (1-τ) * E := by
      rw [Ex_succ, ← hc, sum_mul]
      refine le_trans ?_ (add_le_add_left (hμ x) _)
      rw [← sum_add_distrib]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hq ω)
      by_cases hT : T ω
      · rw [ind_pos hT, sub_self, zero_mul, add_zero, ← Ex_const h1 m (ind (pos ω = x))]
        exact Ex_mono hq fun s => ind_mono fun h => by simpa using h 0 (by simpa using hT)
      · rw [ind_neg hT, sub_zero, one_mul]
        have : Ex q m (fun s => ind (∀ i, T ((Fin.cons ω s : Fin (m+1) → Ω) i) → pos ((Fin.cons ω s : Fin (m+1) → Ω) i) = x)) ≤ E :=
          Ex_mono hq fun s => ind_mono fun h i => by simpa using h i.succ
        linarith [ind_nonneg (pos ω = x)]
    have h2 := mul_le_mul_of_nonneg_left key hτ0
    have h3 := mul_le_mul_of_nonneg_left ih hτ1
    rw [pow_succ]; nlinarith

/-- all true trials sit at one position -/
lemma one_pos_bound {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (h1 : ∑ ω, q ω = 1) (T : Ω → Prop) (pos : Ω → F)
    (μ τ : ℝ) (hτ : τ = ∑ ω, q ω * ind (T ω)) (hμ : ∀ x, ∑ ω, q ω * ind (pos ω = x) ≤ μ) (hμ0 : 0 ≤ μ) (m : ℕ) :
    τ * Ex q m (fun s => ind (∀ i i', T (s i) → T (s i') → pos (s i) = pos (s i')))
      ≤ τ * ((1-τ)^m + m*τ*(1-τ)^(m-1)) + μ := by
  have hτ0 : 0 ≤ τ := hτ ▸ sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)
  have hc : ∑ ω, q ω * (1 - ind (T ω)) = 1 - τ := by
    simp only [mul_sub, mul_one, sum_sub_distrib, h1, hτ]
  have hτ1 : 0 ≤ 1 - τ := hc ▸ sum_nonneg fun ω _ => mul_nonneg (hq ω) (sub_nonneg.2 (ind_le_one _))
  induction m with
  | zero =>
    have := Ex_mono hq (m := 0) (f := fun s => ind (∀ i i', T (s i) → T (s i') → pos (s i) = pos (s i'))) (g := fun _ => 1) (fun s => ind_le_one _)
    rw [Ex_const h1] at this
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    nlinarith
  | succ m ih =>
    set E := Ex q m (fun s => ind (∀ i i', T (s i) → T (s i') → pos (s i) = pos (s i'))) with hE
    have key : τ * Ex q (m+1) (fun s => ind (∀ i i', T (s i) → T (s i') → pos (s i) = pos (s i')))
        ≤ τ * (τ * (1-τ)^m + μ) + (1-τ) * (τ * E) := by
      have e : τ * (τ * (1-τ)^m + μ) + (1-τ) * (τ * E)
          = ∑ ω, q ω * (ind (T ω) * (τ * (1-τ)^m + μ) + (1 - ind (T ω)) * (τ * E)) := by
        simp only [mul_add (q _), ← mul_assoc (q _), sum_add_distrib, ← sum_mul, hc, ← hτ]
      rw [e, Ex_succ, mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hq ω)
      by_cases hT : T ω
      · rw [ind_pos hT, sub_self, zero_mul, add_zero, one_mul]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ0) (fixed_pos_bound hq h1 T pos μ τ hτ hμ (pos ω) m)
        exact Ex_mono hq fun s => ind_mono fun h i hi => by
          simpa using h i.succ 0 (by simpa using hi) (by simpa using hT)
      · rw [ind_neg hT, sub_zero, one_mul, zero_mul, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ hτ0
        exact Ex_mono hq fun s => ind_mono fun h i i' => by simpa using h i.succ i'.succ
    have h3 := mul_le_mul_of_nonneg_left ih hτ1
    have e2 : ((1-τ)^(m+1) + ((m+1 : ℕ):ℝ)*τ*(1-τ)^(m+1-1))
        = (1-τ) * ((1-τ)^m + m*τ*(1-τ)^(m-1)) + τ * (1-τ)^m := by
      cases m with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [e2]; nlinarith

variable [Field F] {V : Type*} [AddCommGroup V] [Module F V]
/-- slope v is seen from the anchor ω0 at two distinct nonzero t -/
def Seen (pos : Ω → F) (sg : Ω → V) {m : ℕ} (ω0 : Ω) (s : Fin m → Ω) (v : V) : Prop :=
  ∃ i i', pos (s i) ≠ pos ω0 ∧ pos (s i') ≠ pos ω0 ∧ pos (s i) ≠ pos (s i') ∧
    sg (s i) - sg ω0 = (pos (s i) - pos ω0) • v ∧ sg (s i') - sg ω0 = (pos (s i') - pos ω0) • v
/-- any rule that outputs a slope seen twice, and erases only if there is none (taking the first such slope is one such rule) -/
def Sel (pos : Ω → F) (sg : Ω → V) {m : ℕ} (sel : Ω → (Fin m → Ω) → Option V) : Prop :=
  ∀ ω0 s, (∀ v, sel ω0 s = some v → Seen pos sg ω0 s v) ∧ (sel ω0 s = none → ∀ v, ¬ Seen pos sg ω0 s v)

omit [Fintype Ω] in
lemma Sel_exists (pos : Ω → F) (sg : Ω → V) (m : ℕ) : ∃ sel : Ω → (Fin m → Ω) → Option V, Sel pos sg sel := by
  classical
  refine ⟨fun ω0 s => if h : ∃ v, Seen pos sg ω0 s v then some h.choose else none, fun ω0 s => ?_⟩
  by_cases h : ∃ v, Seen pos sg ω0 s v
  · simp only [dif_pos h]
    exact ⟨fun v hv => (Option.some.inj hv) ▸ h.choose_spec, by simp⟩
  · simp only [dif_neg h]
    exact ⟨by simp, fun _ v hv => h ⟨v, hv⟩⟩

/-- a wrong slope confirmed by the pair (x,σ),(x',σ') from a true anchor at x0 -/
def Rw (c y : V) (x x' : F) (σ σ' : V) (x0 : F) : Prop :=
  x ≠ x' ∧ ∃ v, v ≠ y ∧ σ - (c + x0 • y) = (x - x0) • v ∧ σ' - (c + x0 • y) = (x' - x0) • v

lemma Rw_unique {c y : V} {x x' : F} {σ σ' : V} {x0 x1 : F} (h0 : Rw c y x x' σ σ' x0) (h1 : Rw c y x x' σ σ' x1) :
    x0 = x1 := by
  obtain ⟨hx, v, hv, a, b⟩ := h0
  obtain ⟨-, w, -, a', b'⟩ := h1
  have e : (x - x') • (v - w) = 0 := by
    linear_combination (norm := module) b - a + a' - b'
  have hvw : v = w := sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hx))
  subst hvw
  have e2 : (x0 - x1) • (v - y) = 0 := by
    linear_combination (norm := module) a - a'
  exact sub_eq_zero.1 ((smul_eq_zero.1 e2).resolve_right (sub_ne_zero.2 hv))

omit [Fintype Ω] in
lemma cost_le (pos : Ω → F) (sg : Ω → V) {m : ℕ} {sel : Ω → (Fin m → Ω) → Option V} (hs : Sel pos sg sel)
    (c y : V) (ω0 : Ω) (h0 : sg ω0 = c + pos ω0 • y) (s : Fin m → Ω) :
    (cost (sel ω0 s) y : ℝ) ≤
      ind (∀ i i', sg (s i) = c + pos (s i) • y → sg (s i') = c + pos (s i') • y → pos (s i) = pos (s i'))
      + ∑ i, ind (pos ω0 = pos (s i))
      + ∑ p : Fin m × Fin m, ind (Rw c y (pos (s p.1)) (pos (s p.2)) (sg (s p.1)) (sg (s p.2)) (pos ω0)) := by
  have n1 := ind_nonneg (∀ i i', sg (s i) = c + pos (s i) • y → sg (s i') = c + pos (s i') • y → pos (s i) = pos (s i'))
  have n2 : 0 ≤ ∑ i, ind (pos ω0 = pos (s i)) := sum_nonneg fun _ _ => ind_nonneg _
  have n3 : 0 ≤ ∑ p : Fin m × Fin m, ind (Rw c y (pos (s p.1)) (pos (s p.2)) (sg (s p.1)) (sg (s p.2)) (pos ω0)) :=
    sum_nonneg fun _ _ => ind_nonneg _
  have single : ∀ i, pos ω0 = pos (s i) → 1 ≤ ∑ i, ind (pos ω0 = pos (s i)) := fun i hi => by
    rw [← ind_pos hi]
    exact single_le_sum (f := fun i => ind (pos ω0 = pos (s i))) (fun _ _ => ind_nonneg _) (mem_univ i)
  unfold cost
  split_ifs with ha hb
  · by_cases hB : ∀ i i', sg (s i) = c + pos (s i) • y → sg (s i') = c + pos (s i') • y → pos (s i) = pos (s i')
    · rw [ind_pos hB]; push_cast; linarith
    · push Not at hB
      obtain ⟨i, i', t, t', hne⟩ := hB
      by_cases e : pos ω0 = pos (s i)
      · have := single i e; push_cast; linarith
      by_cases e' : pos ω0 = pos (s i')
      · have := single i' e'; push_cast; linarith
      exact absurd ⟨i, i', Ne.symm e, Ne.symm e', hne, by rw [t, h0]; module, by rw [t', h0]; module⟩
        ((hs ω0 s).2 ha y)
  · push_cast; linarith
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ha
    have hvy : v ≠ y := fun h => hb (h ▸ hv)
    obtain ⟨i, i', -, -, hne, a, b⟩ := (hs ω0 s).1 v hv
    rw [h0] at a b
    have hii : (i, i') ≠ (i', i) := fun h => hne (by rw [(Prod.mk.inj h).1])
    have := sum_le_sum_of_subset_of_nonneg (s := {(i,i'),(i',i)}) (t := univ)
      (f := fun p : Fin m × Fin m => ind (Rw c y (pos (s p.1)) (pos (s p.2)) (sg (s p.1)) (sg (s p.2)) (pos ω0)))
      (subset_univ _) (fun _ _ _ => ind_nonneg _)
    rw [sum_pair hii, ind_pos ⟨hne, v, hvy, a, b⟩, ind_pos ⟨hne.symm, v, hvy, b, a⟩] at this
    push_cast; linarith

/-- One line: anchor and the m useful trials i.i.d. from q. -/
theorem line {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (h1 : ∑ ω, q ω = 1) (pos : Ω → F) (sg : Ω → V) (c y : V)
    (μ : ℝ) (hμ : ∀ x, ∑ ω, q ω * ind (pos ω = x) ≤ μ) {m : ℕ} (hm : 6 ≤ m)
    {sel : Ω → (Fin m → Ω) → Option V} (hs : Sel pos sg sel) :
    ∑ ω0, q ω0 * ind (sg ω0 = c + pos ω0 • y) * Ex q m (fun s => (cost (sel ω0 s) y : ℝ))
      ≤ 0.84/((m:ℝ)-2) * (∑ ω, q ω * ind (¬ sg ω = c + pos ω • y)) + 1.25 * m^2 * μ := by
  have hμ0 : 0 ≤ μ := le_trans (sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)) (hμ 0)
  set τ := ∑ ω, q ω * ind (sg ω = c + pos ω • y) with hτ
  have hτ0 : 0 ≤ τ := sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)
  have hc : ∑ ω, q ω * ind (¬ sg ω = c + pos ω • y) = 1 - τ := by
    rw [hτ, ← h1, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : sg ω = c + pos ω • y
    · rw [ind_pos h, ind_neg (not_not.2 h)]; ring
    · rw [ind_pos h, ind_neg h]; ring
  have hτ1 : 0 ≤ 1 - τ := hc ▸ sum_nonneg fun ω _ => mul_nonneg (hq ω) (ind_nonneg _)
  have hone : ∀ R : F → Prop, (∀ a b, R a → R b → a = b) → ∑ ω, q ω * ind (R (pos ω)) ≤ μ := by
    intro R hR
    by_cases h : ∃ a, R a
    · obtain ⟨a, ha⟩ := h
      exact le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ind_mono fun h => hR _ _ h ha) (hq ω)) (hμ a)
    · rw [sum_eq_zero fun ω _ => by rw [ind_neg fun h' => h ⟨_, h'⟩, mul_zero]]; exact hμ0
  have hfix : ∀ s : Fin m → Ω, ∑ ω0, q ω0 * ind (sg ω0 = c + pos ω0 • y) * (cost (sel ω0 s) y : ℝ) ≤
      τ * ind (∀ i i', sg (s i) = c + pos (s i) • y → sg (s i') = c + pos (s i') • y → pos (s i) = pos (s i'))
       + (m * μ + m^2 * μ) := by
    intro s
    have a1 : ∑ ω0, q ω0 * ∑ i, ind (pos ω0 = pos (s i)) ≤ m * μ := by
      simp only [mul_sum]; rw [sum_comm]
      refine le_trans (sum_le_sum fun i _ => hμ _) (by simp)
    have a2 : ∑ ω0, q ω0 * ∑ p : Fin m × Fin m, ind (Rw c y (pos (s p.1)) (pos (s p.2)) (sg (s p.1)) (sg (s p.2)) (pos ω0)) ≤ m^2 * μ := by
      simp only [mul_sum]; rw [sum_comm]
      refine le_trans (sum_le_sum fun p _ => hone _ fun a b => Rw_unique) (by simp [sq])
    refine le_trans ?_ (add_le_add_right (add_le_add a1 a2) _)
    rw [hτ, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω0 _ => ?_
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hq _)
    by_cases h : sg ω0 = c + pos ω0 • y
    · rw [ind_pos h, one_mul, one_mul, ← add_assoc]; exact cost_le pos sg hs c y ω0 h s
    · rw [ind_neg h, zero_mul, zero_mul, zero_add]
      exact add_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (sum_nonneg fun _ _ => ind_nonneg _)
  have swap : ∑ ω0, q ω0 * ind (sg ω0 = c + pos ω0 • y) * Ex q m (fun s => (cost (sel ω0 s) y : ℝ))
      = Ex q m (fun s => ∑ ω0, q ω0 * ind (sg ω0 = c + pos ω0 • y) * (cost (sel ω0 s) y : ℝ)) := by
    unfold Ex; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [swap, hc]
  refine le_trans (Ex_mono hq hfix) ?_
  have split : ∀ (f : (Fin m → Ω) → ℝ) (d : ℝ), Ex q m (fun s => τ * f s + d) = τ * Ex q m f + d := by
    intro f d
    unfold Ex
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_w h1, one_mul, mul_sum, mul_left_comm τ]
  rw [split]
  have b0 := one_pos_bound hq h1 (fun ω => sg ω = c + pos ω • y) pos μ τ hτ hμ hμ0 m
  have g := g_bound m hm τ hτ0 (by linarith)
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have : (1 + m + m^2 : ℝ) * μ ≤ 1.25 * m^2 * μ := mul_le_mul_of_nonneg_right (by nlinarith) hμ0
  nlinarith
end line

section global
variable {Ω : Type*} [Fintype Ω] {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- law of a useful continuation on the class l: ν conditioned on (κ = l and U) -/
noncomputable def cond {L : Type*} (ν : Ω → ℝ) (U : Ω → Prop) (κ : Ω → L) (l : L) (ω : Ω) : ℝ :=
  ν ω * ind (κ ω = l ∧ U ω) / ∑ ω', ν ω' * ind (κ ω' = l ∧ U ω')

lemma cond_nonneg {L : Type*} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (U : Ω → Prop) (κ : Ω → L) (l : L) (ω : Ω) :
    0 ≤ cond ν U κ l ω :=
  div_nonneg (mul_nonneg (hν _) (ind_nonneg _)) (sum_nonneg fun _ _ => mul_nonneg (hν _) (ind_nonneg _))

lemma cond_sum {L : Type*} {ν : Ω → ℝ} (U : Ω → Prop) (κ : Ω → L) (l : L)
    (h : ∑ ω', ν ω' * ind (κ ω' = l ∧ U ω') ≠ 0) : ∑ ω, cond ν U κ l ω = 1 := by
  unfold cond; rw [← sum_div, div_self h]

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

lemma sum_classes {L : Type*} [DecidableEq L] (κ : Ω → L) (f : L → Ω → ℝ) :
    ∑ ω, f (κ ω) ω = ∑ l ∈ univ.image κ, ∑ ω, ind (κ ω = l) * f l ω := by
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (κ ω), ind_pos rfl, one_mul]
  · intro l _ hl; rw [ind_neg (Ne.symm hl), zero_mul]
  · intro h; exact absurd (mem_image_of_mem _ (mem_univ _)) h

/-- one direction, all classes -/
theorem lines {L : Type*} [DecidableEq L] {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (U Tr : Ω → Prop) (κ : Ω → L)
    (pos : Ω → F) (sg : Ω → V) (y : V)
    (hT : ∀ l, ∃ c, ∀ ω, κ ω = l → (Tr ω ↔ sg ω = c + pos ω • y))
    (M : L → ℝ) (hM : ∀ l x, ∑ ω, ν ω * ind (κ ω = l ∧ pos ω = x) ≤ M l)
    (μ : ℝ) (hμ : ∑ l ∈ univ.image κ, M l ≤ μ) {m : ℕ} (hm : 6 ≤ m)
    {sel : Ω → (Fin m → Ω) → Option V} (hs : Sel pos sg sel) :
    ∑ ω0, ν ω0 * ind (U ω0 ∧ Tr ω0) * Ex (cond ν U κ (κ ω0)) m (fun s => (cost (sel ω0 s) y : ℝ))
      ≤ 0.84/((m:ℝ)-2) * (∑ ω, ν ω * ind (U ω ∧ ¬ Tr ω)) + 1.25 * m^2 * μ := by
  rw [sum_classes κ (fun l ω0 => ν ω0 * ind (U ω0 ∧ Tr ω0) * Ex (cond ν U κ l) m (fun s => (cost (sel ω0 s) y : ℝ))),
    sum_classes κ (fun _ ω => ν ω * ind (U ω ∧ ¬ Tr ω))]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hμ (by positivity)) _)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  obtain ⟨c, hc⟩ := hT l
  have hM0 : 0 ≤ M l := le_trans (sum_nonneg fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)) (hM l 0)
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hal : 0 ≤ 0.84/((m:ℝ)-2) := div_nonneg (by norm_num) (by linarith)
  set P := ∑ ω', ν ω' * ind (κ ω' = l ∧ U ω') with hP
  have hP0 : 0 ≤ P := sum_nonneg fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)
  have hfac : ∀ ω, ν ω * ind (κ ω = l ∧ U ω) = P * cond ν U κ l ω := by
    intro ω
    by_cases h0 : P = 0
    · rw [h0, zero_mul]
      exact (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)).1 h0 ω (mem_univ _)
    · unfold cond; rw [← hP]; field_simp
  have e1 : ∀ ω, ind (κ ω = l) * (ν ω * ind (U ω ∧ Tr ω)) = P * (cond ν U κ l ω * ind (sg ω = c + pos ω • y)) := by
    intro ω
    rw [← mul_assoc P, ← hfac]
    by_cases h : κ ω = l
    · rw [← hc ω h, ind_and, ind_and]; ring
    · rw [ind_and (κ ω = l), ind_neg h]; ring
  have e2 : ∀ ω, ind (κ ω = l) * (ν ω * ind (U ω ∧ ¬ Tr ω)) = P * (cond ν U κ l ω * ind (¬ sg ω = c + pos ω • y)) := by
    intro ω
    rw [← mul_assoc P, ← hfac]
    by_cases h : κ ω = l
    · rw [← hc ω h, ind_and, ind_and]; ring
    · rw [ind_and (κ ω = l), ind_neg h]; ring
  simp only [← mul_assoc (ind (κ _ = l)) _ (Ex _ _ _), e1, e2, mul_assoc P, ← mul_sum]
  rcases hP0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [zero_mul, mul_zero, zero_add]; positivity
  · have hpt : ∀ x, ∑ ω, cond ν U κ l ω * ind (pos ω = x) ≤ M l / P := by
      intro x
      rw [le_div_iff₀ h0, sum_mul]
      refine le_trans (sum_le_sum fun ω _ => ?_) (hM l x)
      rw [mul_comm _ P, ← mul_assoc, ← hfac, mul_assoc, ← ind_and]
      exact mul_le_mul_of_nonneg_left (ind_mono fun h => ⟨h.1.1, h.2⟩) (hν ω)
    have := mul_le_mul_of_nonneg_left
      (line (cond_nonneg hν U κ l) (cond_sum U κ l h0.ne') pos sg c y (M l / P) hpt hm hs) h0.le
    refine this.trans (le_of_eq ?_)
    field_simp

lemma marginal {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] (w : J → X → ℝ) (hw : ∀ j, ∑ x, w j x = 1)
    (j0 : J) (f : X → ℝ) : ∑ S : J → X, (∏ j, w j (S j)) * f (S j0) = ∑ x, w j0 x * f x := by
  have := Finset.prod_univ_sum (fun _ : J => (univ : Finset X)) (fun j x => w j x * if j = j0 then f x else 1)
  rw [Fintype.piFinset_univ] at this
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true] at this
  rw [← this, prod_eq_single j0]
  · simp
  · intro j _ hj; simp [hj, hw]
  · simp

variable {k : ℕ}
/-- Enc_a(om) = om a -/
def Enc (a : Fin k → F) (om : Fin k → V) : V := ∑ i, a i • om i
/-- direction u = (1,z,..,z^(k-1)) -/
def dir (k : ℕ) (z : F) : Fin k → F := fun i => z ^ (i:ℕ)
/-- A u -/
def lineGrp (A : AddSubgroup F) (u : Fin k → F) : AddSubgroup (Fin k → F) :=
  A.map (LinearMap.toSpanSingleton F (Fin k → F) u).toAddMonoidHom
/-- the coset a + A u -/
def coset (A : AddSubgroup F) (u a : Fin k → F) : (Fin k → F) ⧸ lineGrp A u := QuotientAddGroup.mk a

lemma coset_eq (A : AddSubgroup F) (u a a' : Fin k → F) :
    coset A u a = coset A u a' ↔ ∃ t ∈ A, a' = a + t • u := by
  unfold coset lineGrp
  rw [QuotientAddGroup.eq, AddSubgroup.mem_map]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [h]; abel

/-- on a coset the parameter t is the difference of first coordinates -/
lemma coset_pos (hk : 0 < k) (A : AddSubgroup F) (z : F) {a a' : Fin k → F}
    (h : coset A (dir k z) a = coset A (dir k z) a') : a' = a + (a' ⟨0, hk⟩ - a ⟨0, hk⟩) • dir k z := by
  obtain ⟨t, -, rfl⟩ := (coset_eq _ _ _ _).1 h
  simp [dir]

/-- bounded-distance decoder: if some word is within erasures+2 errors ≤ k, returns such a word -/
def Dec {J : Type*} [Fintype J] (z : J → F) (dec : (J → Option V) → Option (Fin k → V)) : Prop :=
  ∀ y om, ∑ j, cost (y j) (Enc (dir k (z j)) om) ≤ k →
    ∃ om', dec y = some om' ∧ ∑ j, cost (y j) (Enc (dir k (z j)) om') ≤ k

lemma Dec_exists {J : Type*} [Fintype J] (z : J → F) : ∃ dec : (J → Option V) → Option (Fin k → V), Dec z dec := by
  classical
  refine ⟨fun y => if h : ∃ om, ∑ j, cost (y j) (Enc (dir k (z j)) om) ≤ k then some h.choose else none, fun y om h => ?_⟩
  have h' : ∃ om, ∑ j, cost (y j) (Enc (dir k (z j)) om) ≤ k := ⟨om, h⟩
  exact ⟨h'.choose, by simp [h'], h'.choose_spec⟩

/-- Pr[anchor needed and true, the reader does not return om]; for each direction j the m useful trials are i.i.d.
from ν conditioned on U and on the coset a0 + A u_j, independently over j. -/
noncomputable def failMass {J : Type*} [Fintype J] [DecidableEq J] (ν : Ω → ℝ) (U : Ω → Prop)
    (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F) (z : J → F) (m : ℕ)
    (sel : J → Ω → (Fin m → Ω) → Option V) (dec : (J → Option V) → Option (Fin k → V)) (om : Fin k → V) : ℝ :=
  ∑ ω0, ν ω0 * ind (U ω0 ∧ sg ω0 = Enc (a ω0) om) *
    ∑ S : J → Fin m → Ω,
      (∏ j, ∏ i, cond ν U (fun ω => coset A (dir k (z j)) (a ω)) (coset A (dir k (z j)) (a ω0)) (S j i))
        * ind (dec (fun j => sel j ω0 (S j)) ≠ some om)

open Classical in
/-- The bound of get_fail_bound with μ ≥ the sum over cosets of a bound on the largest point mass in the coset. -/
theorem get_fail_bound' {J : Type*} [Fintype J] [DecidableEq J] (hk : 0 < k) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F)
    (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k)
    (M : ∀ j, ((Fin k → F) ⧸ lineGrp A (dir k (z j))) → ℝ)
    (hM : ∀ j p, ∑ ω, ν ω * ind (a ω = p) ≤ M j (coset A (dir k (z j)) p))
    (μ : ℝ) (hμ : ∀ j, ∑ l ∈ univ.image (fun ω => coset A (dir k (z j)) (a ω)), M j l ≤ μ)
    {m : ℕ} (hm : 6 ≤ m) (sel : J → Ω → (Fin m → Ω) → Option V)
    (hs : ∀ j, Sel (fun ω => a ω ⟨0, hk⟩) sg (sel j))
    (dec : (J → Option V) → Option (Fin k → V)) (hd : Dec z dec) (om : Fin k → V) :
    failMass ν U a sg A z m sel dec om
      ≤ 1.68/((m:ℝ)-2) * (∑ ω, ν ω * ind (U ω ∧ ¬ sg ω = Enc (a ω) om)) + 2.5 * m^2 * μ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hline : ∀ j, ∑ ω0, ν ω0 * ind (U ω0 ∧ sg ω0 = Enc (a ω0) om) *
      Ex (cond ν U (fun ω => coset A (dir k (z j)) (a ω)) (coset A (dir k (z j)) (a ω0))) m
        (fun s => (cost (sel j ω0 s) (Enc (dir k (z j)) om) : ℝ))
      ≤ 0.84/((m:ℝ)-2) * (∑ ω, ν ω * ind (U ω ∧ ¬ sg ω = Enc (a ω) om)) + 1.25 * m^2 * μ := by
    intro j
    refine lines hν U (fun ω => sg ω = Enc (a ω) om) (fun ω => coset A (dir k (z j)) (a ω))
      (fun ω => a ω ⟨0, hk⟩) sg _ ?_ (M j) ?_ μ (hμ j) hm (hs j)
    · intro l
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective l
      refine ⟨Enc p om - p ⟨0, hk⟩ • Enc (dir k (z j)) om, fun ω h => ?_⟩
      have h' := coset_pos hk A (z j) (show coset A (dir k (z j)) p = coset A (dir k (z j)) (a ω) from h.symm)
      have : Enc (a ω) om = Enc p om - p ⟨0, hk⟩ • Enc (dir k (z j)) om + a ω ⟨0, hk⟩ • Enc (dir k (z j)) om := by
        generalize a ω ⟨0, hk⟩ = x at h'
        rw [h']
        simp only [Enc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, ← smul_sum]
        module
      rw [this]
    · intro l x
      by_cases h : ∃ ω, coset A (dir k (z j)) (a ω) = l ∧ a ω ⟨0, hk⟩ = x
      · obtain ⟨ω1, rfl, rfl⟩ := h
        refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (hν ω)) (hM j (a ω1))
        have := coset_pos hk A (z j) h.1.symm
        rw [h.2] at this; simpa using this
      · rw [sum_eq_zero fun ω _ => by rw [ind_neg fun h' => h ⟨_, h'⟩, mul_zero]]
        obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective l
        exact le_trans (sum_nonneg fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)) (hM j p)
  have markov : ∀ y : J → Option V, (k:ℝ) * ind (dec y ≠ some om) ≤ ∑ j, (cost (y j) (Enc (dir k (z j)) om) : ℝ) := by
    intro y
    by_cases h : ∑ j, cost (y j) (Enc (dir k (z j)) om) ≤ k
    · obtain ⟨om', e, h'⟩ := hd y om h
      rw [← rs_unique k z hz hJ y om om' h h'] at e
      rw [ind_neg (not_not.2 e), mul_zero]; positivity
    · have : (k:ℝ) ≤ ∑ j, (cost (y j) (Enc (dir k (z j)) om) : ℝ) := by exact_mod_cast (not_le.1 h).le
      nlinarith [ind_le_one (dec y ≠ some om)]
  have tot := sum_le_sum (s := univ) fun j _ => hline j
  rw [sum_const, card_univ, hJ, sum_comm] at tot
  refine le_of_mul_le_mul_left ?_ hk'
  refine le_trans ?_ (tot.trans (le_of_eq (by simp only [nsmul_eq_mul]; push_cast; ring)))
  unfold failMass
  rw [mul_sum]
  refine sum_le_sum fun ω0 _ => ?_
  rw [← mul_sum, mul_left_comm]
  by_cases h0 : ν ω0 * ind (U ω0 ∧ sg ω0 = Enc (a ω0) om) = 0
  · rw [h0]; simp
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν _) (ind_nonneg _))
  have hU : U ω0 := by by_contra h; exact h0 (by rw [ind_neg fun h' => h h'.1, mul_zero])
  have hn : ν ω0 ≠ 0 := left_ne_zero_of_mul h0
  have hw : ∀ j, ∑ s : Fin m → Ω, ∏ i, cond ν U (fun ω => coset A (dir k (z j)) (a ω)) (coset A (dir k (z j)) (a ω0)) (s i) = 1 := by
    intro j
    refine sum_w (cond_sum U _ _ fun h => hn ?_) m
    have := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)).1 h ω0 (mem_univ _)
    rwa [ind_pos ⟨rfl, hU⟩, mul_one] at this
  unfold Ex
  simp only [← marginal _ hw]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (markov fun j => sel j ω0 (S j))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => cond_nonneg hν _ _ _ _)

/-- μ bounds the conditional point mass of the coin on every coset a + A u_j. -/
theorem get_fail_bound {J : Type*} [Fintype J] [DecidableEq J] (hk : 0 < k) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (h1 : ∑ ω, ν ω = 1)
    (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F)
    (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k) (μ : ℝ)
    (hμ : ∀ j p, ∑ ω, ν ω * ind (a ω = p) ≤ μ * ∑ ω, ν ω * ind (∃ t ∈ A, p = a ω + t • dir k (z j)))
    {m : ℕ} (hm : 6 ≤ m) (sel : J → Ω → (Fin m → Ω) → Option V)
    (hs : ∀ j, Sel (fun ω => a ω ⟨0, hk⟩) sg (sel j))
    (dec : (J → Option V) → Option (Fin k → V)) (hd : Dec z dec) (om : Fin k → V) :
    failMass ν U a sg A z m sel dec om
      ≤ 1.68/((m:ℝ)-2) * (∑ ω, ν ω * ind (U ω ∧ ¬ sg ω = Enc (a ω) om)) + 2.5 * m^2 * μ := by
  classical
  refine get_fail_bound' hk hν U a sg A z hz hJ
    (fun j l => μ * ∑ ω, ν ω * ind (coset A (dir k (z j)) (a ω) = l)) ?_ μ ?_ hm sel hs dec hd om
  · intro j p; simp only [coset_eq]; exact hμ j p
  · intro j
    rw [← mul_sum]
    have := sum_classes (fun ω => coset A (dir k (z j)) (a ω)) (fun _ ω => ν ω)
    simp only [mul_comm (ν _)]
    rw [h1] at this
    refine le_of_eq ?_
    convert mul_one μ using 2
    convert this.symm

/-- For uniform challenges over a finite field, μ = 1/|F|. -/
theorem get_fail_uniform [Fintype F] {J : Type*} [Fintype J] [DecidableEq J] (hk : 0 < k) {ν : Ω → ℝ}
    (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V)
    (hu : ∀ p, ∑ ω, ν ω * ind (a ω = p) = 1 / (Fintype.card F : ℝ) ^ k)
    (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k)
    {m : ℕ} (hm : 6 ≤ m) (sel : J → Ω → (Fin m → Ω) → Option V)
    (hs : ∀ j, Sel (fun ω => a ω ⟨0, hk⟩) sg (sel j))
    (dec : (J → Option V) → Option (Fin k → V)) (hd : Dec z dec) (om : Fin k → V) :
    failMass ν U a sg ⊤ z m sel dec om ≤ 1.68/((m:ℝ)-2) * (∑ ω, ν ω * ind (U ω ∧ ¬ sg ω = Enc (a ω) om))
      + 2.5 * m^2 * (1 / Fintype.card F) := by
  classical
  refine get_fail_bound hk hν h1 U a sg ⊤ z hz hJ _ (fun j p => ?_) hm sel hs dec hd om
  have e : ∀ ω, ind (∃ t ∈ (⊤ : AddSubgroup F), p = a ω + t • dir k (z j)) =
      ∑ t : F, ind (a ω = p - t • dir k (z j)) := fun ω => by
    by_cases h : ∃ t ∈ (⊤ : AddSubgroup F), p = a ω + t • dir k (z j)
    · rw [ind_pos h]
      obtain ⟨t, -, ht⟩ := h
      rw [sum_eq_single t (fun t' _ hne => ind_neg fun h' => hne ?_) (by simp), ind_pos (by rw [ht]; simp)]
      have := congrFun h' ⟨0, hk⟩
      rw [ht] at this
      simp only [dir, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, pow_zero, smul_eq_mul, mul_one] at this
      linear_combination this
    · rw [ind_neg h]
      exact (sum_eq_zero fun t _ => ind_neg fun h' => h ⟨t, trivial, by rw [h']; simp⟩).symm
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [e, mul_sum]
  rw [hu, sum_comm]
  simp only [← mul_sum, hu, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

/-- A decoder that never answers fails on every true start. -/
theorem failMass_none {J : Type*} [Fintype J] [DecidableEq J] {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (U : Ω → Prop) (a : Ω → Fin k → F) (sg : Ω → V) (A : AddSubgroup F) (z : J → F) (m : ℕ)
    (sel : J → Ω → (Fin m → Ω) → Option V) (om : Fin k → V) :
    failMass ν U a sg A z m sel (fun _ => none) om = ∑ ω, ν ω * ind (U ω ∧ sg ω = Enc (a ω) om) := by
  classical
  refine sum_congr rfl fun ω0 _ => ?_
  by_cases h : ν ω0 = 0 ∨ ¬ (U ω0 ∧ sg ω0 = Enc (a ω0) om)
  · rcases h with h | h
    · simp [h]
    · simp [ind_neg h]
  push Not at h
  have hs : ∀ j, ∑ s : Fin m → Ω, ∏ i, cond ν U (fun ω => coset A (dir k (z j)) (a ω))
      (coset A (dir k (z j)) (a ω0)) (s i) = 1 := fun j => sum_w (cond_sum _ _ _ (ne_of_gt ?_)) m
  · have := prod_univ_sum (fun _ : J => (univ : Finset (Fin m → Ω))) fun j s => ∏ i,
      cond ν U (fun ω => coset A (dir k (z j)) (a ω)) (coset A (dir k (z j)) (a ω0)) (s i)
    simp only [hs, prod_const_one, Fintype.piFinset_univ] at this
    simp only [ind_pos (show (none : Option (Fin k → V)) ≠ some om by simp), mul_one, ← this]
  · refine lt_of_lt_of_le ?_ (single_le_sum (fun ω _ => mul_nonneg (hν ω) (ind_nonneg _)) (mem_univ ω0))
    rw [ind_pos ⟨rfl, h.2.1⟩, mul_one]
    exact lt_of_le_of_ne (hν ω0) h.1.symm
end global
#print axioms line
#print axioms get_fail_bound'
#print axioms get_fail_bound
#print axioms get_fail_uniform
#print axioms failMass_none
#print axioms Sel_exists
#print axioms Dec_exists
end AnchoredLines
