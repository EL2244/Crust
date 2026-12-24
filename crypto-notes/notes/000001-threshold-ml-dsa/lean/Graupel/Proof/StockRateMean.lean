import Mathlib
noncomputable section
namespace Graupel.Proof.Sign.Stock
open Classical Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Draw (ι : Type) := ι → Fin 9
def co (c : ι) (ω : Draw ι) : ℝ := ((ω c : ℕ) : ℝ) - 4
def mean (f : Draw ι → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card (Draw ι)

theorem card_pos : (0 : ℝ) < Fintype.card (Draw ι) := Nat.cast_pos.2 Fintype.card_pos
theorem mean_add (f g : Draw ι → ℝ) : mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]
theorem mean_sub (f g : Draw ι → ℝ) : mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]
theorem mean_smul (a : ℝ) (f : Draw ι → ℝ) : mean (fun ω => a * f ω) = a * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]
theorem mean_sum {T : Type} (s : Finset T) (f : T → Draw ι → ℝ) :
    mean (fun ω => ∑ t ∈ s, f t ω) = ∑ t ∈ s, mean (f t) := by
  simp only [mean, ← sum_div]; rw [sum_comm]
theorem mean_const (a : ℝ) : mean (fun _ : Draw ι => a) = a := by
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]; field_simp [card_pos.ne']
theorem mean_le {f g : Draw ι → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) card_pos.le
theorem mean_congr {f g : Draw ι → ℝ} (h : ∀ ω, f ω = g ω) : mean f = mean g := by
  simp only [mean, h]

def flip (c : ι) (ω : Draw ι) : Draw ι := update ω c (Fin.rev (ω c))
omit [Fintype ι] in
theorem flip_flip (c : ι) : Involutive (flip c) := fun ω => by
  funext d
  by_cases h : d = c
  · subst h; simp [flip]
  · simp [flip, h]
omit [Fintype ι] in
theorem co_flip (c : ι) (ω : Draw ι) : co c (flip c ω) = -co c ω := by
  have := (ω c).isLt
  simp only [co, flip, update_self, Fin.val_rev]
  rw [Nat.cast_sub (by omega)]; push_cast; ring
omit [Fintype ι] in
theorem co_flip_ne {c d : ι} (h : d ≠ c) (ω : Draw ι) : co d (flip c ω) = co d ω := by
  simp [co, flip, h]
theorem mean_odd (c : ι) {f : Draw ι → ℝ} (h : ∀ ω, f (flip c ω) = -f ω) : mean f = 0 := by
  have := Equiv.sum_comp (flip_flip c).toPerm f
  simp only [Involutive.coe_toPerm, h, sum_neg_distrib] at this
  simp only [mean, show ∑ ω, f ω = 0 by linarith, zero_div]

def Reads (U : Finset ι) (f : Draw ι → ℝ) : Prop := ∀ ω ω', (∀ c ∈ U, ω c = ω' c) → f ω = f ω'
def Avoids (U : Finset ι) (g : Draw ι → ℝ) : Prop := ∀ ω ω', (∀ c ∉ U, ω c = ω' c) → g ω = g ω'
theorem mean_mul {U : Finset ι} {f g : Draw ι → ℝ} (hf : Reads U f) (hg : Avoids U g) :
    mean (fun ω => f ω * g ω) = mean f * mean g := by
  let mix (ω ω' : Draw ι) : Draw ι := fun c => if c ∈ U then ω c else ω' c
  let σ (x : Draw ι × Draw ι) : Draw ι × Draw ι := (mix x.1 x.2, mix x.2 x.1)
  have inv : Involutive σ := fun x => Prod.ext (funext fun c => by simp only [σ, mix]; split_ifs <;> rfl)
    (funext fun c => by simp only [σ, mix]; split_ifs <;> rfl)
  have l (ω ω') : f (mix ω ω') = f ω := hf _ _ fun c hc => by simp [mix, hc]
  have r (ω ω') : g (mix ω ω') = g ω' := hg _ _ fun c hc => by simp [mix, hc]
  have key := Equiv.sum_comp inv.toPerm fun x => f x.1 * g x.1
  simp only [Involutive.coe_toPerm, σ, l, r, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at key
  rw [← sum_mul_sum, ← mul_sum] at key
  have n := card_pos (ι := ι)
  simp only [mean]
  field_simp
  linarith

theorem sum_at (c : ι) (φ : Fin 9 → ℝ) :
    9 * ∑ ω : Draw ι, φ (ω c) = Fintype.card (Draw ι) * ∑ v, φ v := by
  let e := Equiv.funSplitAt c (Fin 9)
  have h1 : ∑ ω : Draw ι, φ (ω c) = ∑ x : Fin 9 × ({j // j ≠ c} → Fin 9), φ x.1 :=
    Fintype.sum_equiv e _ _ fun ω => rfl
  have h2 : Fintype.card (Draw ι) = 9 * Fintype.card ({j // j ≠ c} → Fin 9) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  push_cast; ring
theorem mean_at (c : ι) (φ : Fin 9 → ℝ) : mean (fun ω => φ (ω c)) = (∑ v, φ v) / 9 := by
  have := sum_at c φ
  have n := card_pos (ι := ι)
  simp only [mean]; field_simp; linarith
abbrev s2 : ℝ := 20 / 3
abbrev m4 : ℝ := 236 / 3
theorem mean_sq (c : ι) : mean (fun ω => co c ω ^ 2) = s2 := by
  refine (mean_at c (fun v : Fin 9 => (((v : ℕ) : ℝ) - 4) ^ 2)).trans ?_
  simp [Fin.sum_univ_succ]; norm_num
theorem mean_four (c : ι) : mean (fun ω => co c ω ^ 4) = m4 := by
  refine (mean_at c (fun v : Fin 9 => (((v : ℕ) : ℝ) - 4) ^ 4)).trans ?_
  simp [Fin.sum_univ_succ]; norm_num

theorem mean_sq_sum_le {T : Type} (s : Finset T) (W : T → Draw ι → ℝ) (R : T → T → Prop) [DecidableRel R]
    (symm : ∀ a b, R a b → R b a) (zero : ∀ a ∈ s, ∀ b ∈ s, ¬ R a b → mean (fun ω => W a ω * W b ω) = 0) :
    mean (fun ω => (∑ t ∈ s, W t ω) ^ 2) ≤ ∑ t ∈ s, (#{u ∈ s | R t u} : ℝ) * mean (fun ω => W t ω ^ 2) := by
  have e1 : mean (fun ω => (∑ t ∈ s, W t ω) ^ 2) = ∑ a ∈ s, ∑ b ∈ s with R a b, mean (fun ω => W a ω * W b ω) := by
    simp only [sq, sum_mul_sum]
    rw [mean_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mean_sum, sum_filter, sum_congr rfl fun b hb => ?_]
    split_ifs with h
    · rfl
    · exact zero a ha b hb h
  have e2 (a b : T) : mean (fun ω => W a ω * W b ω) ≤ mean (fun ω => W a ω ^ 2) / 2 + mean (fun ω => W b ω ^ 2) / 2 := by
    calc _ ≤ mean (fun ω => 1 / 2 * W a ω ^ 2 + 1 / 2 * W b ω ^ 2) :=
          mean_le fun ω => by nlinarith [sq_nonneg (W a ω - W b ω)]
      _ = _ := by rw [mean_add, mean_smul, mean_smul]; ring
  have e3 : ∑ a ∈ s, ∑ b ∈ s with R a b, mean (fun ω => W b ω ^ 2) =
      ∑ b ∈ s, (#{u ∈ s | R b u} : ℝ) * mean (fun ω => W b ω ^ 2) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [filter_congr fun a _ => ⟨symm a b, symm b a⟩]
  rw [e1]
  calc _ ≤ ∑ a ∈ s, ∑ b ∈ s with R a b, (mean (fun ω => W a ω ^ 2) / 2 + mean (fun ω => W b ω ^ 2) / 2) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => e2 a b
    _ = _ := by
      simp only [sum_add_distrib, ← sum_div, e3, sum_const, nsmul_eq_mul]
      ring

theorem card_filter_le_one {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p}
    (h : ∀ x ∈ s, ∀ y ∈ s, p x → p y → x = y) : #(@Finset.filter α p inst s) ≤ 1 :=
  card_le_one.2 fun x hx y hy => by
    rw [@mem_filter _ _ inst] at hx hy; exact h x hx.1 y hy.1 hx.2 hy.2

theorem count_le {P : Draw ι → Prop} {F : Draw ι → ℝ} {t : ℝ} (t0 : 0 < t) (pos : ∀ ω, 0 ≤ F ω) (big : ∀ ω, P ω → t ≤ F ω) :
    (#{ω | P ω} : ℝ) / Fintype.card (Draw ι) ≤ mean F / t := by
  have c : (#{ω | P ω} : ℝ) * t ≤ ∑ ω, F ω := by
    calc (#{ω | P ω} : ℝ) * t = ∑ ω with P ω, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω with P ω, F ω := sum_le_sum fun ω h => big ω (mem_filter.1 h).2
      _ ≤ ∑ ω, F ω := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => pos ω
  have n := card_pos (ι := ι)
  rw [mean, div_div, div_le_div_iff₀ n (mul_pos n t0)]
  nlinarith
end Graupel.Proof.Sign.Stock
