import Glaze.Anchor.Proof.ImageSlots
import Glaze.Lasting.Statement.Columns
import Common.Tools.GaussMass
/-! # The count over ideals

For a fixed vector with `j` zero slots, the top `256 - j` coefficients of each entry of the image are uniform. A union over
all vectors, sorted by their zero slots, bounds the chance of a short image. -/
noncomputable section
namespace Glaze.Anchor.Split
open Common Classical Finset Function Real
open Negacyclic (pair_div_mod)
open Glaze.Lasting (chance)
variable {m k : ℕ}

/-- An additive map onto a finite group sends a uniform value to a uniform value. -/
theorem card_pre {G H : Type} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] [DecidableEq H] (g : G →+ H) (hg : Surjective g)
    (T : Finset H) : #{a | g a ∈ T} * Fintype.card H = #T * Fintype.card G := by
  have e : ∀ y, #{a | g a = y} = #{a | g a = 0} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range g (hg y) (hg 0)
  have c : ∀ T : Finset H, #{a | g a ∈ T} = #T * #{a | g a = 0} := fun T => by
    rw [card_eq_sum_card_fiberwise (f := g) (s := {a | g a ∈ T}) (t := T) fun a ha => (mem_filter.1 (mem_coe.1 ha)).2,
      ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => (congrArg card ?_).trans (e y)
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
  have u := c univ
  simp only [mem_univ, filter_true, card_univ] at u
  rw [c, u]; ring

/-- The squared length of the centred vector. -/
def sqLen {ι : Type} [Fintype ι] {p : ℕ} (v : ι → ZMod p) : ℤ := ∑ i, (v i).valMinAbs ^ 2

/-- A Gaussian weight of any width bounds the number of short vectors. -/
theorem card_short {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p] {s c : ℝ} (hs : 0 < s) (hc : Gauss.theta s 0 ≤ c) (N : ℤ) :
    (#{y : ι → ZMod p | sqLen y ≤ N} : ℝ) ≤ exp (N / (2 * s ^ 2)) * c ^ Fintype.card ι := by
  have one : ∑ t : ZMod p, Gauss.rho s t.valMinAbs ≤ c := by
    refine le_trans ?_ hc
    rw [← sum_image (f := fun z : ℤ => Gauss.rho s z) (s := univ) (g := ZMod.valMinAbs) fun _ _ _ _ h =>
      ZMod.injective_valMinAbs h]
    simpa [Gauss.theta] using (Gauss.summable_rho hs 0).sum_le_tsum (univ.image (ZMod.valMinAbs : ZMod p → ℤ))
      fun _ _ => (Gauss.rho_pos _ _).le
  calc (#{y : ι → ZMod p | sqLen y ≤ N} : ℝ) = ∑ y : ι → ZMod p, if sqLen y ≤ N then 1 else 0 := by simp
    _ ≤ ∑ y : ι → ZMod p, exp (N / (2 * s ^ 2)) * ∏ i, Gauss.rho s (y i).valMinAbs := sum_le_sum fun y _ => by
        split_ifs with h
        · simp only [Gauss.rho]
          rw [← exp_sum, ← exp_add, ← sum_div, ← add_div, sum_neg_distrib]
          refine one_le_exp (div_nonneg ?_ (by positivity))
          have : ((sqLen y : ℤ) : ℝ) ≤ N := by exact_mod_cast h
          simp only [sqLen, Int.cast_sum, Int.cast_pow] at this
          linarith
        · exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => (Gauss.rho_pos _ _).le)
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have := prod_univ_sum (fun _ : ι => (univ : Finset (ZMod p))) fun _ t => Gauss.rho s t.valMinAbs
        rw [Fintype.piFinset_univ] at this
        rw [← this, prod_const, card_univ]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Gauss.rho_pos _ _).le) one _

theorem sqLen_elt {p : ℕ} (v : Vec m (ZMod p)) : sqLen v = ∑ r, ∑ e, (elt v r e).valMinAbs ^ 2 := by
  rw [sqLen, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  rfl

variable {p : ℕ} [Fact p.Prime] {ψ : Fin 256 → ZMod p}

/-- The top coefficients, from place `j` on. -/
abbrev Top (m j : ℕ) : Type := Fin m × {e : Fin 256 // j ≤ e.val}

theorem card_top (m : ℕ) {j : ℕ} (hj : j ≤ 256) : Fintype.card (Top m j) = m * (256 - j) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 256))) fun e => e.val < j
  simp only [not_lt, card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  congr 1
  omega

/-- The top coefficients of the image of `v`, as an additive map of the matrix. -/
def top (v : Vec k (ZMod p)) (m j : ℕ) : (Fin m → Fin k → Fin 256 → ZMod p) →+ (Top m j → ZMod p) :=
  .mk' (fun A t => elt (act A v) t.1 t.2.1) fun A B => by funext t; simp only [act_add, elt, Pi.add_apply]

theorem card_hit (hψ : Injective ψ) (hr : ∀ i, ψ i ^ 256 = -1) (v : Vec k (ZMod p)) (m : ℕ)
    (T : Finset (Top m #(zeros ψ v) → ZMod p)) : (#{A | top v m _ A ∈ T} : ℝ) =
      #T / p ^ (m * (256 - #(zeros ψ v))) * Fintype.card (Fin m → Fin k → Fin 256 → ZMod p) := by
  have hJ : #(zeros ψ v) ≤ 256 := by simpa using card_le_univ (zeros ψ v)
  have h := card_pre (top v m #(zeros ψ v)) (fun y => by
    obtain ⟨B, hB⟩ := reach hψ hr v fun r e => if h : #(zeros ψ v) ≤ e.val then y (r, ⟨e, h⟩) else 0
    exact ⟨B, funext fun t => (hB t.1 t.2.1 t.2.2).trans (dif_pos t.2.2)⟩) T
  rw [Fintype.card_fun, ZMod.card, card_top m hJ] at h
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact_mod_cast h

/-- The number of matrices under which one vector has a short image. -/
theorem card_one (hψ : Injective ψ) (hr : ∀ i, ψ i ^ 256 = -1) (m j₀ : ℕ) {N : ℤ} (hN : N ^ 256 < p ^ (2 * j₀))
    {s c : ℝ} (hs : 0 < s) (hc : Gauss.theta s 0 ≤ c) (v : Vec k (ZMod p)) :
    (#{A : Fin m → Fin k → Fin 256 → ZMod p | sqLen (act A v) ≤ N} : ℝ) ≤
      (if j₀ ≤ #(zeros ψ v) then 1 else exp (N / (2 * s ^ 2)) * c ^ (m * (256 - #(zeros ψ v)))) /
        p ^ (m * (256 - #(zeros ψ v))) * Fintype.card (Fin m → Fin k → Fin 256 → ZMod p) := by
  have hJ : #(zeros ψ v) ≤ 256 := by simpa using card_le_univ (zeros ψ v)
  have sq : ∀ x : ZMod p, 0 ≤ x.valMinAbs ^ 2 := fun _ => sq_nonneg _
  split_ifs with h
  · refine le_trans ?_ ((card_hit hψ hr v m {0}).trans_le (by simp))
    refine Nat.cast_le.2 (card_le_card fun A hA => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hA ⊢
    funext t
    have z : (fun e => (elt (act A v) t.1 e).valMinAbs) = 0 := by
      by_contra ne
      have l := least_length hψ hr (zeros ψ v) _ ne fun i hi => by
        simpa only [ZMod.coe_valMinAbs] using act_vanishes hr A v t.1 i hi
      have l2 : ∑ e, (elt (act A v) t.1 e).valMinAbs ^ 2 ≤ N := le_trans (by
        rw [sqLen_elt]
        exact single_le_sum (f := fun r => ∑ e, (elt (act A v) r e).valMinAbs ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq _) (mem_univ t.1)) hA
      have l3 : (p : ℤ) ^ (2 * j₀) ≤ p ^ (2 * #(zeros ψ v)) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).pos) (by omega)
      exact absurd (l3.trans (l.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq _) l2 256))) (not_le.2 hN)
    exact (ZMod.valMinAbs_eq_zero _).1 (congrFun z t.2.1)
  · have hT := card_short (ι := Top m #(zeros ψ v)) (p := p) hs hc N
    rw [card_top m hJ] at hT
    refine le_trans ?_ ((card_hit hψ hr v m {y | sqLen y ≤ N}).trans_le (by gcongr))
    refine Nat.cast_le.2 (card_le_card fun A hA => ?_)
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    refine le_trans ?_ hA
    rw [sqLen_elt, sqLen, Fintype.sum_prod_type]
    refine sum_le_sum fun r _ => ?_
    refine le_trans (le_of_eq (sum_subtype (p := fun e : Fin 256 => #(zeros ψ v) ≤ e.val) {e : Fin 256 | #(zeros ψ v) ≤ e.val}
      (by simp) fun e => (elt (act A v) r e).valMinAbs ^ 2).symm) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq _

theorem one_add_pow_le {x : ℝ} (h0 : 0 ≤ x) (n : ℕ) (h : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have := ih (by nlinarith)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1 + x), mul_nonneg h0 h0]

/-- The bound with letters. Vectors with `j₀` or more zero slots have no short image but 0. -/
theorem short_le (hψ : Injective ψ) (hr : ∀ i, ψ i ^ 256 = -1) (m k j₀ : ℕ) {N : ℤ} (hN : N ^ 256 < p ^ (2 * j₀))
    {s c x y : ℝ} (hs : 0 < s) (hc : Gauss.theta s 0 ≤ c) (hx : (p : ℝ) ^ k / p ^ m ≤ x) (hx1 : 512 * x ≤ 1)
    (hy : c ^ m * (p ^ k / p ^ m) ≤ y) (hy1 : y ≤ 1) :
    chance (fun A : Fin m → Fin k → Fin 256 → ZMod p => ∃ ξ ≠ 0, sqLen (act A ξ) ≤ N) ≤
      512 * x + 2 ^ 256 * exp (N / (2 * s ^ 2)) * y ^ (257 - j₀) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc0 : 0 ≤ c := (Gauss.theta_pos hs 0).le.trans hc
  have h0 : (0 : ℝ) ≤ p ^ k / p ^ m := by positivity
  have hx0 : 0 ≤ x := h0.trans hx
  have hy0 : 0 ≤ y := (mul_nonneg (pow_nonneg hc0 _) h0).trans hy
  set C : ℝ := (Fintype.card (Fin m → Fin k → Fin 256 → ZMod p) : ℝ) with hC
  have hC0 : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  set E := exp (N / (2 * s ^ 2))
  let w (J : Finset (Fin 256)) : ℝ := (if j₀ ≤ #J then 1 else E * c ^ (m * (256 - #J))) / p ^ (m * (256 - #J))
  have w0 : ∀ J, 0 ≤ w J := fun J => div_nonneg (by split_ifs <;> positivity) (by positivity)
  rw [chance, div_le_iff₀ hC0]
  calc _ ≤ ((∑ ξ ∈ univ.erase (0 : Vec k (ZMod p)), #{A : Fin m → Fin k → Fin 256 → ZMod p | sqLen (act A ξ) ≤ N} : ℕ) : ℝ) := by
        refine Nat.cast_le.2 (le_trans (card_le_card fun A hA => ?_) card_biUnion_le)
        obtain ⟨ξ, h1, h2⟩ := ((@mem_filter _ _ (_) _ _).1 hA).2
        exact mem_biUnion.2 ⟨ξ, mem_erase.2 ⟨h1, mem_univ _⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
    _ ≤ ∑ ξ ∈ univ.erase (0 : Vec k (ZMod p)), w (zeros ψ ξ) * C := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun ξ _ => card_one hψ hr m j₀ hN hs hc ξ
    _ = ∑ J ∈ univ.erase univ, ∑ ξ ∈ univ.erase (0 : Vec k (ZMod p)) with zeros ψ ξ = J, w (zeros ψ ξ) * C :=
        (sum_fiberwise_of_maps_to (fun ξ h => mem_erase.2 ⟨zeros_ne_univ hψ (mem_erase.1 h).1, mem_univ _⟩) _).symm
    _ ≤ ∑ J ∈ (univ : Finset (Finset (Fin 256))).erase univ, (x ^ (256 - #J) + E * y ^ (257 - j₀)) * C := by
        refine sum_le_sum fun J _ => ?_
        rw [sum_congr rfl fun ξ h => by rw [(mem_filter.1 h).2], sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hC0.le
        have n : (#{ξ ∈ univ.erase (0 : Vec k (ZMod p)) | zeros ψ ξ = J} : ℝ) ≤ p ^ (k * (256 - #J)) := by
          have := (card_le_card (filter_subset_filter _ (subset_univ (univ.erase (0 : Vec k (ZMod p)))))).trans
            (card_vanishing (k := k) hψ J)
          rw [ZMod.card] at this
          exact_mod_cast this
        refine (mul_le_mul_of_nonneg_right n (w0 J)).trans ?_
        simp only [w]
        split_ifs with h
        · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
          rw [mul_one_div, pow_mul, pow_mul, ← div_pow]
          exact pow_le_pow_left₀ h0 hx _
        · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          have e : (p : ℝ) ^ (k * (256 - #J)) * (E * c ^ (m * (256 - #J)) / p ^ (m * (256 - #J))) =
              E * (c ^ m * (p ^ k / p ^ m)) ^ (256 - #J) := by
            simp only [pow_mul, mul_pow, div_pow]; ring
          rw [e]
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          exact (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc0 _) h0) hy _).trans (pow_le_pow_of_le_one hy0 hy1 (by omega))
    _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib]
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hC0.le
        · have a := Fintype.sum_pow_mul_eq_add_pow (Fin 256) (1 : ℝ) x
          have b := one_add_pow_le hx0 256 (by push_cast; linarith)
          rw [← add_sum_erase _ _ (mem_univ univ)] at a
          simp only [one_pow, one_mul, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero] at a
          push_cast at b
          linarith
        · rw [sum_const, nsmul_eq_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := card_le_univ ((univ : Finset (Finset (Fin 256))).erase univ)
          rw [Fintype.card_finset, Fintype.card_fin] at this
          exact_mod_cast this

end Glaze.Anchor.Split
