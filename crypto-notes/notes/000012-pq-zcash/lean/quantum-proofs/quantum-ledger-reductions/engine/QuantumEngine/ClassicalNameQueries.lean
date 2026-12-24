import QuantumEngine.PurifiedRunMean
import QuantumRewinding.PotentialStep
/-! Classical name queries at fixed times; the logged run, and the part of its lemma on repeats. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
section lens
variable {B Y : Type} [Fintype B] [Fintype Y] [DecidableEq Y] [Nonempty Y] (ℓ : Lens B (Option Y)) (U : B → Prop)
/-- K on the cell if U holds. -/
def csw : Reg B ℂ →ₗ[ℂ] Reg B ℂ := ℓ.op sw * pj U + (1 - pj U)
variable {ℓ U} (hU : ∀ b v, U (ℓ.set b v) ↔ U b)
include hU
theorem csw_ap (x : Reg B ℂ) (b : B) : csw ℓ U x b = if U b then ℓ.op sw x b else x b := by
  rw [csw, ← (ℓ.pj_op hU sw).eq]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, PiLp.add_apply,
    PiLp.sub_apply, pj_ap]
  split_ifs <;> simp
theorem csw_sq : csw ℓ U * csw ℓ U = 1 := by
  have c := (ℓ.pj_op hU sw).eq
  have e : ℓ.op sw * pj U * (ℓ.op sw * pj U) = pj U := by
    rw [mul_assoc, ← mul_assoc (pj U), c, mul_assoc, (pj_proj U).idem, ← mul_assoc, sw_inv, one_mul]
  simp only [csw, mul_add, add_mul, e, mul_sub, sub_mul, mul_one, one_mul, (pj_proj U).idem, mul_assoc, ← mul_assoc (pj U), c]
  simp
theorem csw_uni : Uni (csw ℓ U) := by
  have s : (csw ℓ U)† = csw ℓ U := by
    rw [csw, map_add, adj_mul, sym_adj (sw_sym ℓ), sym_adj (pj_proj U).sym, sym_adj (pj_proj U).compl.sym,
      (ℓ.pj_op hU sw).eq]
  exact ⟨by rw [s, csw_sq hU], by rw [s, csw_sq hU]⟩
theorem pj_csw {p : B → Prop} (h : ∀ b v, U b → (p (ℓ.set b v) ↔ p b)) (x : Reg B ℂ) : pj p (csw ℓ U x) = csw ℓ U (pj p x) := by
  ext b
  by_cases k : p b <;> by_cases u : U b <;> simp [csw_ap hU, Lens.op_ap, pj_ap, h b, k, u]
variable {F M : B → Prop} (hF : ∀ b v, F (ℓ.set b v) ↔ F b) {Γ : ℝ} (m0 : ∀ b, ¬ M (ℓ.set b none))
  (m1 : ∀ b, F b → ((univ.filter fun y => M (ℓ.set b (some y))).card : ℝ) ≤ Γ) {x : Reg B ℂ} (hx : pj F x = x)
  (x1 : ‖x‖ ^ 2 = 1)
include hF m0 m1 hx x1
theorem small {S : B → Prop} (s : ∀ b, S b → M b) : |‖pj S (csw ℓ U x)‖ - ‖pj S x‖| ≤ √(2 * Γ / Fintype.card Y) := by
  refine (abs_norm_sub_norm_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [← map_sub, ← mul_one (_ / _), ← x1, pj_norm, reg_norm, mul_sum]
  refine ℓ.fibre fun b => ?_
  by_cases f : F b
  swap
  · have z : ∀ v, x (ℓ.set b v) = 0 := fun v => by_contra fun c => f ((hF _ _).1 (pj_fix_iff.1 hx _ c))
    simp [csw_ap hU, Lens.op_ap, ℓ.set_set, z]
  have c := cs univ nu fun v => x (ℓ.set b v)
  rw [nu_sum] at c
  rw [← mul_sum, Fintype.sum_option, if_neg fun k => m0 b (s _ k), zero_add]
  refine (sum_le_sum (g := fun y => if M (ℓ.set b (some y)) then (Fintype.card Y : ℝ)⁻¹ * (2 * ∑ v, ‖x (ℓ.set b v)‖ ^ 2)
    else 0) fun y _ => ?_).trans ?_
  · split_ifs with a a' a'
    · rw [PiLp.sub_apply, csw_ap hU]; split_ifs
      · simp only [sw_ap, ℓ.get_set, ℓ.set_set, sub_sub_cancel_left, norm_neg, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, nu_some]
        gcongr
      · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
    exacts [absurd (s _ a) a', by positivity, le_rfl]
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (m1 b f) (by positivity)).trans_eq (by ring)
theorem kstep {p : B → Prop} (mono : ∀ b, p (ℓ.set b none) → p b) (s : ∀ b, p b → ¬ p (ℓ.set b none) → M b) :
    ‖pj p (csw ℓ U x)‖ ^ 2 ≤ ‖pj p x‖ ^ 2 + 2 * √(2 * Γ / Fintype.card Y) * ‖pj (fun b => p b ∧ U b ∧ ¬ p (ℓ.set b none)) x‖
      + √(2 * Γ / Fintype.card Y) ^ 2 ∧ ‖pj p (csw ℓ U x)‖ ≤ ‖pj p x‖ + √(2 * Γ / Fintype.card Y) := by
  have e : ∀ y, ‖pj p y‖ ^ 2 = ‖pj (fun b => p b ∧ U b ∧ ¬ p (ℓ.set b none)) y‖ ^ 2
      + ‖pj (fun b => p b ∧ ¬ (U b ∧ ¬ p (ℓ.set b none))) y‖ ^ 2 := fun y => by
    simp only [← (pj_proj _).ev_eq]; rw [← ev_add, ← pj_split]
  have k := (abs_le.1 (small hU hF m0 m1 hx x1 (S := fun b => p b ∧ U b ∧ ¬ p (ℓ.set b none)) fun b h => s b h.1 h.2.2)).2
  have k2 := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add'.1 k) 2
  have e1 := e (csw ℓ U x)
  rw [pj_csw hU (p := fun b => p b ∧ ¬ (U b ∧ ¬ p (ℓ.set b none))) fun b v u => by
    have := mono b; have := mono (ℓ.set b v); simp only [hU, ℓ.set_set] at *; tauto, (csw_uni hU).norm] at e1
  have e2 := e x
  have l : ‖pj (fun b => p b ∧ U b ∧ ¬ p (ℓ.set b none)) x‖ ≤ ‖pj p x‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (e2 ▸ le_add_of_nonneg_right (sq_nonneg _))
  have l2 := mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg (2 * Γ / Fintype.card Y))
  exact ⟨by linarith, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)⟩
end lens
theorem pow_le_pow_left_iff_le {a b : ℝ} (h : 0 ≤ b) (k : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' k h).2
theorem hyb_arith (q : ℕ) (cl : ℕ → Prop) (a b u β w : ℕ → ℝ) {ε x y : ℝ} (e0 : 0 ≤ ε) (a0 : ∀ t, 0 ≤ a t) (u0 : ∀ t, 0 ≤ u t)
    (z : a 0 = 0 ∧ 0 ≤ b 0 ∧ u 0 = 0) (ba : ∀ t, b t ≤ a t ^ 2)
    (hx : (((range q).filter fun t => ¬ cl t).card : ℝ) ≤ x) (hy : (((range q).filter cl).card : ℝ) ≤ y)
    (c : ∀ t < q, cl t → a (t + 1) ^ 2 ≤ a t ^ 2 + 2 * ε * (β t + ε + w t) + ε ^ 2 ∧ b t + β t ^ 2 ≤ b (t + 1) ∧
      u (t + 1) ^ 2 + w t ^ 2 ≤ u t ^ 2)
    (d : ∀ t < q, ¬ cl t → a (t + 1) ≤ a t + 2 * ε ∧ b t ≤ b (t + 1) ∧ u (t + 1) ≤ u t + 2 * ε) :
    ∀ t ≤ q, a t ≤ 3 * (ε * (2 * x + √y)) := by
  obtain ⟨m, hm, mx⟩ := exists_max_image (range (q + 1)) a ⟨0, by simp⟩
  have A0 := a0 m
  have i : ∀ t ≤ q, a t ^ 2 ≤ ((range t).filter fun t => ¬ cl t).card * (4 * ε * a m + 4 * ε ^ 2)
      + 2 * ε * (∑ s ∈ (range t).filter cl, β s + ∑ s ∈ (range t).filter cl, w s) + ((range t).filter cl).card * (3 * ε ^ 2) ∧
      ∑ s ∈ (range t).filter cl, β s ^ 2 ≤ b t ∧
      u t ^ 2 + ∑ s ∈ (range t).filter cl, w s ^ 2 ≤ (((range t).filter fun t => ¬ cl t).card * (2 * ε)) ^ 2 := by
    intro t ht
    induction t with
    | zero => simp [z]
    | succ t ih =>
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have n : ∀ p : ℕ → Prop, t ∉ (range t).filter p := fun p => by simp
      rw [range_add_one, filter_insert, filter_insert]
      by_cases k : cl t
      · obtain ⟨c1, c2, c3⟩ := c t ht k
        simp only [if_pos k, if_neg (not_not.2 k), sum_insert (n cl), card_insert_of_notMem (n cl), Nat.cast_succ]
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨c1, c2, c3⟩ := d t ht k
        rw [if_pos k, if_neg k, card_insert_of_notMem (by simp), Nat.cast_succ]
        have f1 := pow_le_pow_left₀ (a0 _) c1 2
        have f2 := mul_le_mul_of_nonneg_left (mx t (mem_range.2 (by omega))) e0
        have f3 := pow_le_pow_left₀ (u0 _) c3 2
        have f4 := mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (u0 t) (by positivity) two_ne_zero).1
          ((le_add_of_nonneg_right (sum_nonneg fun s _ => sq_nonneg (w s))).trans i3)) e0
        exact ⟨by linarith, by linarith, by linarith⟩
  refine fun t ht => (mx t (mem_range.2 (by omega))).trans ?_
  have mq : range m ⊆ range q := range_subset_range.2 (by simpa [Nat.lt_succ_iff] using hm)
  obtain ⟨i1, i2, i3⟩ := i m (range_subset_range.1 mq)
  have hx := (Nat.cast_le.2 (card_le_card (filter_subset_filter _ mq))).trans hx
  have hy := (Nat.cast_le.2 (card_le_card (filter_subset_filter _ mq))).trans hy
  have y2 := Real.sq_sqrt ((Nat.cast_nonneg _).trans hy)
  have y0 := Real.sqrt_nonneg y
  have s : ∀ (f : ℕ → ℝ) (r : ℝ), 0 ≤ r → ∑ s ∈ (range m).filter cl, f s ^ 2 ≤ r ^ 2 → ∑ s ∈ (range m).filter cl, f s ≤ √y * r :=
    fun f r r0 h => pow_le_pow_left_iff_le (by positivity) (by
      rw [mul_pow, y2]; exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hy h (by positivity) (y2 ▸ sq_nonneg _)))
  have nn : ∀ n : ℕ, (n : ℝ) ≤ n ^ 2 := fun n => by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have n2 := nn ((range m).filter fun t => ¬ cl t).card
  have n0 := Nat.cast_nonneg (α := ℝ) ((range m).filter fun t => ¬ cl t).card
  generalize (((range m).filter fun t => ¬ cl t).card : ℝ) = n at *
  have s1 := mul_le_mul_of_nonneg_left (add_le_add (s β _ A0 (i2.trans (ba m)))
    (s w _ (by positivity) ((le_add_of_nonneg_left (sq_nonneg _)).trans i3))) e0
  have s2 := mul_le_mul_of_nonneg_right (hy.trans y2.ge) (sq_nonneg ε)
  have s3 := mul_le_mul_of_nonneg_right n2 (sq_nonneg ε)
  refine le_trans ?_ (show 3 * (ε * (2 * n + √y)) ≤ _ by gcongr)
  have z0 : 0 ≤ ε * (2 * n + √y) := by positivity
  have k : a m ^ 2 ≤ 2 * a m * (ε * (2 * n + √y)) + 3 * (ε * (2 * n + √y)) ^ 2 := by
    linarith [show 0 ≤ ε ^ 2 * n * √y by positivity, show 0 ≤ ε ^ 2 * n ^ 2 by positivity]
  by_contra g
  nlinarith [not_le.1 g]

variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- The name queries of the steps in cl are classical: all later operations keep their addresses. -/
structure Two.Cl (𝒯 : Two W X Y Pt Val) where
  cl : ℕ → Prop
  ko : ∀ i t, cl i → i < t → ∀ g w w', 𝒯.o t g w w' ≠ 0 → 𝒯.nad i w = 𝒯.nad i w'
  kn : ∀ i t, cl i → i < t → ∀ D w w', qm (𝒯.nad t) (𝒯.n t) D w w' ≠ 0 → 𝒯.nad i w = 𝒯.nad i w'
  kv : ∀ i t, cl i → i < t → ∀ w w', 𝒯.v t w w' ≠ 0 → 𝒯.nad i w = 𝒯.nad i w'
namespace Two.Cl
variable {𝒯 : Two W X Y Pt Val} (c : 𝒯.Cl)
/-- Lg_t. -/
def lg (t : ℕ) (w : W) : Finset X := ((range t).filter c.cl).image fun i => 𝒯.nad i w
/-- K on all cells of Lg_t, and K on the cell asked in step t if it is not logged. -/
def CL (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := ∑ s, Call s * pj fun b => c.lg t b.1.1 = s
def K (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := csw (at' (𝒯.nad t)) fun b => 𝒯.nad t b.1.1 ∉ c.lg t b.1.1
/-- The state after t steps in the logged basis. -/
def st (t : ℕ) : S2 W X Y Pt Val := c.CL t (𝒯.ψ t)
theorem lg_eq {t : ℕ} {w w' : W} (h : ∀ i, c.cl i → i < t → 𝒯.nad i w = 𝒯.nad i w') : c.lg t w = c.lg t w' :=
  image_congr fun i hi => h i (mem_filter.1 hi).2 (mem_range.1 (mem_filter.1 hi).1)
theorem lg_succ (t : ℕ) (w : W) : c.lg (t + 1) w = if c.cl t then insert (𝒯.nad t w) (c.lg t w) else c.lg t w := by
  rw [lg, range_add_one, filter_insert]; split_ifs; exacts [image_insert _ _ _, rfl]
variable (t : ℕ) (p : Finset X → DB X Y → (Pt → Val) → Prop)
theorem pO : Commute (pj fun b : B2 W X Y Pt Val => p (c.lg t b.1.1) b.1.2 b.2) (𝒯.O t) :=
  pj_onW fun D g w w' ne => by simp only [c.lg_eq fun i a b => c.ko i t a b g w w' ne]
theorem pV : Commute (pj fun b : B2 W X Y Pt Val => p (c.lg t b.1.1) b.1.2 b.2) (𝒯.V t) :=
  pj_onW fun D g w w' ne => by simp only [c.lg_eq fun i a b => c.kv i t a b w w' ne]
theorem pN (p : X → Finset X → DB X Y → (Pt → Val) → Prop) :
    Commute (pj fun b : B2 W X Y Pt Val => p (𝒯.nad t b.1.1) (c.lg t b.1.1) b.1.2 b.2) (𝒯.N t) :=
  pj_onW fun D g w w' ne => by
    have : 𝒯.nad t w = 𝒯.nad t w' := by by_contra c; exact ne (if_neg c)
    simp only [c.lg_eq fun i a b => c.kn i t a b D w w' ne, this]
theorem K_uni : Uni (c.K t) := csw_uni fun _ _ => Iff.rfl
theorem CL_comm {T : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val} (a : ∀ x, Commute T (Cx x))
    (b : ∀ s, Commute (pj fun b => c.lg t b.1.1 = s) T) : Commute T (c.CL t) :=
  Commute.sum_right _ _ _ fun s _ => (Call_comm fun x _ => a x).mul_right (b s).symm
theorem CL_blk {r : B2 W X Y Pt Val → Prop} {s : Finset X} (h : ∀ b, r b → c.lg t b.1.1 = s) : c.CL t * pj r = Call s * pj r := by
  rw [CL, sum_mul, sum_eq_single s (fun s' _ ne => by
    rw [mul_assoc, pj_mul, pj_false fun b k => ne (k.1.symm.trans (h b k.2)), mul_zero]) (by simp), mul_assoc, pj_mul_of' h]
def I (x : X × Finset X) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := pj fun b => (𝒯.nad t b.1.1, c.lg t b.1.1) = x
theorem ext_I {A A' : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val} (h : ∀ x s, A * c.I t (x, s) = A' * c.I t (x, s)) : A = A' := by
  have s : ∑ x, c.I t x = 1 := (pj_sum univ fun i _ j _ b h k => h.symm.trans k).trans (pj_true fun b => ⟨_, mem_univ _, rfl⟩)
  rw [← mul_one A, ← mul_one A', ← s, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => h x.1 x.2
theorem Cs_I (x : X) (s : Finset X) : Cs (𝒯.nad t) * c.I t (x, s) = Cx x * c.I t (x, s) := by
  ext u b
  simp only [Module.End.mul_apply, Cs_ap, I, pj_ap]
  split_ifs with k
  · simp only [show 𝒯.nad t b.1.1 = x from (Prod.ext_iff.1 k).1]
  · simp
theorem K_I (x : X) (s : Finset X) : c.K t * c.I t (x, s) = (if x ∈ s then 1 else Cx x) * c.I t (x, s) := by
  rw [K, csw, add_mul, sub_mul, mul_assoc]
  split_ifs with k
  · rw [I, pj_mul, pj_false (p := fun b : B2 W X Y Pt Val => 𝒯.nad t b.1.1 ∉ c.lg t b.1.1 ∧
      (𝒯.nad t b.1.1, c.lg t b.1.1) = (x, s)) fun b h => h.1 (by cases h.2; exact k)]; simp
  · rw [I, pj_mul_of' fun b h => by cases h; exact k, one_mul, sub_self, add_zero]; exact c.Cs_I t x s
theorem I_Cx (y : X × Finset X) (x : X) : Commute (c.I t y) (Cx x) := pjW_Cs (fun w _ => (𝒯.nad t w, c.lg t w) = y) _
theorem CL_I (x : X) (s : Finset X) : c.CL t * c.I t (x, s) = Call s * c.I t (x, s) :=
  c.CL_blk t fun _ h => (Prod.ext_iff.1 h).2
theorem CL_succ : c.CL (t + 1) = (if c.cl t then c.K t else 1) * c.CL t := c.ext_I t fun x s => by
  rw [mul_assoc, CL_I, I, c.CL_blk (t + 1) (s := if c.cl t then insert x s else s) fun b h => by cases h; exact c.lg_succ t _,
    ← I]
  split_ifs
  · rw [← (Call_comm (s := s) fun x' _ => c.I_Cx t (x, s) x').eq, ← mul_assoc, K_I, mul_assoc,
      (Call_comm fun x' _ => c.I_Cx t (x, s) x').eq, ← mul_assoc]
    split_ifs with k
    · rw [insert_eq_of_mem k, one_mul]
    · congr 1; exact Finset.noncommProd_insert_of_notMem _ _ _ _ k
  · rw [one_mul]
theorem CL_zero : c.CL 0 = 1 := c.ext_I 0 fun x s => c.CL_blk 0 (s := ∅) fun _ _ => rfl
theorem CL_uni : Uni (c.CL t) := by
  induction t with
  | zero => rw [CL_zero]; exact Uni.one
  | succ t ih => rw [CL_succ]; split_ifs; exacts [(c.K_uni t).mul ih, Uni.one.mul ih]
theorem CL_N : c.CL t * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) = c.K t * 𝒯.N t * c.K t * c.CL t := c.ext_I t fun x s => by
  have a3 : c.I t (x, s) * 𝒯.N t = 𝒯.N t * c.I t (x, s) := c.pN t fun a l _ _ => (a, l) = (x, s)
  have a4 : (pj fun b => 𝒯.nad t b.1.1 = x) * 𝒯.N t = onW fun D _ => Matrix.of fun w w' =>
      if 𝒯.nad t w = x ∧ 𝒯.nad t w' = x then 𝒯.n t (D x) w w' else 0 := by
    ext u b
    simp only [Module.End.mul_apply, Two.N, onW_ap, pj_ap, qm, Matrix.of_apply]
    split_ifs with c
    · simp only [c, true_and, eq_comm (a := x)]
    · simp [c]
  have a5 : ∀ s' : Finset X, x ∉ s' → Commute (c.I t (x, s) * 𝒯.N t) (Call s') := fun s' n => Call_comm fun x' h => by
    rw [I, ← pj_mul_of (q := fun b => 𝒯.nad t b.1.1 = x) fun b h => (Prod.ext_iff.1 h).1, mul_assoc, a4]
    exact (c.I_Cx t _ x').mul_left (Cx_onW x' fun D v => by rw [Function.update_of_ne fun e : x = x' => n (e ▸ h)]).symm
  have a6 : Commute (c.I t (x, s)) (Call s) := Call_comm fun x' _ => c.I_Cx t _ x'
  have a2 := (c.I_Cx t (x, s) x).eq
  have a7 : (Cx x * Cx x : S2 W X Y Pt Val →ₗ[ℂ] _) = 1 := sw_inv _
  have a1 := c.Cs_I t x s
  have b1 := c.CL_I t x s
  have b2 := c.K_I t x s
  generalize c.I t (x, s) = J at *
  have l : c.CL t * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) * J = Call s * Cx x * (J * 𝒯.N t) * Cx x := by
    calc _ = c.CL t * (Cs (𝒯.nad t) * (𝒯.N t * J) * Cx x) := by simp only [mul_assoc, a1, a2]
      _ = c.CL t * J * Cx x * 𝒯.N t * Cx x := by rw [← a3, ← mul_assoc (Cs _), a1, ← a2]; simp only [mul_assoc]
      _ = _ := by rw [b1, mul_assoc (Call s), a2]; simp only [mul_assoc]
  rw [l, mul_assoc _ (c.CL t), b1, ← a6.eq, ← mul_assoc _ J (Call s), mul_assoc _ (c.K t) J, b2]
  split_ifs at b2 ⊢ with k
  · have e : Call (s.erase x) * Cx x = (Call s : S2 W X Y Pt Val →ₗ[ℂ] _) := Finset.noncommProd_erase_mul _ k _ _
    rw [one_mul, mul_assoc (c.K t), ← a3, ← mul_assoc (c.K t), b2, one_mul, ← e, mul_assoc _ (Cx x) (Cx x), a7, mul_one,
      ← (a5 _ (notMem_erase x s)).eq, mul_assoc]
  · have e : Commute (Cx x : S2 W X Y Pt Val →ₗ[ℂ] _) (Call s) := Call_comm fun x' _ => Cx_comm x x'
    rw [← a2, ← mul_assoc _ J (Cx x), mul_assoc (c.K t), ← a3, ← mul_assoc (c.K t), b2, mul_assoc (Cx x) J,
      ((e.mul_left (a5 s k)).mul_left e).eq]
    simp only [mul_assoc]
/-- A query is N K if it is classical, else K N K, with K = 1 on logged cells. -/
theorem st_succ : c.st (t + 1) = 𝒯.V (t + 1) ((if c.cl t then 1 else c.K t) (𝒯.N t (c.K t (𝒯.O t (c.st t))))) := by
  have e : 𝒯.ψ (t + 1) = (𝒯.V (t + 1) * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) * 𝒯.O t : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val)
      (𝒯.ψ t) := by
    rw [Two.ψ, run_succ', Nat.zero_add, comp_U, comp_O]; rfl
  have v := c.CL_comm (t + 1) (T := 𝒯.V (t + 1)) (fun x => (Cx_onW x fun _ _ => rfl).symm) fun s => c.pV (t + 1) fun l _ _ => l = s
  have o := c.CL_comm t (T := 𝒯.O t) (fun x => (Cx_onW x fun _ _ => rfl).symm) fun s => c.pO t fun l _ _ => l = s
  have k : c.K t * c.K t = 1 := csw_sq fun _ _ => Iff.rfl
  rw [st, st, e]
  simp only [← Module.End.mul_apply]
  congr 1
  rw [o.eq, ← mul_assoc (c.CL _), ← mul_assoc (c.CL _), ← v.eq, CL_succ, mul_assoc (𝒯.V _), mul_assoc _ (c.CL t), CL_N]
  split_ifs <;> simp only [mul_assoc, one_mul, ← mul_assoc (c.K t) (c.K t), k]
/-- The law of W and the coin cells is kept. -/
theorem st_pr (p : W → (Pt → Val) → Prop) : ‖pj (fun b => p b.1.1 b.2) (c.st 𝒯.q)‖ ^ 2 = 𝒯.Pr p := by
  rw [← 𝒯.comp_pr, ← (c.CL_uni 𝒯.q).norm (pj _ 𝒯.comp.φ)]
  exact congrArg (‖·‖ ^ 2) (LinearMap.congr_fun (c.CL_comm _ (fun x => pjW_Cs p _) fun _ => pj_comm _ _).eq _)
/-- A logged cell holds the answer. -/
theorem st_log {b : B2 W X Y Pt Val} (hb : c.st 𝒯.q b ≠ 0) :
    ∃ H : X → Y, 𝒯.real H b.2 b.1.1 ≠ 0 ∧ ∀ x ∈ c.lg 𝒯.q b.1.1, b.1.2 x = some (H x) := by
  by_contra n
  set s := c.lg 𝒯.q b.1.1 with hs
  set r : B2 W X Y Pt Val → Prop := fun a => a.1.1 = b.1.1 ∧ a.2 = b.2 with hr
  set r' : B2 W X Y Pt Val → Prop := fun a => ∀ x ∈ s, a.1.2 x = b.1.2 x with hr'
  have cr : ∀ x, Commute (pj r) (Cx x) := fun x => pjW_Cs (fun w g => w = b.1.1 ∧ g = b.2) _
  have c1 : Commute (pj r') (Call sᶜ) := Call_comm fun x' h => (at' fun _ => x').pj_op (fun a v => forall₂_congr fun x m => by
    simp only [at', Function.update_of_ne fun e : x = x' => mem_compl.1 h (e ▸ m)]) _
  have u : (Call sᶜ * Call s : S2 W X Y Pt Val →ₗ[ℂ] _) = Call univ := by
    rw [← union_compl s, union_comm]; exact (Finset.noncommProd_union_of_disjoint disjoint_compl_left _ _).symm
  have e : Call sᶜ * (pj r' * pj r) * c.CL 𝒯.q = pj r' * pj r * Call univ := by
    rw [mul_assoc, mul_assoc, (c.CL_comm _ cr fun _ => pj_comm _ _).eq, c.CL_blk _ (s := s) fun a h => by rw [h.1],
      ← mul_assoc, ← c1.eq, mul_assoc, ← mul_assoc (Call _), u, mul_assoc, (Call_comm fun x _ => cr x).eq]
  have e2 : Call sᶜ ((pj r' * pj r) (c.st 𝒯.q)) = (pj r' * pj r) (Call univ 𝒯.comp.φ) := LinearMap.congr_fun e _
  rw [𝒯.exact, pj_mul, pj_supp (x := 𝒯.pure.φ) (q := fun _ => False) fun a ha => ⟨fun k => by
    obtain ⟨H, e, m⟩ := 𝒯.pure_supp ha
    exact n ⟨H, k.2.1 ▸ k.2.2 ▸ m, fun x hx => by rw [← k.1 x hx, e]⟩, False.elim⟩, pj_false fun _ => not_false,
    LinearMap.zero_apply, ← norm_eq_zero, ← sq_eq_zero_iff, (Call_uni _).norm, sq_eq_zero_iff, norm_eq_zero] at e2
  have := congrArg (· b) e2
  simp only [pj_ap] at this
  rw [if_pos ⟨fun _ _ => rfl, rfl, rfl⟩] at this
  exact hb this
end Two.Cl

end QueryEngine
