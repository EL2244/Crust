import DepthBound.Cell
/-! The compressed state as S applied to the purified state, and Lemma 8. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {W X Y : Type} [Fintype W] [Fintype X] [Fintype Y] [Nonempty Y]

/-- The purified state, on registers that can also hold ⊥. -/
def emb (f : (X → Y) → ℂ) (Γ : DB X Y) : ℂ :=
  ∑ H : X → Y, if Γ = (fun x => some (H x)) then f H / (√(Fintype.card (X → Y)) : ℝ) else 0

omit [Nonempty Y] in
theorem tens_emb (m : X → Matrix (Option Y) (Option Y) ℂ) (f : (X → Y) → ℂ) (Γ : DB X Y) :
    (tens m *ᵥ emb f) Γ = (∑ H : X → Y, (∏ x, m x (Γ x) (some (H x))) * f H) / (√(Fintype.card (X → Y)) : ℝ) := by
  simp only [mulVec, dotProduct, emb, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_ite_eq' univ (fun x => some (H x))]
  simp [tens, mul_div_assoc]

omit [Nonempty Y] [Fintype W] in
theorem amp_eq (ψ : (X → Y) → W → ℂ) (w : W) : amp ψ w = tens (fun _ => swap) *ᵥ emb fun H => ψ H w := by
  funext Γ; rw [tens_emb]; rfl

omit [Nonempty Y] in
theorem emb_some (f : (X → Y) → ℂ) (H : X → Y) : emb f (fun x => some (H x)) = f H / (√(Fintype.card (X → Y)) : ℝ) := by
  unfold emb
  rw [Finset.sum_eq_single H] <;> simp only [if_true, mem_univ, not_true_eq_false, false_imp_iff]
  intro H' _ ne
  exact if_neg fun e => ne (funext fun x => (Option.some.inj (congrFun e x)).symm)

omit [Nonempty Y] in
theorem emb_ne {f : (X → Y) → ℂ} {Γ : DB X Y} (h : emb f Γ ≠ 0) : ∃ H, Γ = (fun x => some (H x)) ∧ f H ≠ 0 := by
  obtain ⟨H, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨H, by_contra fun c => k (if_neg c), fun c => k ?_⟩
  simp [c]

theorem emb_sq (f : (X → Y) → ℂ) : ∑ Γ, ‖emb f Γ‖ ^ 2 = (∑ H, ‖f H‖ ^ 2) / Fintype.card (X → Y) := by
  have inj : Function.Injective fun (H : X → Y) (x : X) => some (H x) := fun H H' e =>
    funext fun x => Option.some.inj (congrFun e x)
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map ⟨_, inj⟩)), Finset.sum_map, Finset.sum_div]
  · refine Finset.sum_congr rfl fun H _ => ?_
    simp only [Function.Embedding.coeFn_mk, emb_some, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
  · intro Γ _ n
    by_contra c
    obtain ⟨H, e, -⟩ := emb_ne (f := f) (Γ := Γ) fun z => c (by simp [z])
    exact n (Finset.mem_map.2 ⟨H, mem_univ _, e.symm⟩)

theorem nm_swap (v : DB X Y → ℂ) : nm (tens (fun _ => swap) *ᵥ v) = nm v := by
  have c : Con (tens fun _ : X => (swap : Matrix (Option Y) (Option Y) ℂ)) := con_tens fun _ => swap_con
  refine le_antisymm (c v) ((le_of_eq ?_).trans (c _))
  rw [mulVec_mulVec, tens_mul]; simp only [swap_sq]
  have e := tens_one (X := X) (V := Option Y)
  rw [show (tens fun _ : X => (1 : Matrix (Option Y) (Option Y) ℂ)) = 1 by convert e, one_mulVec]

/-- The attacker's view is that of the real run. -/
theorem amp_view (ψ : (X → Y) → W → ℂ) (w : W) :
    ∑ Γ, ‖amp ψ w Γ‖ ^ 2 = (∑ H, ‖ψ H w‖ ^ 2) / Fintype.card (X → Y) := by
  rw [← nm_sq, amp_eq, nm_swap, nm_sq, emb_sq]
theorem compressed_view (ψ : (X → Y) → W → ℂ) (E : W → Prop) :
    compressed ψ (fun w _ => E w) = real ψ fun _ w => E w := by
  unfold compressed real
  rw [Finset.sum_comm (s := univ (α := X → Y)), Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : E w <;> simp only [e, if_true, if_false, amp_view]
  simp
omit [Nonempty Y] in
theorem compressed_mono (ψ : (X → Y) → W → ℂ) {E E' : W → DB X Y → Prop} (h : ∀ w Γ, E w Γ → E' w Γ) :
    compressed ψ E ≤ compressed ψ E' :=
  Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun Γ _ => by
    by_cases e : E w Γ
    · simp [e, h w Γ e]
    · simp only [e, if_false]; split_ifs <;> positivity
omit [Nonempty Y] in
theorem compressed_eq (ψ : (X → Y) → W → ℂ) (E : W → DB X Y → Prop) :
    compressed ψ E = nm (cut (fun b : W × DB X Y => E b.1 b.2) fun b => amp ψ b.1 b.2) ^ 2 := by
  rw [cut_sq, Fintype.sum_prod_type]; rfl

theorem amp_total {ψ : (X → Y) → W → ℂ} (n1 : ∀ H, ∑ w, ‖ψ H w‖ ^ 2 ≤ 1) : ∑ w, ∑ Γ, ‖amp ψ w Γ‖ ^ 2 ≤ 1 := by
  simp only [amp_view]
  rw [← Finset.sum_div, Finset.sum_comm, div_le_one (by exact_mod_cast Fintype.card_pos)]
  simpa using Finset.sum_le_sum fun H (_ : H ∈ univ) => n1 H

/-- Lemma 8: if the value at each logged input lies in a set of density p, so does the entry, but for probability 2Tp. -/
theorem logged_in (ψ : (X → Y) → W → ℂ) (n1 : ∀ H, ∑ w, ‖ψ H w‖ ^ 2 ≤ 1) (log : W → Finset (X × Y)) {T : ℕ}
    (c : ∀ w, (log w).card ≤ T) {J : X × Y → Y → Prop} {p : ℝ} (p0 : 0 ≤ p) (t : ∀ q, Thin (J q) p)
    (tr : ∀ H w, ψ H w ≠ 0 → ∀ q ∈ log w, J q (H q.1)) :
    compressed ψ (fun w Γ => ∃ q ∈ log w, ¬ In (J q) (Γ q.1)) ≤ 2 * T * p := by
  have k0 : (0 : ℝ) ≤ 2 * p := by positivity
  have one : ∀ w, ∑ Γ : DB X Y, (if ∃ q ∈ log w, ¬ In (J q) (Γ q.1) then ‖amp ψ w Γ‖ ^ 2 else 0)
      ≤ 2 * T * p * ∑ Γ, ‖amp ψ w Γ‖ ^ 2 := fun w => by
    have l : Lk (fun Γ : DB X Y => ∃ q ∈ log w, ¬ In (J q) (Γ q.1)) (bat univ fun _ => swap)
        (fun Γ => ∀ q ∈ log w, In (J q) (Γ q.1)) √(∑ _q ∈ log w, 2 * p) :=
      Lk.union (log w) (Pi := fun q Γ => ¬ In (J q) (Γ q.1)) (fun _ _ => k0) (fun _ _ _ _ k => k) fun q hq =>
        (lk_bat_one (fun _ _ => swap_con) (mem_univ q.1) (Real.sqrt_nonneg _) (swap_stay (t q))).mono
          (fun _ _ _ _ k => k) fun _ k => k q hq
    have e : (bat univ fun _ => swap : Matrix (DB X Y) (DB X Y) ℂ) = tens fun _ => swap := by simp [bat]
    have b := l (emb fun H => ψ H w) fun Γ k q hq => by
      obtain ⟨H, rfl, z⟩ := emb_ne k
      exact ⟨_, rfl, tr H w z q hq⟩
    rw [e, ← amp_eq, ← nm_swap (emb _), ← amp_eq] at b
    have b2 := pow_le_pow_left₀ (nm_nonneg _) b 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => k0), cut_sq, nm_sq] at b2
    refine (le_of_eq (by convert rfl)).trans (b2.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm 2 (T : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c w) k0
  refine (Finset.sum_le_sum fun w _ => by convert one w).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (amp_total n1)

omit [Nonempty Y] in
theorem amp_stage (V : Matrix W W ℂ) (ψ : (X → Y) → W → ℂ) (w : W) (Γ : DB X Y) :
    amp (fun H => V *ᵥ ψ H) w Γ = (V *ᵥ fun w' => amp ψ w' Γ) w := by
  simp only [amp, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype W] in
theorem amp_batch (A : W → Finset X) (χ : W → X → Y → ℂ) (ψ : (X → Y) → W → ℂ) (w : W) :
    amp (fun H w => (∏ x ∈ A w, χ w x (H x)) * ψ H w) w = bat (A w) (fun x => qmat (χ w x)) *ᵥ amp ψ w := by
  funext Γ
  rw [amp_eq ψ, mulVec_mulVec, bat, tens_mul, tens_emb, amp]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← mul_assoc, ← Finset.prod_ite_mem_eq (A w), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs
  · rw [qmat, mul_assoc, swap_sq, mul_one, mul_diagonal]; rfl
  · simp

omit [Fintype W] in
theorem amp_const {i : W → ℂ} {w : W} {Γ : DB X Y} (h : amp (fun _ => i) w Γ ≠ 0) : Γ = fun _ => none := by
  funext x
  by_contra c
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
  apply h
  have z : ∑ y', swap (Γ x) (some y') = (0 : ℂ) := by
    have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    simp only [e, swap, alpha, Option.elim, Finset.sum_sub_distrib, Option.some.injEq, Finset.sum_ite_eq, mem_univ, if_true,
      Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [div_mul_div_comm, Real.mul_self_sqrt this.le]
    push_cast; field_simp; simp
  rw [amp, ← Finset.sum_mul, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ) fun x y => swap (Γ x) (some y),
    Finset.prod_eq_zero (mem_univ x) z]
  simp

end DepthBound
