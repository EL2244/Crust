import RerandomisableKeys.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
/-! shift_law: slots, the second moment, keys, matrices, the retry loop. R_q is a product of copies of a finite field F. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset Function
section
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
theorem avg_pi [DecidableEq Ω] (g : Ω → Λ → ℝ) : avg (fun A : Ω → Λ => ∏ a, g a (A a)) = ∏ a, avg (g a) := by
  simp only [avg, prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
theorem ind_all (p : Ω → Prop) : ind (∀ a, p a) = ∏ a, ind (p a) := by simp [ind, prod_ite_zero]
theorem avg_sq (f : Ω → ℝ) : avg f ^ 2 ≤ avg fun a => f a ^ 2 := by simpa [avg] using sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := f)
theorem markov (f : Ω → ℝ) {t : ℝ} (h : 0 < t) : Pr (fun a => t < f a) ≤ avg (fun a => f a ^ 2) / t ^ 2 := by
  rw [div_eq_mul_inv, ← avg_mul]
  refine avg_mono fun a => ?_
  by_cases c : t < f a
  · rw [ind_pos c, ← div_eq_mul_inv, one_le_div (by positivity)]; exact pow_le_pow_left₀ h.le c.le 2
  · rw [ind_neg c]; positivity
/-- second moment of a weighted count under a uniform offset b -/
theorem second {Y : Type} [AddCommGroup Y] [Fintype Y] [Nonempty Ω] [Nonempty Λ] (w : Λ → ℝ) (u : Ω → Λ → Y) (c : Y) :
    avg (fun A => avg fun b => (avg (fun t => w t * (Fintype.card Y * ind (b = c - u A t))) - avg w) ^ 2) =
      avg fun t => avg fun t' => w t * w t' * (Fintype.card Y * Pr (fun A => u A t = u A t') - 1) := by
  have n : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp only [← avg_sub, sq, mul_avg, ← avg_mul]
  refine (congrArg avg (funext fun A => (avg_comm _).trans (congrArg avg (funext fun t => avg_comm _)))).trans
    ((avg_comm _).trans ((congrArg avg (funext fun t' => avg_comm _)).trans ((avg_comm _).trans
      (congrArg avg (funext fun t => congrArg avg (funext fun t' => ?_))))))
  rw [Pr, mul_avg, ← avg_const (Ω := Ω) 1, ← avg_sub, mul_avg]
  refine congrArg avg (funext fun A => ?_)
  have e : ∀ b, (w t * (Fintype.card Y * ind (b = c - u A t)) - w t) * (w t' * (Fintype.card Y * ind (b = c - u A t')) - w t') =
      w t * w t' * (Fintype.card Y * Fintype.card Y * ind (u A t = u A t') * ind (b = c - u A t) - Fintype.card Y * ind (b = c - u A t) -
        Fintype.card Y * ind (b = c - u A t') + 1) := fun b => by
    have : ind (u A t = u A t') * ind (b = c - u A t) = ind (b = c - u A t) * ind (b = c - u A t') := by
      by_cases h : b = c - u A t <;> simp [ind, h]
    rw [mul_assoc _ (ind _), this]; ring
  simp only [e, ← mul_avg, avg_add, avg_sub, avg_eq, avg_const]; field_simp; ring
/-- view of a capped retry loop: the cell and the number of the try -/
def loop (M : Ω → ℝ) (φ : Option (Ω × ℕ) → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => φ none
  | m + 1, j => ∑ c, M c * φ (some (c, j)) + (1 - ∑ c, M c) * loop M φ m (j + 1)
theorem loop_near {M M' : Ω → ℝ} {φ} (a : ∀ c, 0 ≤ M c) (b : ∑ c, M c ≤ 1) (a' : 0 < ∑ c, M' c) (b' : ∑ c, M' c ≤ 1)
    (f : ∀ o, 0 ≤ φ o ∧ φ o ≤ 1) (m) : ∀ j, (0 ≤ loop M φ m j ∧ loop M φ m j ≤ 1) ∧
      |loop M φ m j - loop M' φ m j| ≤ (∑ c, |M c - M' c|) / ∑ c, M' c := by
  induction m with
  | zero => exact fun j => ⟨f _, by simp only [loop, sub_self, abs_zero]; positivity⟩
  | succ m ih =>
    intro j
    obtain ⟨⟨v0, v1⟩, d⟩ := ih (j + 1)
    have := sum_le_sum fun c (_ : c ∈ univ) => mul_le_of_le_one_right (a c) (f (some (c, j))).2
    refine ⟨⟨add_nonneg (sum_nonneg fun c _ => mul_nonneg (a c) (f _).1) (mul_nonneg (by linarith) v0), by
      simp only [loop]; nlinarith⟩, ?_⟩
    have e : loop M φ (m + 1) j - loop M' φ (m + 1) j = ∑ c, (M c - M' c) * (φ (some (c, j)) - loop M φ m (j + 1)) +
        (1 - ∑ c, M' c) * (loop M φ m (j + 1) - loop M' φ m (j + 1)) := by
      simp only [loop, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => (abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [(f (some (c, j))).1], by linarith [(f (some (c, j))).2]⟩))))
      ((abs_mul _ _).trans_le (mul_le_mul (abs_of_nonneg (by linarith)).le d (abs_nonneg _) (by linarith)))).trans_eq (by field_simp; ring))
end
variable {F σ ι κ : Type} [Field F] [Fintype F] [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq σ] [DecidableEq ι] [DecidableEq κ]
/-- A d, slot by slot -/
def mv (A : κ × σ → ι → F) (d : ι → σ → F) (p : κ × σ) : F := ∑ j, A p j * d j p.2
/-- slots where d vanishes -/
noncomputable def zs (d : ι → σ → F) : Finset σ := univ.filter fun s => ∀ j, d j s = 0
theorem slot (d : ι → σ → F) (y : κ × σ → F) : Fintype.card (κ × σ → F) * Pr (fun A => mv A d = y) =
    (Fintype.card F ^ (zs d).card) ^ Fintype.card κ * ind (∀ p, p.2 ∈ zs d → y p = 0) := by
  have n : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have one : ∀ p : κ × σ, Fintype.card F * avg (fun a : ι → F => ind (∑ j, a j * d j p.2 = y p)) =
      (if p.2 ∈ zs d then Fintype.card F else 1) * ind (p.2 ∈ zs d → y p = 0) := fun p => by
    split_ifs with h
    · simp [(mem_filter.1 h).2, avg_const, h, eq_comm]
    · obtain ⟨j, z⟩ : ∃ j, d j p.2 ≠ 0 := by simpa [zs] using h
      have : ∀ a v, (∑ i, update a j v i * d i p.2 = y p) = (v = (y p - ∑ i ∈ univ.erase j, a i * d i p.2) / d j p.2) := fun a v => by
        rw [← add_sum_erase _ _ (mem_univ j), update_self, eq_div_iff z, eq_sub_iff_add_eq,
          sum_congr rfl fun i m => by rw [update_of_ne (ne_of_mem_erase m)]]
      rw [avg_upd j]; simp only [this, avg_eq, avg_const, h]; simp [ind, n]
  simp only [Pr, funext_iff, mv, ind_all]
  rw [avg_pi fun p (a : ι → F) => ind (∑ j, a j * d j p.2 = y p), Fintype.card_fun, Nat.cast_pow, ← card_univ (α := κ × σ), ← prod_const,
    ← prod_mul_distrib, prod_congr rfl fun p _ => one p, prod_mul_distrib, Fintype.prod_prod_type]
  simp [prod_ite_mem, ind_all]
variable {Rr Ee Cl Ky Kc : Type} [Fintype Rr] [Fintype Ee] [Fintype Cl] [Fintype Ky] [Fintype Kc] [Nonempty Rr] [Nonempty Ee] [Nonempty Cl] [Nonempty Kc]
  (ρ : Rr → ι → σ → F) (ε : Ee → κ × σ → F) (del : Cl → κ × σ → F) (ok : Rr → Ee → Prop)
/-- chance that one try of Rand under key (s1, s2) is ok and gives the cell c -/
noncomputable def cell (A : κ × σ → ι → F) (b : κ × σ → F) (s : (ι → σ → F) × (κ × σ → F)) (c : Cl) : ℝ :=
  Pr fun r => ∃ e, ok r e ∧ mv A (ρ r + s.1) + s.2 + b = del c + ε e
/-- X, over a family of slot sets that holds every non-empty vanishing set of a difference r - r' (the full set is the diagonal) -/
noncomputable def XX (fam : Finset (Finset σ)) (c : Finset σ → ℝ) : ℝ := ∑ S ∈ fam, Pr (fun r : Rr × Rr => S ⊆ zs (ρ r.1 - ρ r.2)) * c S
/-- covariance of the e part on the slot set S -/
noncomputable def cov (S : Finset σ) (w w' : Ee → ℝ) : ℝ := avg fun e => avg fun e' => w e * w' e' *
  ((Fintype.card F ^ S.card) ^ Fintype.card κ * ind (∀ p, p.2 ∈ S → ε e p = ε e' p) - 1)
/-- the plain bound c(S) = Q^(k s) Pr[e - e' in I_S^k] -/
theorem cov_plain (S) (u u' : Ee → Prop) : cov ε S (fun e => ind (u e)) (fun e => ind (u' e)) ≤
    (Fintype.card F ^ S.card) ^ Fintype.card κ * Pr fun e : Ee × Ee => ∀ p, p.2 ∈ S → ε e.1 p = ε e.2 p := by
  simp only [cov, Pr, avg_prod, mul_avg, ← ind_and]
  refine avg_mono fun e => avg_mono fun e' => ?_
  have := mul_nonneg (show (0 : ℝ) ≤ (Fintype.card F ^ S.card) ^ Fintype.card κ by positivity) (ind_nonneg (∀ p, p.2 ∈ S → ε e p = ε e' p))
  nlinarith [ind_nonneg (u e ∧ u' e'), ind_le (u e ∧ u' e')]
/-- shift_law: keys s k i of any law (coins k) free of (A, b0). Off a fraction f of (A, b0), the mean over keys of the largest distance
    of the view (t1, tries) from the key-free law is at most sqrt(X / f) / p_ok, where X bounds the key count times XX. -/
theorem shift_law (inj : Injective fun x : Cl × Ee => del x.1 + ε x.2) (fam) (hf : ∀ r r', (zs (ρ r - ρ r')).Nonempty → zs (ρ r - ρ r') ∈ fam)
    (cc : Finset σ → ℝ) (hc : ∀ S ∈ fam, 0 ≤ cc S ∧ ∀ r r', cov ε S (fun e => ind (ok r e)) (fun e => ind (ok r' e)) ≤ cc S)
    (s : Kc → Ky → _) {p f X : ℝ} (hp : p = Pr fun t : Rr × Ee => ok t.1 t.2) (p0 : 0 < p) (f0 : 0 < f) (X0 : 0 < X)
    (hX : Fintype.card Ky * XX ρ fam cc ≤ X) : ∃ Δ : _ → Kc → ℝ, (∀ ω k, 0 ≤ Δ ω k) ∧ Pr (fun ω => √(X / f) / p < avg (Δ ω)) ≤ f ∧
      ∀ ω : (κ × σ → ι → F) × (κ × σ → F), ∀ k i φ m, (∀ o, 0 ≤ φ o ∧ φ o ≤ 1) → |loop (cell ρ ε del ok ω.1 ω.2 (s k i)) φ m 0 -
        loop (fun _ => p * (Fintype.card Ee / Fintype.card (κ × σ → F))) φ m 0| ≤ Δ ω k := by
  have n : (0 : ℝ) < Fintype.card (κ × σ → F) := by positivity
  have n1 : (0 : ℝ) < Fintype.card Ee := by positivity
  have n2 : (0 : ℝ) < Fintype.card Cl := by positivity
  let u := fun (s : (ι → σ → F) × (κ × σ → F)) A (t : Rr × Ee) => mv A (ρ t.1 + s.1) + s.2 - ε t.2
  let al := fun s A b c => avg fun t : Rr × Ee => ind (ok t.1 t.2) * (Fintype.card (κ × σ → F) * ind (b = del c - u s A t))
  have one : ∀ (y : κ × σ → F) (q : Cl → Ee → Prop), ∑ c, ∑ e, ind (q c e ∧ y = del c + ε e) ≤ 1 := fun y q => by
    rw [← Fintype.sum_prod_type', sum_ind]
    exact Nat.cast_le_one.2 (card_le_one.2 fun a x b z => by
      simp only [mem_filter] at x z; exact inj (x.2.2.symm.trans z.2.2))
  have ex : ∀ y c (q : Ee → Prop), ind (∃ e, q e ∧ y = del c + ε e) = ∑ e, ind (q e ∧ y = del c + ε e) := fun y c q => by
    by_cases h : ∃ e, q e ∧ y = del c + ε e
    · obtain ⟨e, h⟩ := h
      rw [ind_pos ⟨e, h⟩, sum_eq_single e (fun e' _ z => ind_neg fun w => z (congrArg Prod.snd (@inj (c, e') (c, e) (w.2.symm.trans h.2))))
        (by simp), ind_pos h]
    · rw [ind_neg h, sum_eq_zero fun e _ => ind_neg fun w => h ⟨e, w⟩]
  have ce : ∀ s A b c, cell ρ ε del ok A b s c = al s A b c * (Fintype.card Ee / Fintype.card (κ × σ → F)) := fun s A b c => by
    simp only [cell, Pr, al, ex, avg_prod, ← avg_mul]
    refine congrArg avg (funext fun r => ?_)
    rw [avg, eq_div_iff n1.ne', sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [ind_and, show (b = del c - u s A (r, e)) = (mv A (ρ r + s.1) + s.2 + b = del c + ε e) from propext
      ⟨fun h => by rw [h]; simp only [u]; abel, fun h => by simp only [u]; rw [eq_sub_of_add_eq' h]; abel⟩]; field_simp
  have mom : ∀ s c, avg (fun ω : _ × _ => (al s ω.1 ω.2 c - p) ^ 2) ≤ XX ρ fam cc := fun s c => by
    rw [avg_prod, hp, Pr, second, XX, ← sum_coe_sort]
    have : ∀ t t' : Rr × Ee, (fun A => u s A t = u s A t') = fun A => mv A (ρ t.1 - ρ t'.1) = ε t.2 - ε t'.2 := fun t t' => funext fun A => propext (by
      simp only [u, funext_iff, mv, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
      exact forall_congr' fun p => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩)
    simp only [this, slot, Pi.sub_apply, sub_eq_zero]
    simp only [Pr, avg_prod, ← avg_mul, ← avg_sum]
    refine avg_mono fun r => (avg_comm _).trans_le (avg_mono fun r' => ?_)
    have nn := fun (S : fam) (_ : S ∈ univ) => mul_nonneg (ind_nonneg (S.1 ⊆ zs (ρ r - ρ r'))) (hc S.1 S.2).1
    rcases (zs (ρ r - ρ r')).eq_empty_or_nonempty with z | z
    · refine le_trans (le_of_eq ?_) (sum_nonneg nn); simp [z, ind_pos, avg_const]
    · exact ((hc _ (hf _ _ z)).2 r r').trans (le_trans (by rw [ind_pos (Subset.refl _), one_mul]) (single_le_sum nn (mem_univ ⟨_, hf _ _ z⟩)))
  refine ⟨fun ω k => √(∑ i, avg fun c => (al (s k i) ω.1 ω.2 c - p) ^ 2) / p, fun _ _ => div_nonneg (Real.sqrt_nonneg _) p0.le, (markov _ (by positivity)).trans ?_, fun ω k i φ m h => ?_⟩
  · rw [div_le_iff₀ (by positivity), div_pow, Real.sq_sqrt (by positivity), show f * (X / f / p ^ 2) = X * (p ^ 2)⁻¹ by field_simp]
    refine (avg_mono fun ω => avg_sq _).trans ?_
    simp only [div_pow, Real.sq_sqrt (sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _), div_eq_mul_inv _ (p ^ 2), avg_mul]
    refine mul_le_mul_of_nonneg_right ((avg_comm _).trans_le (avg_le fun k => (avg_sum _).trans_le (le_trans ?_ hX))) (by positivity)
    exact (sum_le_card_nsmul _ _ _ fun i _ => (avg_comm _).trans_le (avg_le fun c => mom _ c)).trans_eq (by simp)
  · have cd : (Fintype.card Cl * Fintype.card Ee : ℝ) ≤ Fintype.card (κ × σ → F) := by
      exact_mod_cast Fintype.card_prod Cl Ee ▸ Fintype.card_le_of_injective _ inj
    have p1 : p ≤ 1 := hp ▸ avg_le fun _ => ind_le _
    refine (loop_near (M := cell ρ ε del ok ω.1 ω.2 (s k i)) (fun c => avg_nonneg fun _ => ind_nonneg _) ?_ (sum_pos (fun _ _ => by positivity) univ_nonempty) ?_ h m 0).2.trans ?_
    · simp only [cell, Pr, ex, ← avg_sum]; exact avg_le fun r => one _ fun _ => ok r
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, ← mul_div_assoc]
      exact mul_le_one₀ p1 (by positivity) ((div_le_one n).2 cd)
    · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ((avg_sq fun c => |al (s k i) ω.1 ω.2 c - p|).trans
        (by simp only [sq_abs]; exact single_le_sum (f := fun i => avg fun c => (al (s k i) ω.1 ω.2 c - p) ^ 2)
              (fun _ _ => avg_nonneg fun _ => sq_nonneg _) (mem_univ i)))) p0.le)
      simp only [ce, ← sub_mul, abs_mul, ← sum_mul, abs_of_pos (div_pos n1 n), sum_const, card_univ, nsmul_eq_mul]
      rw [avg]; field_simp
/-- the s = 1 term: e = (magnitudes, signs), the test reads magnitudes only, row i has slot value c0 + sum_j (+-) g_j(m_ij) -/
theorem cov_one {J Mg : Type} [Fintype J] [DecidableEq J] [Fintype Mg] [Nonempty Mg] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (g : J → Mg → F) (c0 : F)
    (ε : (κ × J → Mg) × (κ × J → Bool) → κ × σ → F) (s : σ) (u : (κ × J → Mg) → Prop)
    (hε : ∀ e i, ε e (i, s) = c0 + ∑ j, if e.2 (i, j) then g j (e.1 (i, j)) else -g j (e.1 (i, j))) :
    0 ≤ cov ε {s} (fun e => ind (u e.1)) (fun e => ind (u e.1)) ∧ cov ε {s} (fun e => ind (u e.1)) (fun e => ind (u e.1)) ≤
      (1 + ∑ y ∈ univ.erase 0, ∏ j, avg (fun m => |(ψ (y * g j m)).re|) ^ 2) ^ Fintype.card κ - 1 := by
  have cj : ∀ a, ψ (-a) = (starRingEnd ℂ) (ψ a) := fun a => ψ.map_neg_eq_conj a
  let χ := fun (y : κ → F) (e : (κ × J → Mg) × (κ × J → Bool)) => ∏ p : κ × J, ψ (y p.1 * if e.2 p then g p.2 (e.1 p) else -g p.2 (e.1 p))
  let ph := fun y j => avg fun m => |(ψ (y * g j m)).re|
  have orth : ∀ e e', (Fintype.card F ^ #({s} : Finset σ)) ^ Fintype.card κ * ind (∀ p, p.2 ∈ ({s} : Finset σ) → ε e p = ε e' p) =
      ∑ y, ((χ y e).re * (χ y e').re + (χ y e).im * (χ y e').im) := fun e e' => by
    have : ∑ y, χ y e * (starRingEnd ℂ) (χ y e') = ∏ i, ∑ v, ψ (v * (ε e (i, s) - ε e' (i, s))) := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
      refine sum_congr rfl fun y _ => ?_
      simp only [χ, map_prod, ← cj, ← prod_mul_distrib, ← AddChar.map_add_eq_mul, Fintype.prod_prod_type, hε, add_sub_add_left_eq_sub,
        ← sum_sub_distrib, mul_sum, mul_sub, sub_eq_add_neg (y _ * _)]
      exact prod_congr rfl fun i _ => (map_prod ψ.toMonoidHom (fun j => Multiplicative.ofAdd _) univ).symm
    have := congrArg Complex.re this
    simp only [AddChar.sum_mulShift _ hψ, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      sub_eq_zero, ← Nat.cast_prod, Complex.natCast_re, prod_ite_zero] at this
    rw [this]; simp [ind]
  have val : ∀ y m, avg (fun b => (χ y (m, b)).re) = ∏ p : κ × J, (ψ (y p.1 * g p.2 (m p))).re ∧ avg (fun b => (χ y (m, b)).im) = 0 := fun y m => by
    have : ∑ b, χ y (m, b) = (Fintype.card (κ × J → Bool) * ∏ p : κ × J, (ψ (y p.1 * g p.2 (m p))).re : ℝ) := by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun (p : κ × J) (b : Bool) => ψ (y p.1 * if b then g p.2 (m p) else -g p.2 (m p))]
      simp [cj, Complex.add_conj, prod_mul_distrib]
    simp only [avg, ← Complex.re_sum, ← Complex.im_sum, this, Complex.ofReal_re, Complex.ofReal_im, zero_div, and_true]
    exact mul_div_cancel_left₀ _ (by positivity)
  have key : cov ε {s} (fun e => ind (u e.1)) (fun e => ind (u e.1)) =
      ∑ y ∈ univ.erase (0 : κ → F), avg (fun m => ind (u m) * ∏ p : κ × J, (ψ (y p.1 * g p.2 (m p))).re) ^ 2 := by
    have : ∀ e e' : (κ × J → Mg) × (κ × J → Bool), ind (u e.1) * ind (u e'.1) * (∑ y, ((χ y e).re * (χ y e').re + (χ y e).im * (χ y e').im) - 1) =
        ∑ y, (ind (u e.1) * (χ y e).re * (ind (u e'.1) * (χ y e').re) + ind (u e.1) * (χ y e).im * (ind (u e'.1) * (χ y e').im)) -
          ind (u e.1) * ind (u e'.1) := fun e e' => by rw [mul_sub, mul_sum, mul_one]; congr 2; funext y; ring
    rw [sum_erase_eq_sub (mem_univ _)]
    simp only [cov, orth, this, avg_sub, avg_sum, avg_add, ← mul_avg, avg_mul]
    simp [avg_prod, ← mul_avg, (val _ _).1, (val _ _).2, avg_const, sq]
  refine ⟨key ▸ sum_nonneg fun _ _ => sq_nonneg _, key ▸ (sum_le_sum (g := fun y => ∏ i, ∏ j, ph (y i) j ^ 2) fun y _ => ?_).trans_eq ?_⟩
  · rw [← Fintype.prod_prod_type' fun i j => ph (y i) j ^ 2, prod_pow, ← avg_pi fun (p : κ × J) m => |(ψ (y p.1 * g p.2 m)).re|]
    have b := fun m => abs_le.1 ((abs_mul (ind (u m)) (∏ p : κ × J, (ψ (y p.1 * g p.2 (m p))).re)).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (ind_nonneg _)).trans_le (ind_le _))).trans_eq (abs_prod ..)))
    refine sq_le_sq' (le_trans (le_of_eq ?_) (avg_mono fun m => (b m).1)) (avg_mono fun m => (b m).2)
    simp only [avg, sum_neg_distrib, neg_div]
  · have z : ∀ j, ph 0 j = 1 := fun j => by simp [ph, avg_const]
    rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun (_ : κ) v => ∏ j, ph v j ^ 2]
    simp [z, ph, avg_const]
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.cov_one
#print axioms EitherOrderSigning.ManyMessageSet.slot
#print axioms EitherOrderSigning.ManyMessageSet.second
#print axioms EitherOrderSigning.ManyMessageSet.shift_law
