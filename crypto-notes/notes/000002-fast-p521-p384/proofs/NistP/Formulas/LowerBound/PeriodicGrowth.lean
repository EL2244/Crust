import NistP.Formulas.LowerBound.PeriodicOrders
import NistP.Formulas.LowerBound.Energy

/-!
# Periodic programs: the energy of the values known

A step doubles the energy at most, and a period multiplies it by `4 D` at least. So `4 D ≤ 2ⁿ` for `n` values a period;
and `4 ≤ D`, since no value has a deeper pole, for its weight, than the first values have.
-/
namespace NistP.LowerBound

open Function

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

namespace Run
variable (R : Run σ ι) (E : Places σ)

/-- The order of a value at a point. -/
def o (j : ι × ℕ) (Q : E.P) : ℝ := E.ord Q (R.val j)

theorem finite_cast {f : F} (hf : f ≠ 0) : (support fun Q => (E.ord Q f : ℝ)).Finite :=
  (E.finite hf).subset fun Q hQ h => hQ (by simp only [h, Int.cast_zero])

theorem finsum_cast {f : F} (hf : f ≠ 0) : ∑ᶠ Q, (E.ord Q f : ℝ) = 0 := by
  have := (Int.castAddHom ℝ).map_finsum (E.finite hf)
  rw [E.sum_ord hf, map_zero] at this
  exact this.symm

theorem finite_o (j : ι × ℕ) : (support (R.o E j)).Finite := finite_cast E (R.val_ne j)

theorem finsum_o (j : ι × ℕ) : ∑ᶠ Q, R.o E j Q = 0 := finsum_cast E (R.val_ne j)

theorem o_sh (j : ι × ℕ) (Q : E.P) : R.o E (sh j) Q = R.o E j (E.dbl Q) + R.wt j * E.ord Q R.ψ := by
  rw [o, val_sh, E.ord_mul Q ((map_ne_zero σ).2 (R.val_ne j)) (pow_ne_zero _ (R.ψ_ne j)),
    E.ord_map Q (R.val_ne j), E.ord_pow Q (R.ψ_ne j)]
  push_cast; rfl

theorem exists_factors {j : ι × ℕ} (h : R.val j ∈ R.products (R.wt j)) (Q : E.P) :
    ∃ a b, R.wt a + R.wt b = R.wt j ∧ R.o E a Q + R.o E b Q ≤ R.o E j Q := by
  obtain ⟨_, ⟨a, b, e, rfl⟩, l⟩ := E.exists_le_of_mem_span Q h (R.val_ne j)
  rw [E.ord_mul Q (R.val_ne a) (R.val_ne b)] at l
  exact ⟨a, b, e, by unfold o; exact_mod_cast l⟩

/-- The envelope of the values in `S` at the point `Q`. -/
noncomputable def env (S : Finset (ι × ℕ)) (Q : E.P) (x : ℝ) : ℝ :=
  S.fold max 0 fun j => R.wt j * x - R.o E j Q

theorem env_le {S : Finset (ι × ℕ)} {Q : E.P} {x c : ℝ} :
    R.env E S Q x ≤ c ↔ 0 ≤ c ∧ ∀ j ∈ S, R.wt j * x - R.o E j Q ≤ c := Finset.fold_max_le _

theorem env_nonneg (S : Finset (ι × ℕ)) (Q : E.P) (x : ℝ) : 0 ≤ R.env E S Q x := ((R.env_le E).1 le_rfl).1

theorem le_env {S : Finset (ι × ℕ)} {j : ι × ℕ} (h : j ∈ S) (Q : E.P) (x : ℝ) :
    R.wt j * x - R.o E j Q ≤ R.env E S Q x := ((R.env_le E).1 le_rfl).2 j h

theorem env_insert [DecidableEq (ι × ℕ)] (j : ι × ℕ) (S : Finset (ι × ℕ)) (Q : E.P) (x : ℝ) :
    R.env E (insert j S) Q x = max (R.env E S Q x) (R.wt j * x - R.o E j Q) := by
  refine le_antisymm ((R.env_le E).2 ⟨le_max_of_le_left (R.env_nonneg E ..), fun l hl => ?_⟩)
    (max_le ((R.env_le E).2 ⟨R.env_nonneg E .., fun l hl => R.le_env E (Finset.mem_insert_of_mem hl) ..⟩)
      (R.le_env E (Finset.mem_insert_self ..) ..))
  rcases Finset.mem_insert.1 hl with rfl | hl
  exacts [le_max_right .., le_max_of_le_left (R.le_env E hl ..)]

theorem exists_rep (S : Finset (ι × ℕ)) (Q : E.P) :
    ∃ M : Multiset ℝ, M.card = S.sup R.wt ∧ ∀ x, rep M x = R.env E S Q x := by
  classical
  induction S using Finset.induction_on_max_value R.wt with
  | empty => exact ⟨0, by simp, by simp [env]⟩
  | insert j S _ hmax ih =>
    obtain ⟨M, hc, hM⟩ := ih
    have le : S.sup R.wt ≤ R.wt j := Finset.sup_le hmax
    obtain ⟨N, hN, e⟩ := exists_rep_max M (hc.trans_le le) (R.wt_pos j) (R.o E j Q)
    exact ⟨N, by rw [hN, Finset.sup_insert, sup_eq_left.2 le], fun x => by rw [e, hM, env_insert]⟩

/-- The envelopes of the values in `S`. -/
noncomputable def fam (S : Finset (ι × ℕ)) : Fam E.P where
  T := S.sup R.wt
  M Q := (R.exists_rep E S Q).choose
  card Q := (R.exists_rep E S Q).choose_spec.1
  fin := (S.finite_toSet.biUnion fun j _ => R.finite_o E j).subset fun Q ⟨s, hs, h0⟩ => by
    by_contra h
    simp only [Set.mem_iUnion, mem_support, not_exists, not_not, Finset.mem_coe] at h
    obtain ⟨hc, hM⟩ := (R.exists_rep E S Q).choose_spec
    refine h0 (eq_zero_of_rep (fun x => ?_) s hs)
    rw [hM, hc]
    refine le_antisymm ((R.env_le E).2 ⟨by positivity, fun j hj => ?_⟩) ?_
    · have : (R.wt j : ℝ) ≤ (S.sup R.wt : ℕ) := by exact_mod_cast Finset.le_sup (f := R.wt) hj
      rw [h j hj, sub_zero]
      exact (mul_le_mul_of_nonneg_left (le_max_left x 0) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right this (le_max_right ..))
    · rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, mul_zero]; exact R.env_nonneg E ..
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simpa using R.env_nonneg E ∅ Q x
      obtain ⟨j, hj, e⟩ := S.exists_mem_eq_sup hS R.wt
      simpa [e, h j hj, max_eq_left hx] using R.le_env E hj Q x

theorem rep_fam (S : Finset (ι × ℕ)) (Q : E.P) (x : ℝ) : rep ((R.fam E S).M Q) x = R.env E S Q x :=
  (R.exists_rep E S Q).choose_spec.2 x

theorem sum_le_o {S : Finset (ι × ℕ)} {j : ι × ℕ} (hj : j ∈ S) (e : S.sup R.wt = R.wt j) (Q : E.P) :
    ((R.fam E S).M Q).sum ≤ R.o E j Q :=
  sum_le_of_line fun x => by
    rw [Fam.card, rep_fam, show (R.fam E S).T = R.wt j from e]; exact R.le_env E hj Q x

theorem mass_nonneg {S : Finset (ι × ℕ)} (hS : S.Nonempty) : 0 ≤ (R.fam E S).mass := by
  obtain ⟨j, hj, e⟩ := S.exists_mem_eq_sup hS R.wt
  have := finsum_le_finsum_of_finite (R.fam E S).finite_sum (R.finite_o E j) (R.sum_le_o E hj e)
  rw [finsum_o] at this
  rw [Fam.mass]; linarith

/-- The energy of a set of values. -/
noncomputable def energy (S : Finset (ι × ℕ)) : ℝ := (R.fam E S).pair (R.fam E S)

theorem energy_sh {S S' : Finset (ι × ℕ)} (hS : S.Nonempty) (h : ∀ j ∈ S, sh j ∈ S') :
    4 * R.D * R.energy E S ≤ R.energy E S' := by
  obtain ⟨j₀, hj₀⟩ := hS
  have hD : 0 < R.D := by linarith [R.two_le]
  have hc := finite_cast E (R.ψ_ne j₀)
  have h0 := finsum_cast E (R.ψ_ne j₀)
  rw [energy, ← Fam.pair_pull _ E.card_fiber hc hD h0]
  refine Fam.pair_self_le (fun Q x => ?_) ?_ ?_ (R.mass_nonneg E ⟨_, h j₀ hj₀⟩)
  · simp only [Fam.pull, rep_pull hD, rep_fam]
    refine (R.env_le E).2 ⟨R.env_nonneg E .., fun j hj => ?_⟩
    have := R.le_env E (h j hj) Q x
    rw [wt_sh, o_sh] at this
    push_cast at this
    linarith
  · obtain ⟨j, hj, e⟩ := S.exists_mem_eq_sup ⟨j₀, hj₀⟩ R.wt
    show R.D * S.sup R.wt ≤ S'.sup R.wt
    rw [e, ← wt_sh]
    exact Finset.le_sup (f := R.wt) (h j hj)
  · rw [Fam.mass_pull _ _ _ hD h0]
    linarith [R.mass_nonneg E ⟨j₀, hj₀⟩]

namespace Sorted
variable {R} [Fintype ι] (Z : R.Sorted)

/-- The weights in their order. -/
def W (c : ℕ) : ℕ := R.wt (Z.u c)

theorem W_mono : Monotone Z.W := Z.mono

theorem W_add (c : ℕ) : Z.W (c + Fintype.card ι) = R.D * Z.W c := by rw [W, Z.u_add, wt_sh, W]

open Classical in
/-- The values known before step `c`. -/
noncomputable def S (c : ℕ) : Finset (ι × ℕ) :=
  (Finset.univ ×ˢ Finset.range Z.t).filter (fun j => R.wt j < Z.t) ∪ (Finset.range c).image Z.u

theorem mem_S {c : ℕ} {j : ι × ℕ} : j ∈ Z.S c ↔ R.wt j < Z.t ∨ ∃ a < c, Z.u a = j := by
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_image, true_and]
  exact or_congr ⟨fun h => h.2, fun h => ⟨(R.lt_wt j).trans h, h⟩⟩ Iff.rfl

open Classical in
theorem S_succ (c : ℕ) : Z.S (c + 1) = insert (Z.u c) (Z.S c) := by
  ext j
  simp only [Finset.mem_insert, mem_S, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro (h | ⟨a, h | rfl, rfl⟩)
    exacts [.inr (.inl h), .inr (.inr ⟨a, h, rfl⟩), .inl rfl]
  · rintro (rfl | h | ⟨a, h, rfl⟩)
    exacts [.inr ⟨c, .inr rfl, rfl⟩, .inl h, .inr ⟨a, .inl h, rfl⟩]

theorem mem_S_of_lt {c : ℕ} {j : ι × ℕ} (h : R.wt j < Z.W c) : j ∈ Z.S c := by
  rcases Z.early_or j with h' | ⟨a, rfl⟩
  exacts [Z.mem_S.2 (.inl h'), Z.mem_S.2 (.inr ⟨a, Z.W_mono.reflect_lt h, rfl⟩)]

theorem wt_le {c : ℕ} {j : ι × ℕ} (h : j ∈ Z.S c) : R.wt j ≤ Z.W c := by
  rcases Z.mem_S.1 h with h | ⟨a, ha, rfl⟩
  exacts [h.le.trans (Z.le_wt c), Z.W_mono ha.le]

theorem sup_S (c : ℕ) : (Z.S (c + 1)).sup R.wt = Z.W c := by
  classical
  rw [S_succ, Finset.sup_insert]
  exact sup_eq_left.2 (Finset.sup_le fun j hj => Z.wt_le hj)

theorem sh_mem {c : ℕ} {j : ι × ℕ} (h : j ∈ Z.S c) : sh j ∈ Z.S (c + Fintype.card ι) := by
  rcases Z.mem_S.1 h with h | ⟨a, ha, rfl⟩
  · refine Z.mem_S_of_lt ?_
    rw [wt_sh, W_add]
    exact Nat.mul_lt_mul_of_pos_left (h.trans_le (Z.le_wt c)) (by linarith [R.two_le])
  · exact Z.mem_S.2 (.inr ⟨a + Fintype.card ι, by omega, Z.u_add a⟩)

theorem S_nonempty (c : ℕ) : (Z.S c).Nonempty := ⟨((Z.u 0).1, 0), Z.mem_S.2 (.inl (Z.first _))⟩

theorem env_succ (c : ℕ) (Q : E.P) (x : ℝ) :
    R.env E (Z.S (c + 1)) Q x = max (R.env E (Z.S c) Q x) (Z.W c * x - R.o E (Z.u c) Q) := by
  classical
  rw [S_succ, env_insert]; rfl

/-- One step: the energy doubles at most, and if it does, the new line meets twice the envelope at every corner. -/
theorem step [Nonempty E.P] (c : ℕ) : R.energy E (Z.S (c + 1)) ≤ 2 * R.energy E (Z.S c) ∧
    (2 * R.energy E (Z.S c) ≤ R.energy E (Z.S (c + 1)) →
      (∀ Q, ∀ s ∈ (R.fam E (Z.S c)).M Q, R.env E (Z.S (c + 1)) Q s = 2 * R.env E (Z.S c) Q s) ∧
      (0 < (R.fam E (Z.S c)).mass → Z.W c = 2 * (Z.S c).sup R.wt)) := by
  have hT : (R.fam E (Z.S (c + 1))).T = Z.W c := Z.sup_S c
  have fac : ∀ Q, ∃ a ∈ Z.S c, ∃ b ∈ Z.S c, R.wt a + R.wt b = Z.W c ∧
      R.o E a Q + R.o E b Q ≤ R.o E (Z.u c) Q := fun Q => by
    obtain ⟨a, b, e, l⟩ := R.exists_factors E (Z.late c) Q
    have := R.wt_pos a
    have := R.wt_pos b
    exact ⟨a, Z.mem_S_of_lt (by unfold W; omega), b, Z.mem_S_of_lt (by unfold W; omega), e, l⟩
  have := Fam.pair_step (H := R.fam E (Z.S c)) (H' := R.fam E (Z.S (c + 1))) (o := R.o E (Z.u c))
    (fun Q x => by rw [rep_fam, rep_fam, hT, env_succ])
    (fun Q x => by
      obtain ⟨a, ha, b, hb, e, l⟩ := fac Q
      have la := R.le_env E ha Q x
      have lb := R.le_env E hb Q x
      rw [rep_fam, hT, ← e]
      push_cast
      linarith)
    (hT ▸ Finset.sup_le fun j hj => Z.wt_le hj)
    (by
      obtain ⟨a, ha, b, hb, e, -⟩ := fac (Classical.arbitrary _)
      have la := Finset.le_sup (f := R.wt) ha
      have lb := Finset.le_sup (f := R.wt) hb
      rw [hT, show (R.fam E (Z.S c)).T = (Z.S c).sup R.wt from rfl]
      omega)
    (R.mass_nonneg E (Z.S_nonempty c)) (R.finsum_o E _)
  simp only [rep_fam, hT] at this
  exact this

/-- The deepest pole for its weight among the first values. -/
noncomputable def μ (Q : E.P) : ℝ := (Z.S 0).inf' (Z.S_nonempty 0) fun j => R.o E j Q / R.wt j

/-- The order of a value as a section: its order plus its share of the poles. -/
noncomputable def O (j : ι × ℕ) (Q : E.P) : ℝ := R.o E j Q - Z.μ E Q * R.wt j

theorem O_nonneg (j : ι × ℕ) (Q : E.P) : 0 ≤ Z.O E j Q := by
  induction h : R.wt j using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    rcases Z.early_or j with h' | ⟨c, rfl⟩
    · have := Finset.inf'_le (fun j => R.o E j Q / R.wt j) (Z.mem_S.2 (.inl h') : j ∈ Z.S 0)
      rw [le_div_iff₀ (by exact_mod_cast R.wt_pos j)] at this
      exact sub_nonneg.2 this
    · obtain ⟨a, b, e, l⟩ := R.exists_factors E (Z.late c) Q
      have := R.wt_pos a
      have := R.wt_pos b
      have la := ih _ (by omega) a rfl
      have lb := ih _ (by omega) b rfl
      unfold O at la lb ⊢
      rw [← e]
      push_cast
      linarith

theorem exists_O_eq_zero (Q : E.P) : ∃ j ∈ Z.S 0, Z.O E j Q = 0 := by
  obtain ⟨j, hj, e⟩ := (Z.S 0).exists_mem_eq_inf' (Z.S_nonempty 0) fun j => R.o E j Q / R.wt j
  refine ⟨j, hj, ?_⟩
  rw [O, μ, e, div_mul_cancel₀ _ (by exact_mod_cast (R.wt_pos j).ne'), sub_self]

theorem finite_μ : (support (Z.μ E)).Finite :=
  ((Z.S 0).finite_toSet.biUnion fun j _ => R.finite_o E j).subset fun Q hQ => by
    by_contra h
    simp only [Set.mem_iUnion, mem_support, not_exists, not_not, Finset.mem_coe] at h
    obtain ⟨j, hj, e⟩ := Z.exists_O_eq_zero E Q
    rw [O, h j hj, zero_sub, neg_eq_zero, mul_eq_zero] at e
    exact hQ (e.resolve_right (by exact_mod_cast (R.wt_pos j).ne'))

theorem finite_O (j : ι × ℕ) : (support (Z.O E j)).Finite :=
  ((R.finite_o E j).union (Z.finite_μ E)).subset fun Q hQ => by
    by_contra h
    simp only [Set.mem_union, mem_support, not_or, not_not] at h
    exact hQ (by simp only [O, h.1, h.2, zero_mul, sub_zero])

theorem finsum_O (j : ι × ℕ) : ∑ᶠ Q, Z.O E j Q = R.wt j * -∑ᶠ Q, Z.μ E Q := by
  simp only [O, mul_comm (Z.μ E _)]
  rw [finsum_sub_distrib (R.finite_o E j) (Fam.finite_mul _ (Z.finite_μ E)), finsum_o,
    ← mul_finsum' _ _ (Z.finite_μ E)]
  ring

variable {E} (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q)
include hm

theorem finsum_μ_neg : ∑ᶠ Q, Z.μ E Q < 0 := by
  by_contra h
  obtain ⟨j, l, Q, hne⟩ := hm
  have z : ∀ j, R.o E j Q = Z.μ E Q * R.wt j := fun j => sub_eq_zero.1
    (finsum_eq_zero_of_nonneg (Z.finite_O E j) (Z.O_nonneg E j) (by
      rw [finsum_O]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)) Q)
  exact hne (by rw [z, z]; ring)

theorem exists_O_pos (j : ι × ℕ) : ∃ Q, 0 < Z.O E j Q := by
  by_contra h
  push Not at h
  have := Z.finsum_O E j
  rw [finsum_congr fun Q => le_antisymm (h Q) (Z.O_nonneg E j Q), finsum_zero] at this
  have p : (0 : ℝ) < R.wt j := by exact_mod_cast R.wt_pos j
  nlinarith [Z.finsum_μ_neg hm]

theorem mass_pos_of {c : ℕ} (h : ∀ Q, ∀ s ∈ (R.fam E (Z.S c)).M Q, R.env E (Z.S c) Q s = 0) :
    0 < (R.fam E (Z.S c)).mass := by
  have le : ∀ Q, ((R.fam E (Z.S c)).M Q).sum ≤ (R.fam E (Z.S c)).T * Z.μ E Q := fun Q => by
    obtain ⟨j, hj, e⟩ := Z.exists_O_eq_zero E Q
    have hj' : j ∈ Z.S c := Z.mem_S.2 ((Z.mem_S.1 hj).imp_right fun ⟨a, ha, _⟩ => absurd ha (by omega))
    rw [← (R.fam E (Z.S c)).card Q, ← nsmul_eq_mul]
    refine Multiset.sum_le_card_nsmul _ _ fun s hs => ?_
    have l := R.le_env E hj' Q s
    have p : (0 : ℝ) < R.wt j := by exact_mod_cast R.wt_pos j
    rw [h Q s hs, sub_eq_zero.1 e] at l
    nlinarith
  have := finsum_le_finsum_of_finite (R.fam E (Z.S c)).finite_sum (Fam.finite_mul _ (Z.finite_μ E)) le
  rw [← mul_finsum' _ _ (Z.finite_μ E)] at this
  obtain ⟨j, hj⟩ := Z.S_nonempty c
  have p : (0 : ℝ) < (R.fam E (Z.S c)).T := by
    exact_mod_cast (R.wt_pos j).trans_le (Finset.le_sup (f := R.wt) hj)
  rw [Fam.mass]
  nlinarith [Z.finsum_μ_neg hm]

theorem energy_pos (c : ℕ) : 0 < R.energy E (Z.S c) := by
  by_contra h
  rw [energy, Fam.pair_eq] at h
  have nn := (R.fam E (Z.S c)).over_nonneg (R.fam E (Z.S c))
  have m := R.mass_nonneg E (Z.S_nonempty c)
  obtain ⟨j, hj⟩ := Z.S_nonempty c
  have p : (0 : ℝ) < (R.fam E (Z.S c)).T := by
    exact_mod_cast (R.wt_pos j).trans_le (Finset.le_sup (f := R.wt) hj)
  have := Z.mass_pos_of hm (c := c) fun Q s hs => by
    have z := finsum_eq_zero_of_nonneg (Fam.finite_over _ _) nn (by nlinarith) Q
    rw [← rep_fam]
    exact Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (fun t ht => by
      obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 ht
      exact rep_nonneg ..) z _ (Multiset.mem_map_of_mem _ hs)
  nlinarith [finsum_nonneg nn]

omit hm in
theorem energy_add_le [Nonempty E.P] (c m : ℕ) : R.energy E (Z.S (c + m)) ≤ 2 ^ m * R.energy E (Z.S c) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← add_assoc]; linarith [(Z.step E (c + m)).1]

include Z in
theorem four_mul_le : 4 * R.D ≤ 2 ^ Fintype.card ι := by
  have : Nonempty E.P := let ⟨_, _, Q, _⟩ := hm; ⟨Q⟩
  have := (R.energy_sh E (Z.S_nonempty 0) fun j => Z.sh_mem).trans (Z.energy_add_le (E := E) 0 _)
  exact_mod_cast le_of_mul_le_mul_right this (Z.energy_pos hm 0)

omit hm in
theorem carry_nonneg (Q : E.P) : 0 ≤ Z.μ E (E.dbl Q) + E.ord Q R.ψ - R.D * Z.μ E Q := by
  obtain ⟨j, -, e⟩ := Z.exists_O_eq_zero E (E.dbl Q)
  have := Z.O_nonneg E (sh j) Q
  rw [O, o_sh, wt_sh, sub_eq_zero.1 e] at this
  have p : (0 : ℝ) < R.wt j := by exact_mod_cast R.wt_pos j
  push_cast at this
  nlinarith

omit hm in
theorem finite_carry : (support fun Q => Z.μ E (E.dbl Q) + E.ord Q R.ψ - R.D * Z.μ E Q).Finite :=
  (((finite_preimage_of_fiber E.card_fiber (Z.finite_μ E)).union (finite_cast E (R.ψ_ne (Z.u 0)))).union
    (Z.finite_μ E)).subset fun Q hQ => by
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, mem_support, not_or, not_not] at h
      exact hQ (by simp only [h.1.1, h.1.2, h.2, mul_zero, add_zero, sub_zero])

omit hm in
theorem finsum_carry : ∑ᶠ Q, (Z.μ E (E.dbl Q) + E.ord Q R.ψ - R.D * Z.μ E Q) = (4 - R.D) * ∑ᶠ Q, Z.μ E Q := by
  have a := finite_preimage_of_fiber E.card_fiber (Z.finite_μ E)
  have b := finite_cast E (R.ψ_ne (Z.u 0))
  rw [finsum_sub_distrib ((a.union b).subset (support_add _ _)) (Fam.finite_mul _ (Z.finite_μ E)),
    finsum_add_distrib a b, finsum_comp_of_fiber E.card_fiber (Z.finite_μ E), finsum_cast E (R.ψ_ne (Z.u 0)),
    ← mul_finsum' _ _ (Z.finite_μ E)]
  ring

include Z in
theorem four_le : 4 ≤ R.D := by
  have := finsum_nonneg (Z.carry_nonneg (E := E))
  rw [finsum_carry] at this
  have : (4 : ℝ) ≤ R.D := by nlinarith [Z.finsum_μ_neg hm]
  exact_mod_cast this

omit hm in
theorem O_sh (hD : R.D = 4) (j : ι × ℕ) (Q : E.P) : Z.O E (sh j) Q = Z.O E j (E.dbl Q) := by
  have := finsum_eq_zero_of_nonneg Z.finite_carry Z.carry_nonneg (by rw [finsum_carry, hD]; simp) Q
  rw [O, O, o_sh, wt_sh]
  push_cast
  linear_combination (R.wt j : ℝ) * this

end Sorted
end Run
end NistP.LowerBound
