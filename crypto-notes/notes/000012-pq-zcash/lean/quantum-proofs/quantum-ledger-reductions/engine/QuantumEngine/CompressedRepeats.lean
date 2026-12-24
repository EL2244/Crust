import QuantumEngine.PurifiedCompressedRun
/-! Repeats in the compressed cells, and consistency of lookups with the log. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]

theorem run_succ' (U O : ℕ → E →ₗ[ℂ] E) (k : ℕ) : ∀ t, run U O t (k + 1) = U (t + k + 1) * O (t + k) * run U O t k := by
  induction k with
  | zero => intro t; simp [run]
  | succ k ih => intro t; rw [run, ih, run, Nat.add_right_comm t 1 k]; simp only [mul_assoc, Nat.add_assoc]
theorem sqrt_sum (n : ℕ) : ∑ j ∈ range n, √(j : ℝ) ≤ 2 / 3 * √(n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have b2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
    have a0 := Real.sqrt_nonneg (n : ℝ)
    have b0 := Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)
    generalize √(n : ℝ) = a at *
    generalize √((n + 1 : ℕ) : ℝ) = b at *
    have e : b ^ 2 - a ^ 2 = 1 := by rw [a2, b2]; push_cast; ring
    have : 0 ≤ (b - a) ^ 2 * (b + a / 2) := by positivity
    have e2 : a = a * (b ^ 2 - a ^ 2) := by rw [e, mul_one]
    nlinarith
/-- Two name cells hold one value. -/
def Rep (D : DB X Y) : Prop := ∃ x x', x ≠ x' ∧ D x ≠ none ∧ D x = D x'
def nfill (D : DB X Y) : ℕ := (univ.filter fun x => D x ≠ none).card
theorem nfill_le (D : DB X Y) (x : X) : nfill (Function.update D x none) ≤ nfill D ∧ nfill D ≤ nfill (Function.update D x none) + 1 := by
  refine ⟨Finset.card_le_card fun x' h => ?_, le_trans (Finset.card_le_card fun x' h => ?_) (Finset.card_insert_le x _)⟩
  all_goals by_cases k : x' = x <;> simp_all
theorem rep_few (D : DB X Y) (x : X) : (univ.filter fun y => ¬ (Rep (Function.update D x (some y))
    ↔ Rep (Function.update D x none))).card ≤ nfill (Function.update D x none) := by
  refine le_trans (Finset.card_le_card_of_injOn some (fun y h => ?_) (Option.some_injective _).injOn)
    (Finset.card_image_le (f := Function.update D x none))
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_image, Set.mem_image] at h ⊢
  by_contra c
  push Not at c
  have c' : ∀ x', x' ≠ x → D x' ≠ some y := fun x' k e => c x' (by simp [k, e]) (by simp [k, e])
  refine h ⟨fun ⟨a, a', ne, h1, h2⟩ => ⟨a, a', ne, ?_⟩, fun ⟨a, a', ne, h1, h2⟩ => ⟨a, a', ne, ?_⟩⟩
  · have := c' a; have := c' a'
    by_cases k : a = x <;> by_cases k' : a' = x <;> simp_all [eq_comm (a := some y)]
  · by_cases k : a = x <;> by_cases k' : a' = x <;> simp_all
theorem near_two {B : Type} [Fintype B] {p : B → Prop} {U : Reg B ℂ →ₗ[ℂ] Reg B ℂ} {c : ℝ} (u : Uni U)
    (h : Near (fun l => pj fun b => decide (p b) = l) U c) (x : Reg B ℂ) (hx : ‖x‖ ^ 2 = 1) :
    ‖pj p (U x)‖ ≤ ‖pj p x‖ + c / √2 := by
  have k := h.2 x
  have e : (pj fun b => decide (p b) = false) = 1 - pj p := by
    ext x b; simp only [pj_ap, LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply]
    by_cases p b <;> simp [*]
  simp only [Fintype.sum_bool, e, decide_eq_true_eq, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    sub_sub_sub_cancel_left, norm_sub_rev (U (pj p x)), hx] at k
  have c0 := h.1
  have k2 : ‖pj p (U x) - U (pj p x)‖ ≤ c / √2 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, div_pow, Real.sq_sqrt zero_le_two]
    linarith
  have k3 : ‖U (pj p x)‖ = ‖pj p x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (u.norm _)
  linarith [norm_sub_norm_le (pj p (U x)) (U (pj p x))]

namespace Two
variable (𝒯 : Two W X Y Pt Val)
theorem pjD (p : DB X Y → (Pt → Val) → Prop) (m : DB X Y → (Pt → Val) → Matrix W W ℂ) (x : S2 W X Y Pt Val) :
    pj (fun b : B2 W X Y Pt Val => p b.1.2 b.2) (onW m x) = onW m (pj (fun b => p b.1.2 b.2) x) :=
  LinearMap.congr_fun (pj_onW (p := fun b : B2 W X Y Pt Val => p b.1.2 b.2) fun _ _ _ _ _ => Iff.rfl).eq x
def ψ (t : ℕ) : S2 W X Y Pt Val := run 𝒯.comp.U 𝒯.comp.O 0 t (𝒯.V 0 𝒯.comp.init)
theorem rep_ind (t : ℕ) : ‖𝒯.ψ t‖ ^ 2 = 1 ∧ pj (fun b => nfill b.1.2 ≤ t) (𝒯.ψ t) = 𝒯.ψ t ∧
    ‖pj (fun b => Rep b.1.2) (𝒯.ψ t)‖ ≤ ∑ j ∈ range t, 4 * √(j / Fintype.card Y) / √2 := by
  have nn : ∀ {U : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val}, Uni U → ∀ x, ‖U x‖ = ‖x‖ := fun u x =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (u.norm _)
  induction t with
  | zero =>
    have s : ∀ b, 𝒯.comp.init b ≠ 0 → ∀ x, b.1.2 x = none := fun b hb x => by
      by_contra c
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
      refine hb ?_
      simp only [comp, start]
      rw [Finset.prod_eq_zero (mem_univ x) (by simp [e, bot])]; simp
    simp only [ψ, run, Module.End.one_apply]
    refine ⟨by rw [(𝒯.V_uni 0).norm, 𝒯.comp.unit, one_pow], ?_, ?_⟩
    · rw [V, pjD fun D _ => nfill D ≤ 0, pj_supp (q := fun _ => True) fun b hb => by simp [nfill, s b hb],
        pj_true fun _ => trivial]; rfl
    · rw [V, pjD fun D _ => Rep D, pj_supp (q := fun _ => False) fun b hb => by simp [Rep, s b hb],
        pj_false fun _ => not_false]; simp
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : 𝒯.ψ (t + 1) = 𝒯.V (t + 1) ((Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val) (𝒯.O t (𝒯.ψ t))) := by
      rw [ψ, run_succ', Nat.zero_add, comp_U, comp_O]; rfl
    have j1 : ‖𝒯.O t (𝒯.ψ t)‖ ^ 2 = 1 := by rw [(𝒯.O_uni t).norm, i1]
    have j2 : pj (fun b => nfill b.1.2 ≤ t) (𝒯.O t (𝒯.ψ t)) = 𝒯.O t (𝒯.ψ t) := by
      rw [O, pjD fun D _ => nfill D ≤ t, i2]
    have j3 : ‖pj (fun b => Rep b.1.2) (𝒯.O t (𝒯.ψ t))‖ = ‖pj (fun b => Rep b.1.2) (𝒯.ψ t)‖ := by
      rw [O, pjD fun D _ => Rep D]; exact nn (𝒯.O_uni t) _
    generalize 𝒯.O t (𝒯.ψ t) = χ at *
    set K : B2 W X Y Pt Val → Prop := fun b => nfill (Function.update b.1.2 (𝒯.nad t b.1.1) none) ≤ t with hK
    have c1 : Commute (pj K) (Cs (𝒯.nad t)) := (at' _).pj_op (fun b v => by simp [hK, at']) _
    have c2 := (c1.mul_right (𝒯.pj_N t fun a D _ => nfill (Function.update D a none) ≤ t)).mul_right c1
    have k1 : pj K χ = χ := by
      rw [← j2, ← Module.End.mul_apply, pj_mul_of' fun b h => (nfill_le _ _).1.trans h]
    have k2 : pj K ((Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val) χ) = (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val) χ := by
      rw [← Module.End.mul_apply, c2.eq, Module.End.mul_apply, k1]
    have nr := near_two (p := fun b => Rep b.1.2 ∧ K b) (𝒯.N'_uni t) (near_query (ℓ := at' (𝒯.nad t)) (Γ := t) (fun b => by
      by_cases k : K b
      · refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun y h => ?_) ((rep_few b.1.2 (𝒯.nad t b.1.1)).trans k))
        simp only [hK] at k
        simpa [hK, at', k] using h
      · simp only [hK] at k
        simp [hK, at', k]) (Nat.cast_nonneg t) (𝒯.N_uni t)
      fun l => 𝒯.pj_N t fun a D _ => @decide (Rep D ∧ nfill (Function.update D a none) ≤ t) (Classical.propDecidable _) = l) χ j1
    rw [← pj_mul, Module.End.mul_apply (pj _), Module.End.mul_apply (pj _), k1, k2, j3] at nr
    refine ⟨by rw [e, (𝒯.V_uni _).norm, (𝒯.N'_uni t).norm, j1], ?_, ?_⟩
    · rw [e, V, pjD fun D _ => nfill D ≤ t + 1, ← k2, ← Module.End.mul_apply (pj _),
        pj_mul_of' fun b h => (nfill_le _ _).2.trans (Nat.succ_le_succ h)]
    · rw [e, V, pjD fun D _ => Rep D, Finset.sum_range_succ]
      exact (nn (𝒯.V_uni _) _).trans_le (nr.trans (add_le_add i3 le_rfl))
theorem rep : ‖pj (fun b => Rep b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ 32 / 9 * 𝒯.q ^ 3 / Fintype.card Y := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((𝒯.rep_ind 𝒯.q).2.2.trans
    (show _ ≤ 4 * (2 / 3 * √(𝒯.q : ℝ) ^ 3 / √(Fintype.card Y)) / √2 from ?_)) 2).trans_eq ?_
  · simp only [Real.sqrt_div (Nat.cast_nonneg _), ← Finset.sum_div, ← Finset.mul_sum]
    have := sqrt_sum 𝒯.q
    gcongr
  · simp only [div_pow, mul_pow, ← pow_mul]
    rw [mul_comm 3 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt zero_le_two]
    ring
end Two

/-- Cons: the lookups return the logged calls. -/
def Cons {Pl : Type} [LinearOrder X] (pl : X → Pl) (log D : DB X Y) : Prop :=
  ∀ x y, log x = some y → lk pl D (pl x) y = x
/-- Repeats in the compressed cells, and consistency of lookups with the log. -/
theorem Two.record {Pl : Type} [LinearOrder X] (pl : X → Pl) (𝒯 : Two W X Y Pt Val) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k)
    (tr : ∀ b, 𝒯.pure.φ b ≠ 0 → ∀ x, log b.1.1 x ≠ none → b.1.2 x = log b.1.1 x) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 32 / 9 * 𝒯.q ^ 3) / Fintype.card Y := by
  rw [add_div]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add (𝒯.logged log hk tr) 𝒯.rep)
  by_contra c
  push Not at c
  refine h fun x y e => ?_
  have e' : b.1.2 x = some y := (c.1 x (by simp [e])).trans e
  rw [lk, ← Finset.min_singleton]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun a => ?_, fun a => by rw [a]; exact ⟨rfl, e'⟩⟩
  by_contra ne
  exact c.2 ⟨x', x, ne, by simp [a.2], a.2.trans e'.symm⟩

end QueryEngine
