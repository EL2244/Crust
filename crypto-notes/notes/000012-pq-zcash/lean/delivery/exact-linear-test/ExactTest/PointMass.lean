import ExactTest.HiddenMultiplier

/-! The counting step: given the view (β, h), the point up(μ) + ρ has small mass; the θ bound. -/
open Finset
open scoped Classical
namespace ExactLinearTest

section Theta
variable {p q k m : ℕ}

theorem sh_bound {B : ℚ} (v : Fin k → ℚ) (hv : ∀ i, |v i| ≤ B) (i : Fin k) :
    |sh (-1) v i| ≤ B := by
  cases k with
  | zero => exact hv i
  | succ n => cases i using Fin.cases <;> simp [sh, Fin.init, hv]

theorem shi_bound {B : ℚ} (j : ℕ) (v : Fin k → ℚ) (hv : ∀ i, |v i| ≤ B) (i : Fin k) :
    |(sh (-1))^[j] v i| ≤ B := by
  induction j generalizing v with
  | zero => exact hv i
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih _ (sh_bound v hv)

theorem Mv_bound {B C : ℚ} (g : Pair ℚ k) (h : Pair ℚ m) (h1 : ∀ i, |g.1 i| ≤ B)
    (h2 : ∀ i, |g.2 i| ≤ B) (c1 : ∀ j, |h.1 j| ≤ C) (c2 : ∀ j, |h.2 j| ≤ C) (i : Fin k) :
    |Mv g h i| ≤ (m + m) * (C * B) := by
  have s : ∀ (c : Fin m → ℚ) (v : Fin k → ℚ) (n : Fin m → ℕ), (∀ j, |c j| ≤ C) → (∀ i, |v i| ≤ B) →
      |∑ j, c j * (sh (-1))^[n j] v i| ≤ m * (C * B) := fun c v n hc hv => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * B) fun j _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (hc j) (shi_bound _ v hv i) (abs_nonneg _) ((abs_nonneg _).trans (hc j))
    · simp
  simp only [Mv, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have a := s h.1 g.1 (fun j => j) c1 h1
  have b := s h.2 g.2 (fun j => j + 1) c2 h2
  refine (abs_add_le _ _).trans ?_
  linarith

/-- h lies in the set H: integer coefficients in (-p/2, p/2). -/
def InH (p : ℕ) (h : Pair ℤ m) : Prop := (∀ j, 2 * |h.1 j| < p) ∧ ∀ j, 2 * |h.2 j| < p

/-- Reduction of integer coefficients into the ring A. -/
abbrev red (A : Type*) [CommRing A] {j : ℕ} (h : Pair ℤ j) : Pair A j := h.map (Int.castRingHom A)

/-- θ = 1 + k (p - 1) / 4. -/
def theta (p k : ℕ) : ℚ := 1 + k * (p - 1) / 4

/-- **The θ bound.** up(z) + [h' up(γ)] = up(μ) + θ' mod q, |θ'| ≤ θ, for μ = z + Φ_γ(h'). -/
theorem theta_bound [NeZero p] (hk : k = m + m) (z : Fin k → ZMod p) (γ : Pair (ZMod p) k)
    (h' : Pair ℤ m) (hH : InH p h') : ∃ θ' : Fin k → ℤ, ∀ i, |(θ' i : ℚ)| ≤ theta p k ∧
      ((up p q (z i) + Mv (γ.map (up p q)) h' i : ℤ) : ZMod q)
        = (up p q ((z + Mv γ (red (ZMod p) h')) i) : ZMod q) + (θ' i : ZMod q) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  suffices H : ∀ i, ∃ t : ℤ, |(t : ℚ)| ≤ theta p k ∧
      ((up p q (z i) + Mv (γ.map (up p q)) h' i : ℤ) : ZMod q)
        = (up p q ((z + Mv γ (red (ZMod p) h')) i) : ZMod q) + (t : ZMod q) by
    choose f hf using H; exact ⟨f, hf⟩
  intro i
  set μ := (z + Mv γ (red (ZMod p) h')) i with hμ
  let gv : Pair ℤ k := γ.map fun y => (y.val : ℤ)
  have hg : red (ZMod p) gv = γ := by ext j <;> simp [gv, Pair.map]
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ ((z i).val + Mv gv h' i) - (μ.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := Mv_map (Int.castRingHom (ZMod p)) gv h' i
    rw [show Pair.map _ gv = γ from hg] at this
    simp only [eq_intCast] at this
    simp [hμ, this]; rfl
  refine ⟨up p q (z i) + Mv (γ.map (up p q)) h' i - up p q μ - q * c, ?_, by simp⟩
  let δ : Pair ℚ k := γ.map fun y => (up p q y : ℚ) - (q : ℚ) * y.val / p
  have e1 : red ℚ (γ.map (up p q)) = ((q : ℚ) / p) • red ℚ gv + δ := by
    ext j <;> simp only [gv, δ, Pair.map, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, Function.comp_apply, eq_intCast, smul_eq_mul,
      Int.cast_natCast] <;> ring
  have e2 : ((Mv (γ.map (up p q)) h' i : ℤ) : ℚ)
      = (q : ℚ) / p * (Mv gv h' i : ℤ) + Mv δ (red ℚ h') i := by
    have a := Mv_map (Int.castRingHom ℚ) (γ.map (up p q)) h' i
    have b := Mv_map (Int.castRingHom ℚ) gv h' i
    simp only [eq_intCast] at a b
    rw [a, b, show Pair.map _ (γ.map (up p q)) = _ from e1, Mv_add_left, Mv_smul_left]; rfl
  have hC : ∀ x : ℤ, 2 * |x| < p → |(x : ℚ)| ≤ ((p : ℚ) - 1) / 2 := fun x hx => by
    have : ((2 * |x| + 1 : ℤ) : ℚ) ≤ ((p : ℤ) : ℚ) := by exact_mod_cast hx
    push_cast at this; linarith
  have b := Mv_bound (B := 1 / 2) δ (red ℚ h') (fun j => up_err _) (fun j => up_err _)
    (fun j => hC _ (hH.1 j)) (fun j => hC _ (hH.2 j)) i
  have hc' : (((z i).val : ℕ) : ℚ) + (Mv gv h' i : ℤ) - (μ.val : ℕ) = p * c := by exact_mod_cast hc
  have e3 : ((up p q (z i) + Mv (γ.map (up p q)) h' i - up p q μ - q * c : ℤ) : ℚ)
      = ((up p q (z i) : ℚ) - q * (z i).val / p) + Mv δ (red ℚ h') i
        - ((up p q μ : ℚ) - q * μ.val / p) := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_add, e2, Int.cast_mul, Int.cast_natCast]
    have : (q : ℚ) * c = q / p * (p * c) := by field_simp
    rw [this, ← hc']; ring
  have u1 := abs_le.mp (up_err (q := q) (z i))
  have u2 := abs_le.mp (up_err (q := q) μ)
  have u3 := abs_le.mp b
  have hk' : (k : ℚ) = m + m := by exact_mod_cast hk
  rw [e3, theta, hk', abs_le]
  constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2]

/-- For odd p every class mod p has a lift in H. -/
theorem red_surj [NeZero p] (hp : p % 2 = 1) (η : Pair (ZMod p) m) :
    ∃ h : Pair ℤ m, InH p h ∧ red (ZMod p) h = η := by
  have s : ∀ y : ZMod p, 2 * |y.valMinAbs| < p := fun y => by
    have := y.natAbs_valMinAbs_le
    rw [Int.abs_eq_natAbs]; omega
  exact ⟨η.map ZMod.valMinAbs, ⟨fun j => s _, fun j => s _⟩, by ext j <;> simp [Pair.map]⟩
end Theta

/-- The values ((w'_0, w'_(t-1)), w''), as coefficient vectors mod q. -/
abbrev Om (q k : ℕ) := Pair (ZMod q) k × (Fin k → ZMod q)

variable (p : ℕ) {q k : ℕ}
def gam (ω : Om q k) : Pair (ZMod p) k := ω.1.map (top p q)
def bet (ω : Om q k) : Pair ℤ k := ω.1.map (low p q)
def zed (ω : Om q k) : Fin k → ZMod p := top p q ∘ ω.2
def rho (ω : Om q k) : Fin k → ℤ := low p q ∘ ω.2
variable {p} {m : ℕ}

/-- The aimed-case identity on coefficients: w'' + [h' w'] = [h' β] + ρ + up(μ) + θ'. -/
theorem aimed_vec [NeZero p] (hk : k = m + m) (ω : Om q k) (h' : Pair ℤ m) (hH : InH p h') :
    ∃ θ' : Fin k → ℤ, ∀ i, |(θ' i : ℚ)| ≤ theta p k ∧
      ω.2 i + Mv ω.1 (red (ZMod q) h') i = ((Mv (bet p ω) h' i : ℤ) : ZMod q)
        + join p q ((zed p ω + Mv (gam p ω) (red (ZMod p) h')) i) (rho p ω i) + θ' i := by
  obtain ⟨θ', hθ⟩ := theta_bound (q := q) hk (zed p ω) (gam p ω) h' hH
  refine ⟨θ', fun i => ⟨(hθ i).1, ?_⟩⟩
  have e1 : ω.1 = red (ZMod q) ((gam p ω).map (up p q) + bet p ω) := by
    ext j
    · simpa [gam, bet, Pair.map, join] using (join_top_low (p := p) (ω.1.1 j)).symm
    · simpa [gam, bet, Pair.map, join] using (join_top_low (p := p) (ω.1.2 j)).symm
  have e2 : ω.2 i = (up p q (zed p ω i) : ZMod q) + (rho p ω i : ZMod q) :=
    (join_top_low (p := p) (ω.2 i)).symm
  have e3 := Mv_map (Int.castRingHom (ZMod q)) ((gam p ω).map (up p q) + bet p ω) h' i
  rw [show Pair.map _ _ = ω.1 from e1.symm, Mv_add_left] at e3
  have e4 := (hθ i).2
  simp only [eq_intCast, Pi.add_apply, Int.cast_add] at e3 e4
  rw [e2, join, Pi.add_apply]
  linear_combination e4 - e3

variable [Fact p.Prime]

/-- Addr does not output ⊥: the 3k values are inner and Φ_γ is invertible. -/
def Ok (p m : ℕ) [Fact p.Prime] (ω : Om q k) : Prop :=
  (∀ i, Inner p q (ω.1.1 i) ∧ Inner p q (ω.1.2 i) ∧ Inner p q (ω.2 i)) ∧ Reg m (gam p ω)

/-- Addr does not output ⊥ and publishes (β, h). -/
def View (β : Pair ℤ k) (h : Pair (ZMod p) m) (ω : Om q k) : Prop :=
  Ok p m ω ∧ bet p ω = β ∧ hOf m (gam p ω) (zed p ω) = h

/-- Vectors of k values in the inner range. -/
noncomputable def rngs (p q k : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => rng p q

variable [NeZero q]

theorem card_view (h5 : 5 * p < q) (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k) (b2 : β.2 ∈ rngs p q k)
    (h : Pair (ZMod p) m) (A : Finset (Pair (ZMod p) k)) (hA : A ⊆ regs p k m)
    (B : Finset (Fin k → ℤ)) (hB : B ⊆ rngs p q k) :
    #{ω : Om q k | (gam p ω ∈ A ∧ rho p ω ∈ B) ∧ View β h ω} = #A * #B := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have r : ∀ γ ∈ A, Reg m γ := fun γ h => by simpa [regs] using hA h
  have b3 : ∀ ρ ∈ B, ∀ i, ρ i ∈ rng p q := fun ρ h => Fintype.mem_piFinset.mp (hB h)
  rw [rngs, Fintype.mem_piFinset] at b1 b2
  let J : Pair (ZMod p) k × (Fin k → ℤ) → Om q k := fun x =>
    ((fun i => join p q (x.1.1 i) (β.1 i), fun i => join p q (x.1.2 i) (β.2 i)),
      fun i => join p q ((-Mv x.1 h) i) (x.2 i))
  have j1 : ∀ x, gam p (J x) = x.1 := fun x => by
    ext i
    · exact top_join hp h5 _ (b1 i)
    · exact top_join hp h5 _ (b2 i)
  have j2 : ∀ x, bet p (J x) = β := fun x => by
    ext i
    · exact low_join hp h5 _ (b1 i)
    · exact low_join hp h5 _ (b2 i)
  have j3 : ∀ x, x.2 ∈ B → zed p (J x) = -Mv x.1 h := fun x hx =>
    funext fun i => top_join hp h5 _ (b3 _ hx i)
  have j4 : ∀ x, x.2 ∈ B → rho p (J x) = x.2 := fun x hx =>
    funext fun i => low_join hp h5 _ (b3 _ hx i)
  rw [← card_product]
  refine card_nbij' (fun ω => (gam p ω, rho p ω)) J ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    simpa using hω.1
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe] at hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, View, Ok, j1, j2, j3 x hx.2,
      j4 x hx.2, hx.1, hx.2, r _ hx.1, and_true, (hOf_iff (r _ hx.1) _ h).mpr rfl, inner_iff]
    intro i
    refine ⟨?_, ?_, ?_⟩
    · exact (low_join hp h5 (x.1.1 i) (b1 i)).symm ▸ b1 i
    · exact (low_join hp h5 (x.1.2 i) (b2 i)).symm ▸ b2 i
    · exact (low_join hp h5 ((-Mv x.1 h) i) (b3 _ hx.2 i)).symm ▸ b3 _ hx.2 i
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    obtain ⟨-, ⟨-, hr⟩, rfl, hh⟩ := hω
    have hz := (hOf_iff hr _ _).mp hh
    ext i
    · exact join_top_low _
    · exact join_top_low _
    · simp only [J, ← hz]; exact join_top_low _
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe] at hx
    simp [j1, j4 x hx.2]

omit [NeZero q] in
theorem view_mem {β : Pair ℤ k} {h : Pair (ZMod p) m} {ω : Om q k} (v : View β h ω) :
    gam p ω ∈ regs p k m ∧ rho p ω ∈ rngs p q k ∧ β.1 ∈ rngs p q k ∧ β.2 ∈ rngs p q k := by
  obtain ⟨⟨a, b⟩, rfl, -⟩ := v
  simp only [regs, rngs, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  exact ⟨b, fun i => inner_iff.mp (a i).2.2, fun i => inner_iff.mp (a i).1,
    fun i => inner_iff.mp (a i).2.1⟩

/-- Every view (β in range, any h) has the same, positive, number of ω: so (β, h) is uniform. -/
theorem card_view_all (h5 : 5 * p < q) (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k)
    (b2 : β.2 ∈ rngs p q k) (h : Pair (ZMod p) m) :
    #{ω : Om q k | View β h ω} = #(regs p k m) * #(rng p q) ^ k := by
  have := card_view h5 β b1 b2 h _ subset_rfl _ subset_rfl
  rw [filter_congr fun ω _ => and_iff_right_of_imp fun v => ⟨(view_mem v).1, (view_mem v).2.1⟩] at this
  rw [this]; simp [rngs]

/-- Given the view (β, h): γ is uniform among invertible values, ρ is uniform on the inner range,
and they are independent. -/
theorem view_indep (h5 : 5 * p < q) (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k) (b2 : β.2 ∈ rngs p q k)
    (h : Pair (ZMod p) m) (A : Finset (Pair (ZMod p) k)) (hA : A ⊆ regs p k m)
    (B : Finset (Fin k → ℤ)) (hB : B ⊆ rngs p q k) :
    cond (fun ω : Om q k => gam p ω ∈ A ∧ rho p ω ∈ B) (View β h)
      = (#A / #(regs p k m)) * (#B / (#(rng p q) : ℚ) ^ k) := by
  rw [cond_eq, card_view h5 β b1 b2 h A hA B hB, card_view_all h5 β b1 b2 h, div_mul_div_comm]
  push_cast; rfl

/-- (q - 5p)^-k (p-1)/(p-2). -/
def mass (p q k : ℕ) : ℚ := 1 / ((q : ℚ) - 5 * p) ^ k * ((p - 1) / (p - 2))

/-- **The counting step.** Given the view (β, h), for any h' ≠ h and any point y (so for any
function of the view), up(Φ_γ(h' - h)) + ρ = y has probability at most (q - 5p)^-k (p-1)/(p-2). -/
theorem point_mass (P : Par p k m) (h5 : 5 * p < q) (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k)
    (b2 : β.2 ∈ rngs p q k) (h h' : Pair (ZMod p) m) (hne : h' ≠ h) (y : Fin k → ZMod q) :
    cond (fun ω : Om q k => (fun i => join p q (Mv (gam p ω) (h' - h) i) (rho p ω i)) = y)
      (View β h) ≤ mass p q k := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 := card_view h5 β b1 b2 h {γ ∈ regs p k m | Mv γ (h' - h) = top p q ∘ y}
    (filter_subset _ _) {ρ ∈ rngs p q k | ρ = low p q ∘ y} (filter_subset _ _)
  have h2 : #{γ ∈ regs p k m | Mv γ (h' - h) = top p q ∘ y} ≤ p ^ k := by
    rw [← card_Mv P _ (sub_ne_zero.mpr hne) (top p q ∘ y)]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have h3 : #{ρ ∈ rngs p q k | ρ = low p q ∘ y} ≤ 1 :=
    card_le_one.mpr fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have h4 : #{ω : Om q k | (fun i => join p q (Mv (gam p ω) (h' - h) i) (rho p ω i)) = y
      ∧ View β h ω} ≤ p ^ k * 1 := by
    refine le_trans (card_le_card fun ω hω => ?_) (h1.le.trans (Nat.mul_le_mul h2 h3))
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨rfl, v⟩ := hω
    have hr := Fintype.mem_piFinset.mp (view_mem v).2.1
    exact ⟨⟨⟨(view_mem v).1, funext fun i => (top_join hp h5 _ (hr i)).symm⟩, (view_mem v).2.1,
      funext fun i => (low_join hp h5 _ (hr i)).symm⟩, v⟩
  have h6 := ratio_le P (((Nat.cast_le (α := ℚ)).mpr h4).trans_eq (by simp))
  have h5' : (5 : ℚ) * p < q := by exact_mod_cast h5
  have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  have hL : (0 : ℚ) < #(rng p q) := by exact_mod_cast rng_pos hp h5
  have h7 : ((q : ℚ) - 5 * p) ^ k ≤ (p : ℚ) ^ k * (#(rng p q) : ℚ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (card_rng' hp h5).le k
  have h8 : (0 : ℚ) ≤ (p - 1) / (p - 2) := div_nonneg (by linarith) (by linarith)
  rw [cond_eq, card_view_all h5 β b1 b2 h, Nat.cast_mul, Nat.cast_pow, ← div_div]
  refine (div_le_div_of_nonneg_right h6 (by positivity)).trans ?_
  rw [mass, mul_div_right_comm, div_div]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (pow_pos (by linarith) k) h7) h8

end ExactLinearTest
