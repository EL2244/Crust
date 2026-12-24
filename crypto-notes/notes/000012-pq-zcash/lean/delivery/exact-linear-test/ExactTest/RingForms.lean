import ExactTest.PassingSet

/-! The same statements in the rings R_q = Z_q[X]/(X^ν + 1), ν = k t, t = s + 1, and R_k/q. -/
open Finset Matrix
open scoped Classical
namespace ExactLinearTest

section Comp
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Fintype G] [Fintype V]

theorem card_comp (f : G →+ V) (hf : Function.Surjective f) (A : V → Prop) :
    #{g | A (f g)} * Fintype.card V = #{v | A v} * Fintype.card G := by
  rw [card_eq_sum_card_fiberwise (f := f) (s := {g | A (f g)}) (t := {v | A v})
    (fun g hg => by simpa using hg), sum_mul, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  rw [← card_fiber f hf v, filter_filter]
  congr 2
  exact filter_congr fun g _ => and_iff_right_of_imp fun e => by simpa [e] using hv

/-- Events read through a surjective homomorphism keep their conditional probabilities. -/
theorem cond_comp (f : G →+ V) (hf : Function.Surjective f) (A B : V → Prop) :
    cond (fun g => A (f g)) (fun g => B (f g)) = cond A B := by
  have h1 : (#{g | A (f g) ∧ B (f g)} : ℚ) * Fintype.card V = #{v | A v ∧ B v} * Fintype.card G := by
    have := card_comp f hf fun v => A v ∧ B v
    rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1; convert this
  have h2 : (#{g | B (f g)} : ℚ) * Fintype.card V = #{v | B v} * Fintype.card G := by
    exact_mod_cast card_comp f hf B
  have hV : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cond_eq, cond_eq, ← mul_div_mul_right _ _ hV, h1, h2, mul_div_mul_right _ _ hG]

theorem prob_comp (f : G →+ V) (hf : Function.Surjective f) (A : V → Prop) :
    prob (fun g => A (f g)) = prob A := by
  have h := cond_comp f hf A fun _ => True
  rw [cond_eq, cond_eq] at h
  rw [prob_eq, prob_eq]
  simpa using h
end Comp

section Coef
variable {A : Type*} [CommRing A] [Nontrivial A] {k m : ℕ}

/-- The coefficient vector of an element of A[Z]/(Z^k + 1). -/
noncomputable def coef (hk : 0 < k) : Rk A k ≃+ (Fin k → A) :=
  (AddEquiv.ofBijective (asmHom (AdjoinRoot.of _) (Zr A k) k) (vec_bij hk)).symm

theorem vec_coef (hk : 0 < k) (x : Rk A k) : vec k (coef hk x) = x := (coef hk).symm_apply_apply x
theorem coef_vec (hk : 0 < k) (v : Fin k → A) : coef hk (vec k v) = v := (coef hk).apply_symm_apply v

/-- h = h0(Z) + X h1(Z), an element of R. -/
noncomputable def hR (s k : ℕ) (h : Pair A m) : Rk A (k * (s + 1)) :=
  emb (s + 1) k (vec k h.1) + Zr A _ * emb (s + 1) k (vec k h.2)

/-- (w', y) ↦ the coefficients of ((w'_0, w'_(t-1)), [y]); w'' = [y], y = a0·s + e0. -/
noncomputable def om (s : ℕ) (hk : 0 < k) :
    Rk A (k * (s + 1)) × Rk A (k * (s + 1)) →+ Pair A k × (Fin k → A) :=
  AddMonoidHom.mk' (fun y => ((coef hk (parts s hk y.1 0), coef hk (parts s hk y.1 (Fin.last s))),
    coef hk (br s hk y.2))) fun a b => by simp

/-- For t ≥ 2 the three blocks take all values, so they are uniform and independent. -/
theorem om_surj (s : ℕ) (hs : 0 < s) (hk : 0 < k) : Function.Surjective (om (A := A) s hk) := by
  rintro ⟨⟨a, b⟩, c⟩
  have hl : Fin.last s ≠ 0 := fun h => hs.ne' (congrArg Fin.val h)
  refine ⟨((parts s hk).symm fun j => if j = 0 then vec k a else vec k b,
    (parts s hk).symm fun _ => vec k c), ?_⟩
  simp [om, br, hl, coef_vec]

theorem coef_br_mul (s : ℕ) (hk : 0 < k) (h : Pair A m) (w' y : Rk A (k * (s + 1))) :
    coef hk (br s hk (hR s k h * w')) = Mv (om s hk (w', y)).1 h := by
  rw [hR, br_mul, ← coef_vec hk (Mv _ h), vec_Mv]
  simp [om, vec_coef]
end Coef

variable {p q k m : ℕ} [Fact (1 < q)] {ι : Type*} [Fintype ι]

/-- The value x0 = Lf(v) - w'' - [h' w'] - [r·w] has coefficient vector xZero. -/
theorem coef_x0 (s : ℕ) (hk : 0 < k) (h' : Pair ℤ m) (w' y : Rk (ZMod q) (k * (s + 1)))
    (r w : ι → Rk (ZMod q) (k * (s + 1))) (Lv : Rk (ZMod q) k) :
    coef hk (Lv - br s hk y - br s hk (hR s k (red (ZMod q) h') * w') - br s hk (r ⬝ᵥ w))
      = xZero (coef hk (Lv - br s hk (r ⬝ᵥ w))) h' (om s hk (w', y)) := by
  rw [xZero, ← coef_br_mul s hk _ w' y]
  simp only [map_sub, om, AddMonoidHom.mk'_apply]; abel

/-- An integer vector as an element of R_k/q. -/
noncomputable def iv (q k : ℕ) (v : Fin k → ℤ) : Rk (ZMod q) k := vec k fun i => (v i : ZMod q)

/-- **Aimed-case identity.** With Lf(b) = w + f_b and Lf(v) = [r·Lf(b)] + [h' β] + f_v:
x0 = [r·f_b] + f_v - ρ - up(μ) - θ', |θ'| ≤ θ, μ = z + Φ_γ(h'). -/
theorem aimed_ring [NeZero p] (s : ℕ) (hk : 0 < k) (hkm : k = m + m) (h' : Pair ℤ m) (hH : InH p h')
    (w' y : Rk (ZMod q) (k * (s + 1))) (r w εb : ι → Rk (ZMod q) (k * (s + 1)))
    (Lv εv : Rk (ZMod q) k) (ω : Om q k) (hω : ω = om s hk (w', y))
    (hv : Lv = br s hk (r ⬝ᵥ (w + εb)) + iv q k (Mv (bet p ω) h') + εv) :
    ∃ θ' : Fin k → ℤ, (∀ i, |(θ' i : ℚ)| ≤ theta p k) ∧
      Lv - br s hk y - br s hk (hR s k (red (ZMod q) h') * w') - br s hk (r ⬝ᵥ w)
        = br s hk (r ⬝ᵥ εb) + εv - iv q k (rho p ω)
          - iv q k (up p q ∘ (zed p ω + Mv (gam p ω) (red (ZMod p) h'))) - iv q k θ' := by
  obtain ⟨θ', hθ⟩ := aimed_vec hkm ω h' hH
  refine ⟨θ', fun i => (hθ i).1, (coef hk).injective ?_⟩
  rw [coef_x0, ← hω, hv]
  funext i
  have := (hθ i).2
  simp only [xZero, iv, dotProduct_add, map_add, map_sub, coef_vec, Pi.add_apply, Pi.sub_apply,
    Function.comp_apply, join] at this ⊢
  linear_combination -this

/-- R_q is finite (instance for the theorems below). -/
@[reducible] noncomputable def finRk {n : ℕ} (hn : 0 < n) : Fintype (Rk (ZMod q) n) :=
  Fintype.ofBijective _ (vec_bij hn)

theorem card_Rk {n : ℕ} (hn : 0 < n) [Fintype (Rk (ZMod q) n)] :
    Fintype.card (Rk (ZMod q) n) = q ^ n := by
  rw [← Fintype.card_of_bijective (vec_bij hn)]; simp [ZMod.card]

/-- **Issued label, in the ring.** w' and y uniform in R_q; w fixed; given that Addr gives an
address, ANY function of (β, h) names (h', r, Lf(v), cube); then h' ∈ H, h' ≠ h and x0 passes with
probability at most N (q - 5p)^-k (p-1)/(p-2). -/
theorem issued_label_ring [Fact p.Prime] (P : Par p k m) (h5 : 5 * p < q) (s : ℕ) (hs : 0 < s)
    [Fintype (Rk (ZMod q) (k * (s + 1)))] (side R : ℝ) (N : ℕ)
    (hN : ∀ c0 : Fin k → ℝ, (pts (CubeBall c0 (side + 2 * theta p k) R)).ncard ≤ N)
    (w : ι → Rk (ZMod q) (k * (s + 1)))
    (adv : Pair ℤ k × Pair (ZMod p) m →
      Pair ℤ m × (ι → Rk (ZMod q) (k * (s + 1))) × Rk (ZMod q) k × (Fin k → ℝ)) :
    cond (fun y : Rk (ZMod q) (k * (s + 1)) × Rk (ZMod q) (k * (s + 1)) =>
        ∃ ω h h' r Lv c0, ω = om s P.k_pos y ∧ h = hOf m (gam p ω) (zed p ω) ∧
          (h', r, Lv, c0) = adv (bet p ω, h) ∧ InH p h' ∧ red (ZMod p) h' ≠ h ∧
          Passes (CubeBall c0 side R) (coef P.k_pos (Lv - br s P.k_pos y.2
            - br s P.k_pos (hR s k (red (ZMod q) h') * y.1) - br s P.k_pos (r ⬝ᵥ w))))
      (fun y => Ok p m (om s P.k_pos y)) ≤ N * mass p q k := by
  refine le_trans (le_of_eq ?_) (issued_label_adv P h5 side R N hN fun v =>
    ((adv v).1, coef P.k_pos ((adv v).2.2.1 - br s P.k_pos ((adv v).2.1 ⬝ᵥ w)), (adv v).2.2.2))
  rw [← cond_comp (om (A := ZMod q) s P.k_pos) (om_surj (A := ZMod q) s hs P.k_pos)]
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨_, _, h', r, Lv, c0, rfl, rfl, e, a, b, c⟩
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [← e]; rw [coef_x0] at c
    exact ⟨a, b, c⟩
  · rintro ⟨_, _, rfl, rfl, a, b, c⟩
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, a, b, by rw [coef_x0]; exact c⟩

/-- **Label not issued, in the ring.** w'' = [b + rest] with b uniform in R_q (the value itself, or
b*) and all else fixed. -/
theorem unissued_label_ring (P : Par p k m) (h5 : 5 * p < q) (s : ℕ)
    [Fintype (Rk (ZMod q) (k * (s + 1)))] (h' : Pair ℤ m) (w' rest : Rk (ZMod q) (k * (s + 1)))
    (r w : ι → Rk (ZMod q) (k * (s + 1))) (Lv : Rk (ZMod q) k) (c0 : Fin k → ℝ) (side R : ℝ) :
    prob (fun b => Passes (CubeBall c0 side R) (coef P.k_pos (Lv - br s P.k_pos (b + rest)
        - br s P.k_pos (hR s k (red (ZMod q) h') * w') - br s P.k_pos (r ⬝ᵥ w))))
      ≤ (pts (CubeBall c0 (side + 2 * theta p k) R)).ncard * mass p q k := by
  refine le_trans (le_of_eq ?_) (unissued_label P h5 (coef P.k_pos (Lv - br s P.k_pos (r ⬝ᵥ w)
    - br s P.k_pos rest)) h' (om s P.k_pos (w', 0)).1 c0 side R)
  rw [← prob_comp ((coef (A := ZMod q) P.k_pos).toAddMonoidHom.comp (br s P.k_pos))
    fun v => ⟨(parts s P.k_pos).symm fun _ => vec k v, by simp [br, coef_vec]⟩]
  congr 1; funext b; congr 1
  rw [xZero, ← coef_br_mul s P.k_pos _ w' 0]
  simp only [map_sub, map_add, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe]
  abel

end ExactLinearTest
