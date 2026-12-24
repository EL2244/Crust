import PublicOffset

/-! A small instance of unlink_public_offset, with uniform nonces over a field of Q elements:
a uniform randomizer hides the key up to 2 sqrt(3/Q) + 3/Q, and without a randomizer a test wins outright. -/
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking.Small

/-- if g and h together determine x, a fiber of g has at most |Z'| points -/
theorem colp_const {X Z Z' : Type*} [Fintype X] [Fintype Z'] [DecidableEq Z] (g : X → Z) (h : X → Z') (κ : ℝ)
    (inj : ∀ x y, g x = g y → h x = h y → x = y) :
    colp g (fun _ => κ) ≤ κ ^ 2 * (Fintype.card X * Fintype.card Z') := by
  have : ∀ x, ∑ x', κ * κ * ind (g x) (g x') ≤ κ ^ 2 * Fintype.card Z' := fun x => by
    have c : (univ.filter fun x' => g x = g x').card ≤ (univ : Finset Z').card :=
      card_le_card_of_injOn h (by simp) fun y hy z hz e => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy hz
        exact inj y z (hy.symm.trans hz) e
    rw [← mul_sum, ← sq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa [ind] using c
  refine (sum_le_sum fun x _ => this x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

abbrev V := Unit → F
abbrev M := (V F × V F) × (V F × V F)
abbrev Y := V F × V F
abbrev K := Matrix Unit Unit F × Matrix Unit Unit F

def f (k : K F) : M F →ₗ[ℤ] Y F :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun x => (k.1 *ᵥ x.1.1 + x.1.2, k.2 *ᵥ x.2.1 + x.2.2))
    fun x y => by ext <;> simp [mulVec_add] <;> ring)

/-- challenges ±1, no rounding, every point on the grid, uniform nonces, randomizer of law ρ -/
noncomputable def S (ρ : M F → ℝ) : Setup ℤ (M F) (Y F) (Y F) Unit Bool :=
  ⟨fun c => if c then 1 else -1, id, univ, unif (M F), ρ, 1⟩

variable {F}

theorem delta_zero (ρ : M F → ℝ) (b : Y F) (s : M F) : ((S F ρ).at b 1).δ s = 0 := by
  simp [Setup.δ, delta, Setup.src, Setup.tgt, Setup.at, S, unif]

theorem ok (s : M F) : ((S F (unif _)).at 0 1).OK s :=
  ⟨unif_isLaw, unif_isLaw.nonneg, by rw [show ((S F (unif _)).at 0 1).ρ = unif _ from rfl, unif_isLaw.sum]; exact one_pos,
    one_pos, (univ_nonempty).map, by rw [delta_zero]; exact one_pos⟩

theorem hides (s s' : M F) (φ : K F → Y F → Y F → Bool → M F → (Y F × Unit → Bool) → ℝ)
    (hφ : ∀ k b x y z w, |φ k b x y z w| ≤ 1 / 2) :
    ∑ k, μ2 F F Unit Unit k * ∑ b, unif (Y F) b *
      |((S F (unif _)).at b 1).realA (f F k) s (fun _ _ => ()) (φ k b)
        - ((S F (unif _)).at b 1).realA (f F k) s' (fun _ _ => ()) (φ k b)|
      ≤ 2 * Real.sqrt (3 / Fintype.card F) + 3 / Fintype.card F := by
  set Q : ℝ := (Fintype.card F : ℝ) with hQ
  have Q1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  have cV : (Fintype.card (V F) : ℝ) = Q := by simp [hQ]
  have cY : (Fintype.card (Y F) : ℝ) = Q ^ 2 := by simp [hQ, sq]
  have cM : (Fintype.card (M F) : ℝ) = Q ^ 4 := by simp [hQ]; ring
  have J : ∀ z, (S F (unif _)).joint z = 1 / (2 * Q ^ 8) := fun z => by
    simp only [Setup.joint, S, unif, cM, Fintype.card_bool]; field_simp; norm_num
  refine (unlink_public_offset (S F (unif _)) s s' 1 1 (ok s) (ok s') Prod.fst Prod.snd (f F) (fun _ _ => rfl)
    (S F (unif _)).joint (fun z => by rw [J]; positivity) (fun _ => le_rfl) (fun _ _ _ _ => ()) φ hφ).trans ?_
  have c0 := colp_const (fun x : M F => (x.1, x.2)) (fun _ => ()) (1 / (2 * Q ^ 8)) fun x y h _ => h
  have c1 := colp_const (Prod.fst : M F → _) Prod.snd (1 / (2 * Q ^ 8)) fun x y => Prod.ext
  have c2 := colp_const (Prod.snd : M F → _) Prod.fst (1 / (2 * Q ^ 8)) fun x y h h' => Prod.ext h' h
  have c3 : ∀ k, colp (fun y => (S F (unif _)).hi (f F k y)) (S F (unif _)).D ≤ (1 / Q) ^ 2 := fun k => by
    refine (colp_const (fun y => f F k y) (fun y => (y.1.1, y.2.1)) (1 / Fintype.card (M F)) fun y z h e => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [e1] at h1; rw [e2] at h2
      exact Prod.ext (Prod.ext e1 (add_left_cancel h1)) (Prod.ext e2 (add_left_cancel h2))
    · rw [cM, cY]; field_simp
  have e1 : (S F (unif _)).epsU' Prod.fst Prod.snd (S F (unif _)).joint ≤ Real.sqrt (3 / Q) := by
    rw [Setup.epsU', show (S F (unif _)).ρ = unif _ from rfl, unif_isLaw.sum]
    simp only [J, sub_self, sum_const_zero, mul_zero, add_zero, div_one, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod (α := Bool), Nat.cast_mul, cM, cV, Fintype.card_bool]
    rw [cM, Fintype.card_unit] at c0
    rw [cM, cY] at c1 c2
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℕ) * Q ^ 4 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left c0 (by positivity)) (mul_le_mul_of_nonneg_left c1 (by positivity)))
      (mul_le_mul_of_nonneg_left c2 (by positivity))) (sq_nonneg _)).trans ?_)
    push_cast; field_simp; nlinarith
  have e2 : Real.sqrt (Fintype.card Unit * ∑ k, μ2 F F Unit Unit k *
      colp (fun y => (S F (unif _)).hi (f F k y)) (S F (unif _)).D) ≤ 1 / Q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (c3 k) (μ2_isLaw.nonneg k)).trans ?_
    rw [← sum_mul, μ2_isLaw.sum, one_mul]
  simp only [delta_zero, Fintype.card_bool]
  have : 3 / Q = 3 * (1 / Q) := by ring
  push_cast
  linarith

/-- With the randomizer fixed at 0, the run shows the key itself. -/
theorem unshifted (k : K F) (b : Y F) (s : M F) (g : Y F → ℝ) :
    ((S F (Pi.single 0 1)).at b 1).realA (f F k) s (fun _ _ => ()) (fun rk _ _ _ => g rk) = g (f F k s) := by
  have T : ∀ y, y ∈ ((S F (Pi.single 0 1)).at b 1).T := fun y => by simp [Setup.at, shiftT, S]
  have a : ∀ y c, ((S F (Pi.single 0 1)).at b 1).acc s y c = 1 := fun y c => by
    simp [Setup.acc, Setup.at, S, unif]
  have D : ∑ y, ((S F (Pi.single 0 1)).at b 1).D y = 1 := unif_isLaw.sum
  have r : ∀ x, ((S F (Pi.single 0 1)).at b 1).rand (f F k) (f F k s) x = (Pi.single 0 1 : M F → ℝ) x := fun x => by
    simp only [Setup.rand, T, ite_true]
    simp [Setup.at, S]
  simp only [Setup.realA, pH, a, mul_one, D, div_one, ← sum_mul, one_mul, unif_isLaw.sum, r]
  rw [sum_eq_single 0 (fun x _ hx => by simp [hx]) (by simp)]; simp

/-- So a test with values ±1/2 tells two keys with different images apart with advantage 1. -/
theorem links (k : K F) (b : Y F) (s s' : M F) (h : f F k s ≠ f F k s') :
    ((S F (Pi.single 0 1)).at b 1).realA (f F k) s (fun _ _ => ())
        (fun rk _ _ _ => if rk = f F k s then 1 / 2 else -1 / 2)
      - ((S F (Pi.single 0 1)).at b 1).realA (f F k) s' (fun _ _ => ())
        (fun rk _ _ _ => if rk = f F k s then 1 / 2 else -1 / 2) = 1 := by
  rw [unshifted, unshifted, if_pos rfl, if_neg h.symm]; norm_num

open Classical in
/-- A toy scheme over F × F with the matrix k, no rounding and the discrete norm. -/
noncomputable def par (k : K F) (Hrk : Y F → Bool) : Shift.Params ℤ (Y F) (Y F) (Y F) (Y F) Bool Bool where
  A := (f F k).comp ((LinearMap.inl ℤ _ _).prodMap (LinearMap.inl ℤ _ _))
  pi := LinearMap.id
  ctr := id
  pi_ctr _ := rfl
  hi := id
  rep := id
  H _ _ _ := 1
  Hrk := Hrk
  N := 1
  B := 1
  T := Set.univ

/-- It meets the hypotheses of published_eq with challenges ±1 and uniform nonces and randomizers, and its map f has the
form that unlink_public_offset asks for. -/
theorem par_published (Hrk : Y F → Bool) (b : Y F) :
    ∃ (S : Setup ℤ (Y F × Y F) (Y F) (Y F) (Bool × Bool) Bool) (g : K F → Y F × Y F →ₗ[ℤ] Y F),
      (S.ι true = 1 ∧ S.ι false = -1 ∧ S.D = unif _ ∧ S.ρ = unif _) ∧ (∀ s, (S.at 0 1).OK s) ∧
      ∀ k, (S.at b 1).hi = (par k Hrk).hi ∧ (∀ x, g k x = (par k Hrk).f x) ∧
        ∀ x, g k x = (k.1 *ᵥ x.1.1 + x.2.1, k.2 *ᵥ x.1.2 + x.2.2) :=
  ⟨⟨fun c => if c then 1 else -1, id, univ, unif _, unif _, 1⟩, fun k => (par k Hrk).A.coprod LinearMap.id,
    ⟨rfl, rfl, rfl, rfl⟩, fun s => have o := ok (F := F) s; ⟨o.1, o.2, o.3, o.4, o.5, o.6⟩, fun k => ⟨rfl, fun _ => rfl, fun x => by simp [par, f, Prod.ext_iff]⟩⟩

end ListRejectionSig.ListSignerMasking.Small

#print axioms ListRejectionSig.ListSignerMasking.Small.hides
#print axioms ListRejectionSig.ListSignerMasking.Small.links
#print axioms ListRejectionSig.ListSignerMasking.Small.par_published
