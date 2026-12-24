import LowerBounds.Leak.Statement
/-! # Products in `ℤ[X]/(X^256 + 1)`, with exponents modulo 512

A ring element is read as a function on `ZMod 512` that changes sign under a shift by 256. Then a product with a
monomial is a plain shift. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
variable {ℓ : ℕ}

/-- The exponent `k`, read modulo 512. -/
def ix (k : Fin 256) : ZMod 512 := (k.val : ZMod 512)
/-- The place of `X^k` among the 256 coefficients. -/
def place (k : ZMod 512) : Fin 256 := ⟨k.val % 256, Nat.mod_lt _ (by norm_num)⟩
/-- The coefficient of `X^k` in element `j` of `v`. -/
def coef (v : Vec ℓ ℤ) (j : Fin ℓ) (k : ZMod 512) : ℤ :=
  (if k.val < 256 then 1 else -1) * v (finProdFinEquiv (j, place k))

theorem ix_val (k : Fin 256) : (ix k).val = k.val := by
  rw [ix, ZMod.val_natCast]; have := k.2; omega

theorem val_sub_ix (k : ZMod 512) (e : Fin 256) : (k - ix e).val = (k.val + 512 - e.val) % 512 := by
  have h1 := ZMod.val_lt k
  have h2 := e.2
  have : k - ix e = ((k.val + 512 - e.val : ℕ) : ZMod 512) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ix]
    have : ((512 : ℕ) : ZMod 512) = 0 := by decide
    rw [this, add_zero]
  rw [this, ZMod.val_natCast]

theorem val_add_ix (k : ZMod 512) (e : Fin 256) : (k + ix e).val = (k.val + e.val) % 512 := by
  rw [ZMod.val_add, ix_val]

theorem coef_ix (v : Vec ℓ ℤ) (j : Fin ℓ) (k : Fin 256) : coef v j (ix k) = v (finProdFinEquiv (j, k)) := by
  have : place (ix k) = k := Fin.ext (by simp only [place, ix_val]; have := k.2; omega)
  simp [coef, this, ix_val]

theorem coef_at (v : Vec ℓ ℤ) (i : Fin (ℓ * 256)) : coef v i.divNat (ix i.modNat) = v i := by
  rw [coef_ix]; congr 1; exact finProdFinEquiv.apply_symm_apply i

theorem coef_add (v w : Vec ℓ ℤ) (j : Fin ℓ) (k : ZMod 512) : coef (v + w) j k = coef v j k + coef w j k := by
  simp [coef, mul_add]

theorem coef_sq (v : Vec ℓ ℤ) (j : Fin ℓ) (k : ZMod 512) : coef v j k ^ 2 = v (finProdFinEquiv (j, place k)) ^ 2 := by
  unfold coef; split_ifs <;> ring

theorem abs_le_size {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : |v i| ≤ size v := by
  have : (v i).natAbs ≤ size v := le_sup (f := fun i => (v i).natAbs) (mem_univ i)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem abs_coef_le (v : Vec ℓ ℤ) (j : Fin ℓ) (k : ZMod 512) : |coef v j k| ≤ size v := by
  have := abs_le_size v (finProdFinEquiv (j, place k))
  unfold coef; split_ifs <;> simpa using this

/-- Two exponents with the same place give the same coefficient up to the sign. -/
theorem coef_congr (v : Vec ℓ ℤ) (j : Fin ℓ) {k k' : ZMod 512} (h : k.val % 256 = k'.val % 256) :
    coef v j k = (if (k.val < 256 ↔ k'.val < 256) then 1 else -1) * coef v j k' := by
  have : place k = place k' := Fin.ext h
  unfold coef; rw [this]
  by_cases a : k.val < 256 <;> by_cases b : k'.val < 256 <;> simp [a, b]

theorem ringMul_eq (a : Poly) (v : Vec ℓ ℤ) (j : Fin ℓ) (k : Fin 256) :
    ringMul a v j k = ∑ e, a e * coef v j (ix k - ix e) := by
  unfold ringMul
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun e _ => ?_
  have hk := k.2
  have he := e.2
  have hv : (k - e).val = (256 - e.val + k.val) % 256 := Fin.val_sub k e
  have hs := val_sub_ix (ix k) e
  rw [ix_val] at hs
  have hp : place (ix k - ix e) = k - e := Fin.ext (by simp only [place, hs, hv]; omega)
  simp only [Equiv.subLeft_apply, sub_sub_cancel, coef, hp, hs, Fin.le_def, hv]
  by_cases h : e.val ≤ k.val
  · rw [if_pos (by omega), if_pos (by omega), one_mul]
  · rw [if_neg (by omega), if_neg (by omega)]; ring

theorem scale_eq (c : Poly) (v : Vec ℓ ℤ) (i : Fin (ℓ * 256)) :
    scale c v i = ∑ e, c e * coef v i.divNat (ix i.modNat - ix e) := by
  have : scale c v i = ringMul c v i.divNat i.modNat := by simp [scale]
  rw [this, ringMul_eq]

/-- The product `c v`, at any exponent. -/
theorem coef_scale (c : Poly) (v : Vec ℓ ℤ) (j : Fin ℓ) (k : ZMod 512) :
    coef (scale c v) j k = ∑ e, c e * coef v j (k - ix e) := by
  have h1 : (finProdFinEquiv (j, place k) : Fin (ℓ * 256)).divNat = j :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, place k))
  have h2 : (finProdFinEquiv (j, place k) : Fin (ℓ * 256)).modNat = place k :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, place k))
  rw [coef, scale_eq, h1, h2, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hk := ZMod.val_lt k
  have he := e.2
  have a := val_sub_ix k e
  have b := val_sub_ix (ix (place k)) e
  have hp : (place k).val = k.val % 256 := rfl
  rw [ix_val, hp] at b
  rw [coef_congr v j (k := k - ix e) (k' := ix (place k) - ix e) (by omega)]
  by_cases h : k.val < 256
  · rw [if_pos h, if_pos (by omega)]; ring
  · rw [if_neg h, if_neg (by omega)]; ring

/-- The product `c* v`. -/
theorem scale_conj (c : Poly) (v : Vec ℓ ℤ) (i : Fin (ℓ * 256)) :
    scale (conj c) v i = ∑ e, c e * coef v i.divNat (ix i.modNat + ix e) := by
  rw [scale_eq, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg]
  by_cases h : e = 0
  · subst h; simp [ix]
  · have he := e.2
    have hk := i.modNat.2
    have h0 : e.val ≠ 0 := fun h' => h (Fin.ext h')
    have hn : (-e).val = 256 - e.val := by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    have a := val_sub_ix (ix i.modNat) (-e)
    have b := val_add_ix (ix i.modNat) e
    rw [ix_val] at a b
    rw [hn] at a
    rw [if_neg h, coef_congr v _ (k := ix i.modNat - ix (-e)) (k' := ix i.modNat + ix e) (by rw [a, b]; omega), a, b,
      if_neg (by omega)]
    ring

/-- One look at coefficient `i` of the key, through place `e` of the challenge. -/
theorem look_eq (c : Poly) (y s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) (e : Fin 256) :
    coef (y + scale c s) i.divNat (ix i.modNat + ix e) = coef y i.divNat (ix i.modNat + ix e) + c e * s i +
      ∑ f ∈ univ.erase e, c f * coef s i.divNat (ix i.modNat + ix e - ix f) := by
  rw [coef_add, coef_scale, ← add_sum_erase _ _ (mem_univ e), add_sub_cancel_right, coef_at, add_assoc]

end LowerBounds.Leak
