import GyreHelped.Proof.AheadMove
import GyreHelped.Proof.AheadBits
import GyreHelped.Proof.AheadLaw
/-! # Ahead: the shift of the hidden values

For a shift `δ` of the index of the hidden values (in `ℤ/q` for `ξ`, in the digits of `m` and `m'`, and in `ℤ/16` for `u`), this
file moves the coins of a lane that is not void so that its hidden values move by `δ` and every opened value stays: the
kept candidates for `ξ` take the bits of the new `ξ`, the kept candidates for `R` take the bits of `R + x' - x` so that
`D = x - R` stays, the bits and trits of `u`, `m` and `m'` take their new digits, and the coins of the range tests and the
character tests take the factors that keep their opened values. The move with `-δ` undoes it. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

/-- The digits of `m + 292` from digits in `ℤ/3`. -/
def mIdxZ (d0 d1 : ZMod 3) (v : Fin 6 → Bool) : Fin 576 := mIdx d0 d1 v
theorem mIdxZ_val (d0 d1 : ZMod 3) (v : Fin 6 → Bool) : (mIdxZ d0 d1 v : ℕ) = d0.val + 3 * d1.val + 9 * value v :=
  mIdx_val d0 d1 v
/-- The digits of an index of `m`, in `ℤ/3`. -/
def mDigitsZ (i : Fin 576) : ZMod 3 × ZMod 3 × (Fin 6 → Bool) := mDigits i
theorem mIdxZ_mDigitsZ (i : Fin 576) : mIdxZ (mDigitsZ i).1 (mDigitsZ i).2.1 (mDigitsZ i).2.2 = i := mIdx_mDigits i
theorem mDigitsZ_mIdxZ (d0 d1 : ZMod 3) (v : Fin 6 → Bool) : mDigitsZ (mIdxZ d0 d1 v) = (d0, d1, v) := mDigits_mIdx d0 d1 v
/-- The digits of `m' + 9` from digits in `ℤ/3`. -/
def jIdxZ (d0 d1 : ZMod 3) (b : Bool) : Fin 18 := jIdx d0 d1 b
theorem jIdxZ_val (d0 d1 : ZMod 3) (b : Bool) :
    (jIdxZ d0 d1 b : ℕ) = d0.val + 3 * d1.val + 9 * (if b then 1 else 0) := jIdx_val d0 d1 b
/-- The digits of an index of `m'`, in `ℤ/3`. -/
def jDigitsZ (j : Fin 18) : ZMod 3 × ZMod 3 × Bool := jDigits j
theorem jIdxZ_jDigitsZ (j : Fin 18) : jIdxZ (jDigitsZ j).1 (jDigitsZ j).2.1 (jDigitsZ j).2.2 = j := jIdx_jDigits j
theorem jDigitsZ_jIdxZ (d0 d1 : ZMod 3) (b : Bool) : jDigitsZ (jIdxZ d0 d1 b) = (d0, d1, b) := jDigits_jIdx d0 d1 b

/-- The index of the hidden values in maskKey's box. -/
abbrev Idx := Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16)

/-- `x = scaled A ξ (A m - m') u` from the hidden values. -/
def xOf (A : Mat) (h : Hid) : Vec 6 Fq := scaled A h.1 (image A h.2.1) h.2.2

section Shift
variable (ρ : Roots) (ω : Fq) (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq)

/-- The index of a lane's hidden values. -/
def hIdx (z : Draw) (f : Fin (5 * 256) → Fin 1292) : Idx :=
  (xiOf ρ z f,
   fun i => mIdxZ (tritDigit ρ ω z (.m i 0)) (tritDigit ρ ω z (.m i 1)) (fun b => bitOf ρ z (.m i b)),
   fun k => Fin.rev (jIdxZ (tritDigit ρ ω z (.m' k 0)) (tritDigit ρ ω z (.m' k 1)) (bitOf ρ z (.m' k))),
   uOf ρ z)

theorem hidden_eq (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) :
    (outSome ρ ω A forms z f g).2.1 = hidEmb (hIdx ρ ω z f) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun k => ?_)) rfl)
  · show mOf ρ ω z i = -292 + ((mIdxZ (tritDigit ρ ω z (.m i 0)) (tritDigit ρ ω z (.m i 1)) (fun b => bitOf ρ z (.m i b)) : ℕ) : ℤ)
    rw [mOf, tritOf_eq, tritOf_eq, mIdxZ_val]
    push_cast; ring
  · show -m'Of ρ ω z k = -8 + ((Fin.rev (jIdxZ (tritDigit ρ ω z (.m' k 0)) (tritDigit ρ ω z (.m' k 1)) (bitOf ρ z (.m' k))) : ℕ) : ℤ)
    have hj := (jIdxZ (tritDigit ρ ω z (.m' k 0)) (tritDigit ρ ω z (.m' k 1)) (bitOf ρ z (.m' k))).isLt
    rw [m'Of, tritOf_eq, tritOf_eq, Fin.val_rev, Nat.cast_sub (by omega), jIdxZ_val]
    push_cast
    ring

theorem dOf_eq (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) :
    dOf ρ ω A z f g = xOf A (hidEmb (hIdx ρ ω z f)) - rOf ρ z g := by
  rw [← hidden_eq ρ ω A (fun _ _ _ _ => 0) z f g]; rfl

end Shift

/-! ## The targets of a shift -/

section Targets
variable (ρ : Roots) (ω : Fq) (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (δ : Idx)

/-- The new index of the hidden values. -/
def idxNew (z : Draw) (f : Fin (5 * 256) → Fin 1292) : Idx := hIdx ρ ω z f + δ
/-- The new `R`, which keeps `D = x - R`. -/
def rNew (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Vec 6 Fq :=
  rOf ρ z g + xOf A (hidEmb (idxNew ρ ω δ z f)) - xOf A (hidEmb (hIdx ρ ω z f))
/-- The new bits of the candidates for `ξ`: the kept ones carry the new `ξ`. -/
def nbx (z : Draw) (f : Fin (5 * 256) → Fin 1292) (c : Fin 1292) : Fin 23 → Bool :=
  if h : ∃ i, f i = c then bitsTo23 ((idxNew ρ ω δ z f).1 h.choose) else bxOf ρ z c
/-- The new bits of the candidates for `R`: the kept ones carry the new `R`. -/
def nbr (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (c : Fin 1550) : Fin 23 → Bool :=
  if h : ∃ k, g k = c then bitsTo23 (rNew ρ ω A δ z f g h.choose) else brOf ρ z c
/-- The new bits of `u`. -/
def nub (z : Draw) (f : Fin (5 * 256) → Fin 1292) (k : Fin (6 * 256)) : Fin 4 → Bool :=
  uBits ((idxNew ρ ω δ z f).2.2.2 k)
/-- The new digits of `m`. -/
def nmd (z : Draw) (f : Fin (5 * 256) → Fin 1292) (i : Fin (5 * 256)) : ZMod 3 × ZMod 3 × (Fin 6 → Bool) :=
  mDigitsZ ((idxNew ρ ω δ z f).2.1 i)
/-- The new digits of `m'`. -/
def njd (z : Draw) (f : Fin (5 * 256) → Fin 1292) (k : Fin (6 * 256)) : ZMod 3 × ZMod 3 × Bool :=
  jDigitsZ (Fin.rev ((idxNew ρ ω δ z f).2.2.1 k))
/-- The form of a character test before the shift. -/
def phiOld (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (k : Fin (6 * 256)) (j : Fin 3) : Fq :=
  forms (brOf ρ z (g k)) (ubOf ρ z k) (dOf ρ ω A z f g k) j
/-- The form of a character test after the shift. -/
def phiNew (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (k : Fin (6 * 256)) (j : Fin 3) : Fq :=
  forms (nbr ρ ω A δ z f g (g k)) (nub ρ ω δ z f k) (dOf ρ ω A z f g k) j
/-- The new bit at each place. -/
def bitT (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : BitPlace → Bool
  | .xi c b => nbx ρ ω δ z f c b
  | .r c b => nbr ρ ω A δ z f g c b
  | .u k b => nub ρ ω δ z f k b
  | .m i b => (nmd ρ ω δ z f i).2.2 b
  | .m' k => (njd ρ ω δ z f k).2.2
  | .test k j => newBit (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j) (bitOf ρ z (.test k j))
/-- The new trit digit at each place. -/
def trT (z : Draw) (f : Fin (5 * 256) → Fin 1292) : TritPlace → ZMod 3
  | .m i j => if j = 0 then (nmd ρ ω δ z f i).1 else (nmd ρ ω δ z f i).2.1
  | .m' k j => if j = 0 then (njd ρ ω δ z f k).1 else (njd ρ ω δ z f k).2.1
/-- The moved draws. -/
def moved (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Draw :=
  moveDraw ρ ω (bitT ρ ω A forms δ z f g) (trT ρ ω δ z f)
    (fun c => rt (RangeTest.factor (bxOf ρ z c)) * (rt (RangeTest.factor (nbx ρ ω δ z f c)))⁻¹)
    (fun c => rt (RangeTest.factor (brOf ρ z c)) * (rt (RangeTest.factor (nbr ρ ω A δ z f g c)))⁻¹)
    (fun k j => newCoin (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j) (bitOf ρ z (.test k j))) z

end Targets

/-! ## What the moved draws give -/

section Moved
variable {ρ : Roots} {ω : Fq} (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (δ : Idx)

theorem pwOf_moved (h3 : ω ^ 3 = 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) :
    pwOf (moved ρ ω A forms δ z f g) = pwOf z := pwOf_moveDraw h3 _ _ _ _ _ z

theorem bitOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) (p : BitPlace) :
    bitOf ρ (moved ρ ω A forms δ z f g) p = bitT ρ ω A forms δ z f g p := bitOf_moveDraw hρ h3 _ _ _ _ _ z p

theorem tritDigit_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) (p : TritPlace) :
    tritDigit ρ ω (moved ρ ω A forms δ z f g) p = trT ρ ω δ z f p := tritDigit_moveDraw hρ h3 h1 _ _ _ _ _ z p

theorem nbx_kept {z : Draw} {f : Fin (5 * 256) → Fin 1292} (hinj : Injective f) (i : Fin (5 * 256)) :
    nbx ρ ω δ z f (f i) = bitsTo23 ((idxNew ρ ω δ z f).1 i) := by
  have h : ∃ i', f i' = f i := ⟨i, rfl⟩
  rw [nbx, dif_pos h, hinj h.choose_spec]

theorem nbx_other {z : Draw} {f : Fin (5 * 256) → Fin 1292} {c : Fin 1292} (hc : ¬ ∃ i, f i = c) :
    nbx ρ ω δ z f c = bxOf ρ z c := by rw [nbx, dif_neg hc]

theorem nbr_kept {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550} (hinj : Injective g)
    (k : Fin (6 * 256)) : nbr ρ ω A δ z f g (g k) = bitsTo23 (rNew ρ ω A δ z f g k) := by
  have h : ∃ k', g k' = g k := ⟨k, rfl⟩
  rw [nbr, dif_pos h, hinj h.choose_spec]

theorem nbr_other {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550} {c : Fin 1550}
    (hc : ¬ ∃ k, g k = c) : nbr ρ ω A δ z f g c = brOf ρ z c := by rw [nbr, dif_neg hc]

end Moved

section Moved2
variable {ρ : Roots} {ω : Fq} (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (δ : Idx)
  {pickX : Pick 1292 (5 * 256)} {pickR : Pick 1550 (6 * 256)}

theorem bxOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) (c : Fin 1292) : bxOf ρ (moved ρ ω A forms δ z f g) c = nbx ρ ω δ z f c :=
  funext fun b => bitOf_moved A forms δ hρ h3 z f g (.xi c b)

theorem brOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) (c : Fin 1550) : brOf ρ (moved ρ ω A forms δ z f g) c = nbr ρ ω A δ z f g c :=
  funext fun b => bitOf_moved A forms δ hρ h3 z f g (.r c b)

theorem ubOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (z : Draw) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) (k : Fin (6 * 256)) : ubOf ρ (moved ρ ω A forms δ z f g) k = nub ρ ω δ z f k :=
  funext fun b => bitOf_moved A forms δ hρ h3 z f g (.u k b)

theorem vxOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (hXg : pickX.Good) {z : Draw} {f : Fin (5 * 256) → Fin 1292}
    (hf : pickX (vxOf ρ z) = some f) (g : Fin (6 * 256) → Fin 1550) :
    vxOf ρ (moved ρ ω A forms δ z f g) = vxOf ρ z := by
  funext c
  unfold vxOf
  rw [bxOf_moved A forms δ hρ h3]
  by_cases hc : ∃ i, f i = c
  · obtain ⟨i, rfl⟩ := hc
    rw [nbx_kept δ (hXg _ f hf).1 i]
    have := (hXg _ f hf).2 i
    unfold vxOf at this
    rw [this, decide_eq_true_iff]
    exact value_bitsTo23_lt _
  · rw [nbx_other δ hc]

theorem vrOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (hRg : pickR.Good) {z : Draw} (f : Fin (5 * 256) → Fin 1292)
    {g : Fin (6 * 256) → Fin 1550} (hg : pickR (vrOf ρ z) = some g) :
    vrOf ρ (moved ρ ω A forms δ z f g) = vrOf ρ z := by
  funext c
  unfold vrOf
  rw [brOf_moved A forms δ hρ h3]
  by_cases hc : ∃ k, g k = c
  · obtain ⟨k, rfl⟩ := hc
    rw [nbr_kept A δ (hRg _ g hg).1 k]
    have := (hRg _ g hg).2 k
    unfold vrOf at this
    rw [this, decide_eq_true_iff]
    exact value_bitsTo23_lt _
  · rw [nbr_other A δ hc]

theorem hIdx_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) {z : Draw}
    {f : Fin (5 * 256) → Fin 1292} (hf : pickX (vxOf ρ z) = some f) (g : Fin (6 * 256) → Fin 1550) :
    hIdx ρ ω (moved ρ ω A forms δ z f g) f = idxNew ρ ω δ z f := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)))
  · show (value (bxOf ρ (moved ρ ω A forms δ z f g) (f i)) : Fq) = _
    rw [bxOf_moved A forms δ hρ h3, nbx_kept δ (hXg _ f hf).1 i, cast_value_bitsTo23]
  · show mIdxZ (tritDigit ρ ω (moved ρ ω A forms δ z f g) (.m i 0)) (tritDigit ρ ω (moved ρ ω A forms δ z f g) (.m i 1))
      (fun b => bitOf ρ (moved ρ ω A forms δ z f g) (.m i b)) = _
    simp only [tritDigit_moved A forms δ hρ h3 h1, bitOf_moved A forms δ hρ h3]
    exact mIdxZ_mDigitsZ _
  · show Fin.rev (jIdxZ (tritDigit ρ ω (moved ρ ω A forms δ z f g) (.m' k 0))
      (tritDigit ρ ω (moved ρ ω A forms δ z f g) (.m' k 1)) (bitOf ρ (moved ρ ω A forms δ z f g) (.m' k))) = _
    simp only [tritDigit_moved A forms δ hρ h3 h1, bitOf_moved A forms δ hρ h3]
    show Fin.rev (jIdxZ (njd ρ ω δ z f k).1 (njd ρ ω δ z f k).2.1 (njd ρ ω δ z f k).2.2) = _
    unfold njd
    rw [jIdxZ_jDigitsZ, Fin.rev_rev]
  · show ((value (ubOf ρ (moved ρ ω A forms δ z f g) k) : ℕ) : ZMod 16) = _
    rw [ubOf_moved A forms δ hρ h3]
    exact cast_value_uBits _

theorem rOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (hRg : pickR.Good) {z : Draw} (f : Fin (5 * 256) → Fin 1292)
    {g : Fin (6 * 256) → Fin 1550} (hg : pickR (vrOf ρ z) = some g) :
    rOf ρ (moved ρ ω A forms δ z f g) g = rNew ρ ω A δ z f g := by
  funext k
  show (value (brOf ρ (moved ρ ω A forms δ z f g) (g k)) : Fq) = _
  rw [brOf_moved A forms δ hρ h3, nbr_kept A δ (hRg _ g hg).1 k, cast_value_bitsTo23]

theorem dOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good) {z : Draw}
    {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550} (hf : pickX (vxOf ρ z) = some f)
    (hg : pickR (vrOf ρ z) = some g) : dOf ρ ω A (moved ρ ω A forms δ z f g) f g = dOf ρ ω A z f g := by
  rw [dOf_eq, dOf_eq, hIdx_moved A forms δ hρ h3 h1 hXg hf, rOf_moved A forms δ hρ h3 hRg f hg, rNew]
  abel

end Moved2

section Moved3
variable {ρ : Roots} {ω : Fq} (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (δ : Idx)
  {pickX : Pick 1292 (5 * 256)} {pickR : Pick 1550 (6 * 256)}

theorem testsOf_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good)
    (hforms : ∀ b b' x j, forms b b' x j ≠ 0) {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
    (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g) :
    testsOf ρ ω A forms (moved ρ ω A forms δ z f g) f g = testsOf ρ ω A forms z f g := by
  funext k j
  unfold testsOf
  rw [test_eq, test_eq, pwOf_moved A forms δ h3, bitOf_moved A forms δ hρ h3, brOf_moved A forms δ hρ h3,
    ubOf_moved A forms δ hρ h3, dOf_moved A forms δ hρ h3 h1 hXg hRg hf hg]
  show phiNew ρ ω A forms δ z f g k j * kappa (newBit (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j)
      (bitOf ρ z (.test k j))) * (((z.2.2.2.2 k j * newCoin (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j)
      (bitOf ρ z (.test k j)) : Fqˣ) : Fq)) ^ 2 * _ = phiOld ρ ω A forms z f g k j * kappa (bitOf ρ z (.test k j)) *
      (z.2.2.2.2 k j : Fq) ^ 2 * _
  have e := test_keep (φ := phiOld ρ ω A forms z f g k j) (φ' := phiNew ρ ω A forms δ z f g k j) (hforms _ _ _ _)
    (hforms _ _ _ _) (bitOf ρ z (.test k j)) (z.2.2.2.2 k j)
  rw [Units.val_mul, e]

theorem rangeProduct_move {b b' : Fin 23 → Bool} (h : cls (RangeTest.factor b) = cls (RangeTest.factor b')) (t : Fqˣ) :
    rangeProduct b' ((t * (rt (RangeTest.factor b) * (rt (RangeTest.factor b'))⁻¹) : Fqˣ) : Fq) = rangeProduct b t := by
  rw [RangeTest.rangeProduct_eq, RangeTest.rangeProduct_eq]
  have h1 := rt_spec (RangeTest.factor_ne_zero b)
  have h2 := rt_spec (RangeTest.factor_ne_zero b')
  rw [h] at h1
  have hY := (rt (RangeTest.factor b')).ne_zero
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  generalize (rt (RangeTest.factor b) : Fq) = X at h1 ⊢
  generalize (rt (RangeTest.factor b') : Fq) = Y at h2 hY ⊢
  generalize cls (RangeTest.factor b') = C at h1 h2
  rw [h1, h2]
  field_simp

theorem factor_cls_eq {b b' : Fin 23 → Bool} (hb : value b < q) (hb' : value b' < q) :
    cls (RangeTest.factor b) = cls (RangeTest.factor b') :=
  cls_congr (by rw [RangeTest.isSquare_factor, RangeTest.isSquare_factor]; exact ⟨fun h => absurd hb h, fun h => absurd hb' h⟩)

theorem xProd_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (hXg : pickX.Good) {z : Draw} {f : Fin (5 * 256) → Fin 1292}
    (hf : pickX (vxOf ρ z) = some f) (g : Fin (6 * 256) → Fin 1550) (c : Fin 1292) :
    rangeProduct (bxOf ρ (moved ρ ω A forms δ z f g) c) ((moved ρ ω A forms δ z f g).2.2.1 c) =
      rangeProduct (bxOf ρ z c) (z.2.2.1 c) := by
  rw [bxOf_moved A forms δ hρ h3]
  apply rangeProduct_move
  by_cases hc : ∃ i, f i = c
  · obtain ⟨i, rfl⟩ := hc
    have := (hXg _ f hf).2 i
    unfold vxOf at this
    rw [nbx_kept δ (hXg _ f hf).1 i]
    exact factor_cls_eq (of_decide_eq_true this) (value_bitsTo23_lt _)
  · rw [nbx_other δ hc]

theorem rProd_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (hRg : pickR.Good) {z : Draw} (f : Fin (5 * 256) → Fin 1292)
    {g : Fin (6 * 256) → Fin 1550} (hg : pickR (vrOf ρ z) = some g) (c : Fin 1550) :
    rangeProduct (brOf ρ (moved ρ ω A forms δ z f g) c) ((moved ρ ω A forms δ z f g).2.2.2.1 c) =
      rangeProduct (brOf ρ z c) (z.2.2.2.1 c) := by
  rw [brOf_moved A forms δ hρ h3]
  apply rangeProduct_move
  by_cases hc : ∃ k, g k = c
  · obtain ⟨k, rfl⟩ := hc
    have := (hRg _ g hg).2 k
    unfold vrOf at this
    rw [nbr_kept A δ (hRg _ g hg).1 k]
    exact factor_cls_eq (of_decide_eq_true this) (value_bitsTo23_lt _)
  · rw [nbr_other A δ hc]

theorem opened_congr {a a' : Powers} {b b' : Fin 1292 → Fq} {c c' : Fin 1550 → Fq} {d d' : Vec 6 Fq}
    {e e' : Vec 6 (Fin 3 → Fq)} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') (h5 : e = e') :
    Opened.mk a b c d e = Opened.mk a' b' c' d' e' := by subst h1 h2 h3 h4 h5; rfl

theorem body_of (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256)) {z : Draw} {f : Fin (5 * 256) → Fin 1292}
    {g : Fin (6 * 256) → Fin 1550} (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g) :
    body ρ ω A pickX pickR forms z = outSome ρ ω A forms z f g := by
  unfold body; rw [hf, hg]

theorem body_moved (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good)
    (hforms : ∀ b b' x j, forms b b' x j ≠ 0) {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
    (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g) :
    body ρ ω A pickX pickR forms (moved ρ ω A forms δ z f g) =
      ((body ρ ω A pickX pickR forms z).1, hidEmb (idxNew ρ ω δ z f), true) := by
  have hf' : pickX (vxOf ρ (moved ρ ω A forms δ z f g)) = some f := by rw [vxOf_moved A forms δ hρ h3 hXg hf]; exact hf
  have hg' : pickR (vrOf ρ (moved ρ ω A forms δ z f g)) = some g := by rw [vrOf_moved A forms δ hρ h3 hRg f hg]; exact hg
  rw [body_of A forms pickX pickR hf' hg', body_of A forms pickX pickR hf hg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact opened_congr (pwOf_moved A forms δ h3 z f g) (funext (xProd_moved A forms δ hρ h3 hXg hf g))
      (funext (rProd_moved A forms δ hρ h3 hRg f hg)) (dOf_moved A forms δ hρ h3 h1 hXg hRg hf hg)
      (testsOf_moved A forms δ hρ h3 h1 hXg hRg hforms hf hg)
  · rw [hidden_eq, hIdx_moved A forms δ hρ h3 h1 hXg hf]

end Moved3

section Back
variable {ρ : Roots} {ω : Fq} (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (δ : Idx)
  {pickX : Pick 1292 (5 * 256)} {pickR : Pick 1550 (6 * 256)}

theorem moved_fst (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (p : BitPlace) :
    (moved ρ ω A forms δ z f g).1 p = if bitT ρ ω A forms δ z f g p = bitOf ρ z p then z.1 p else -z.1 p := rfl
theorem moved_trit (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (p : TritPlace) :
    (moved ρ ω A forms δ z f g).2.1 p = omegaU ω ^ (trT ρ ω δ z f p - tritDigit ρ ω z p).val * z.2.1 p := rfl
theorem moved_tx (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (c : Fin 1292) :
    (moved ρ ω A forms δ z f g).2.2.1 c =
      z.2.2.1 c * (rt (RangeTest.factor (bxOf ρ z c)) * (rt (RangeTest.factor (nbx ρ ω δ z f c)))⁻¹) := rfl
theorem moved_tr (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (c : Fin 1550) :
    (moved ρ ω A forms δ z f g).2.2.2.1 c =
      z.2.2.2.1 c * (rt (RangeTest.factor (brOf ρ z c)) * (rt (RangeTest.factor (nbr ρ ω A δ z f g c)))⁻¹) := rfl
theorem moved_tau (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (k : Fin (6 * 256))
    (j : Fin 3) : (moved ρ ω A forms δ z f g).2.2.2.2 k j = z.2.2.2.2 k j *
      newCoin (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j) (bitOf ρ z (.test k j)) := rfl

variable (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good)
  {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
  (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g)
include hρ h3 h1 hXg hRg hf hg

omit hRg hg in
theorem idxNew_back : idxNew ρ ω (-δ) (moved ρ ω A forms δ z f g) f = hIdx ρ ω z f := by
  rw [idxNew, hIdx_moved A forms δ hρ h3 h1 hXg hf, idxNew, add_neg_cancel_right]

theorem rNew_back : rNew ρ ω A (-δ) (moved ρ ω A forms δ z f g) f g = rOf ρ z g := by
  rw [rNew, rOf_moved A forms δ hρ h3 hRg f hg, idxNew_back A forms δ hρ h3 h1 hXg hf,
    hIdx_moved A forms δ hρ h3 h1 hXg hf, rNew]
  abel

theorem nbx_back (c : Fin 1292) : nbx ρ ω (-δ) (moved ρ ω A forms δ z f g) f c = bxOf ρ z c := by
  by_cases hc : ∃ i, f i = c
  · obtain ⟨i, rfl⟩ := hc
    rw [nbx_kept (-δ) (hXg _ f hf).1 i, idxNew_back A forms δ hρ h3 h1 hXg hf]
    have := (hXg _ f hf).2 i
    unfold vxOf at this
    exact bitsTo23_value (of_decide_eq_true this)
  · rw [nbx_other (-δ) hc, bxOf_moved A forms δ hρ h3, nbx_other δ hc]

theorem nbr_back (c : Fin 1550) : nbr ρ ω A (-δ) (moved ρ ω A forms δ z f g) f g c = brOf ρ z c := by
  by_cases hc : ∃ k, g k = c
  · obtain ⟨k, rfl⟩ := hc
    rw [nbr_kept A (-δ) (hRg _ g hg).1 k, rNew_back A forms δ hρ h3 h1 hXg hRg hf hg]
    have := (hRg _ g hg).2 k
    unfold vrOf at this
    exact bitsTo23_value (of_decide_eq_true this)
  · rw [nbr_other A (-δ) hc, brOf_moved A forms δ hρ h3, nbr_other A δ hc]

theorem nub_back (k : Fin (6 * 256)) : nub ρ ω (-δ) (moved ρ ω A forms δ z f g) f k = ubOf ρ z k := by
  rw [nub, idxNew_back A forms δ hρ h3 h1 hXg hf]
  exact uBits_value _

theorem nmd_back (i : Fin (5 * 256)) : nmd ρ ω (-δ) (moved ρ ω A forms δ z f g) f i =
    (tritDigit ρ ω z (.m i 0), tritDigit ρ ω z (.m i 1), fun b => bitOf ρ z (.m i b)) := by
  rw [nmd, idxNew_back A forms δ hρ h3 h1 hXg hf]
  exact mDigitsZ_mIdxZ _ _ _

theorem njd_back (k : Fin (6 * 256)) : njd ρ ω (-δ) (moved ρ ω A forms δ z f g) f k =
    (tritDigit ρ ω z (.m' k 0), tritDigit ρ ω z (.m' k 1), bitOf ρ z (.m' k)) := by
  rw [njd, idxNew_back A forms δ hρ h3 h1 hXg hf]
  show jDigitsZ (Fin.rev (Fin.rev (jIdxZ _ _ _))) = _
  rw [Fin.rev_rev, jDigitsZ_jIdxZ]

theorem phiOld_moved (k : Fin (6 * 256)) (j : Fin 3) :
    phiOld ρ ω A forms (moved ρ ω A forms δ z f g) f g k j = phiNew ρ ω A forms δ z f g k j := by
  rw [phiOld, phiNew, brOf_moved A forms δ hρ h3, ubOf_moved A forms δ hρ h3,
    dOf_moved A forms δ hρ h3 h1 hXg hRg hf hg]

theorem phiNew_back (k : Fin (6 * 256)) (j : Fin 3) :
    phiNew ρ ω A forms (-δ) (moved ρ ω A forms δ z f g) f g k j = phiOld ρ ω A forms z f g k j := by
  rw [phiNew, phiOld, nbr_back A forms δ hρ h3 h1 hXg hRg hf hg, nub_back A forms δ hρ h3 h1 hXg hRg hf hg,
    dOf_moved A forms δ hρ h3 h1 hXg hRg hf hg]

theorem bitT_back (p : BitPlace) : bitT ρ ω A forms (-δ) (moved ρ ω A forms δ z f g) f g p = bitOf ρ z p := by
  cases p with
  | xi c b => show nbx ρ ω (-δ) _ f c b = _; rw [nbx_back A forms δ hρ h3 h1 hXg hRg hf hg]; rfl
  | r c b => show nbr ρ ω A (-δ) _ f g c b = _; rw [nbr_back A forms δ hρ h3 h1 hXg hRg hf hg]; rfl
  | u k b => show nub ρ ω (-δ) _ f k b = _; rw [nub_back A forms δ hρ h3 h1 hXg hRg hf hg]; rfl
  | m i b => show (nmd ρ ω (-δ) _ f i).2.2 b = _; rw [nmd_back A forms δ hρ h3 h1 hXg hRg hf hg]
  | m' k => show (njd ρ ω (-δ) _ f k).2.2 = _; rw [njd_back A forms δ hρ h3 h1 hXg hRg hf hg]
  | test k j =>
    show newBit (phiOld ρ ω A forms _ f g k j) (phiNew ρ ω A forms (-δ) _ f g k j) (bitOf ρ _ (.test k j)) = _
    rw [phiOld_moved A forms δ hρ h3 h1 hXg hRg hf hg, phiNew_back A forms δ hρ h3 h1 hXg hRg hf hg,
      bitOf_moved A forms δ hρ h3]
    exact newBit_newBit _ _ _

theorem trT_back (p : TritPlace) : trT ρ ω (-δ) (moved ρ ω A forms δ z f g) f p = tritDigit ρ ω z p := by
  cases p with
  | m i j =>
    show (if j = 0 then (nmd ρ ω (-δ) _ f i).1 else (nmd ρ ω (-δ) _ f i).2.1) = _
    rw [nmd_back A forms δ hρ h3 h1 hXg hRg hf hg]
    fin_cases j <;> rfl
  | m' k j =>
    show (if j = 0 then (njd ρ ω (-δ) _ f k).1 else (njd ρ ω (-δ) _ f k).2.1) = _
    rw [njd_back A forms δ hρ h3 h1 hXg hRg hf hg]
    fin_cases j <;> rfl

theorem moved_back : moved ρ ω A forms (-δ) (moved ρ ω A forms δ z f g) f g = z := by
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun c => ?_)
    (Prod.ext (funext fun c => ?_) (funext fun k => funext fun j => ?_))))
  · rw [moved_fst, bitT_back A forms δ hρ h3 h1 hXg hRg hf hg, bitOf_moved A forms δ hρ h3, moved_fst]
    by_cases h : bitT ρ ω A forms δ z f g p = bitOf ρ z p
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h, neg_neg]
  · rw [moved_trit, trT_back A forms δ hρ h3 h1 hXg hRg hf hg, tritDigit_moved A forms δ hρ h3 h1, moved_trit,
      ← mul_assoc, ← pow_add, show tritDigit ρ ω z p - trT ρ ω δ z f p = -(trT ρ ω δ z f p - tritDigit ρ ω z p) by ring,
      omega_pow_neg_add h3, one_mul]
  · rw [moved_tx, bxOf_moved A forms δ hρ h3, nbx_back A forms δ hρ h3 h1 hXg hRg hf hg, moved_tx]
    group
  · rw [moved_tr, brOf_moved A forms δ hρ h3, nbr_back A forms δ hρ h3 h1 hXg hRg hf hg, moved_tr]
    group
  · rw [moved_tau, phiOld_moved A forms δ hρ h3 h1 hXg hRg hf hg, phiNew_back A forms δ hρ h3 h1 hXg hRg hf hg,
      bitOf_moved A forms δ hρ h3, moved_tau, mul_assoc]
    rw [show bitT ρ ω A forms δ z f g (.test k j) = newBit (phiOld ρ ω A forms z f g k j) (phiNew ρ ω A forms δ z f g k j)
      (bitOf ρ z (.test k j)) from rfl, newCoin_newCoin, mul_one]

end Back

/-! ## The shift as a bijection of all draws, and the claim -/

section Final
variable (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
  (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq)

/-- The shift of a lane's draws by `δ`: the moved draws if the lane is not void, and the same draws if it is. -/
def shift (δ : Idx) (z : Draw) : Draw :=
  match pickX (vxOf ρ z), pickR (vrOf ρ z) with
  | some f, some g => moved ρ ω A forms δ z f g
  | _, _ => z

variable {ρ ω A pickX pickR forms}

theorem shift_of (δ : Idx) {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
    (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g) :
    shift ρ ω A pickX pickR forms δ z = moved ρ ω A forms δ z f g := by
  unfold shift; rw [hf, hg]

theorem shift_void (δ : Idx) {z : Draw} (h : ¬ ∃ f g, pickX (vxOf ρ z) = some f ∧ pickR (vrOf ρ z) = some g) :
    shift ρ ω A pickX pickR forms δ z = z := by
  unfold shift
  split
  · rename_i f g hf hg; exact absurd ⟨f, g, hf, hg⟩ h
  · rfl

theorem picks_of_true {z : Draw} (h : (body ρ ω A pickX pickR forms z).2.2 = true) :
    ∃ f g, pickX (vxOf ρ z) = some f ∧ pickR (vrOf ρ z) = some g := by
  unfold body at h
  split at h
  · rename_i f g hf hg; exact ⟨f, g, hf, hg⟩
  · simp [outNone] at h

theorem shift_shift (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good) (δ : Idx)
    (z : Draw) : shift ρ ω A pickX pickR forms (-δ) (shift ρ ω A pickX pickR forms δ z) = z := by
  by_cases h : ∃ f g, pickX (vxOf ρ z) = some f ∧ pickR (vrOf ρ z) = some g
  · obtain ⟨f, g, hf, hg⟩ := h
    have hf' : pickX (vxOf ρ (moved ρ ω A forms δ z f g)) = some f := by rw [vxOf_moved A forms δ hρ h3 hXg hf]; exact hf
    have hg' : pickR (vrOf ρ (moved ρ ω A forms δ z f g)) = some g := by rw [vrOf_moved A forms δ hρ h3 hRg f hg]; exact hg
    rw [shift_of δ hf hg, shift_of (-δ) hf' hg', moved_back A forms δ hρ h3 h1 hXg hRg hf hg]
  · rw [shift_void δ h, shift_void (-δ) h]

/-- The shift as a bijection of the draws. -/
def shiftEquiv (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good) (δ : Idx) :
    Draw ≃ Draw where
  toFun := shift ρ ω A pickX pickR forms δ
  invFun := shift ρ ω A pickX pickR forms (-δ)
  left_inv z := shift_shift hρ h3 h1 hXg hRg δ z
  right_inv z := by
    have := shift_shift (A := A) (forms := forms) hρ h3 h1 hXg hRg (-δ) z
    rwa [neg_neg] at this

theorem body_triple {z : Draw} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
    (hf : pickX (vxOf ρ z) = some f) (hg : pickR (vrOf ρ z) = some g) :
    body ρ ω A pickX pickR forms z = ((body ρ ω A pickX pickR forms z).1, hidEmb (hIdx ρ ω z f), true) := by
  rw [body_of A forms pickX pickR hf hg]
  exact Prod.ext rfl (Prod.ext (hidden_eq ρ ω A forms z f g) rfl)

/-- A lane that is not void has its hidden values in maskKey's box. -/
theorem hidden_in_box {z : Draw} (h : (body ρ ω A pickX pickR forms z).2.2 = true) :
    (body ρ ω A pickX pickR forms z).2.1 ∈ Set.range hidEmb := by
  obtain ⟨f, g, hf, hg⟩ := picks_of_true h
  rw [body_triple hf hg]
  exact ⟨_, rfl⟩

/-- The shift moves the lanes with openings `o` and hidden values `h` onto those with `o` and `h'`. -/
theorem shift_fibers (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hXg : pickX.Good) (hRg : pickR.Good)
    (hforms : ∀ b b' x j, forms b b' x j ≠ 0) (o : Opened) (h h' : Hid) (hh : h ∈ Set.range hidEmb)
    (hh' : h' ∈ Set.range hidEmb) : ∃ e : Draw ≃ Draw, ∀ z,
      body ρ ω A pickX pickR forms z = (o, h, true) ↔ body ρ ω A pickX pickR forms (e z) = (o, h', true) := by
  obtain ⟨w, rfl⟩ := hh
  obtain ⟨w', rfl⟩ := hh'
  refine ⟨shiftEquiv (A := A) (forms := forms) hρ h3 h1 hXg hRg (w' - w), fun z => ?_⟩
  show _ ↔ body ρ ω A pickX pickR forms (shift ρ ω A pickX pickR forms (w' - w) z) = _
  by_cases hz : ∃ f g, pickX (vxOf ρ z) = some f ∧ pickR (vrOf ρ z) = some g
  · obtain ⟨f, g, hf, hg⟩ := hz
    rw [shift_of _ hf hg, body_moved A forms _ hρ h3 h1 hXg hRg hforms hf hg, idxNew]
    have hb := body_triple (ω := ω) (A := A) (forms := forms) hf hg
    constructor
    · intro e
      rw [hb] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 := hidEmb_injective (Prod.ext_iff.1 e2).1
      dsimp only at e1 e3
      rw [e1, e3, add_sub_cancel]
    · intro e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 := hidEmb_injective (Prod.ext_iff.1 e2).1
      dsimp only at e1 e3
      have e4 : hIdx ρ ω z f = w := by
        calc hIdx ρ ω z f = hIdx ρ ω z f + (w' - w) - (w' - w) := by abel
          _ = w := by rw [e3]; abel
      rw [hb, e1, e4]
  · rw [shift_void _ hz]
    have hfalse : (body ρ ω A pickX pickR forms z).2.2 = false := by
      cases hc : (body ρ ω A pickX pickR forms z).2.2
      · rfl
      · exact absurd (picks_of_true hc) hz
    constructor <;> intro e <;> rw [e] at hfalse <;> simp at hfalse

end Final

/-- **Ahead.** Given that the lane is not void, its openings are independent of its hidden values, which have the law
`unif × maskKey × unif`. -/
theorem claim_holds : Claim := by
  intro ρ ω A pickX pickR forms hρ h3 h1 hXg hRg hX hR hforms
  exact lane_of_moves ρ ω A pickX pickR forms hρ hX hR (fun z h => hidden_in_box h)
    (fun o h h' hh hh' => shift_fibers hρ h3 h1 hXg hRg hforms o h h' hh hh')

end GyreHelped.Ahead
