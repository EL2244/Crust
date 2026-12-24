import Block.Proof.Core.AlgebraSlots
/-! # The messages of key generation, resharing and loading on the true values -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {ι κ : Type} [Fintype κ]

theorem Held.opening_whole (Δ : F) (m : κ → F) (c : Claim κ) : (Held.whole Δ m).opening c = ∑ k, c.a k * m k := rfl
theorem Held.check_whole (Δ : F) (m : κ → F) (c : Claim κ) :
    (Held.whole Δ m).check c = Δ * (∑ k, c.a k * m k - c.target) := by
  simp only [Held.check, Held.whole, Claim.check, mul_sub, mul_sum]
  rw [mul_comm c.target]; congr 1; exact sum_congr rfl fun k _ => by ring

/-! ## Key rows -/
/-- The value that key row `j` tests, for the masks `M` and the returned sums `D`. -/
def keyError (M D : Auth) (j : Fin 982) : F := (M.2.1 + D.2.1) * (M.1 j + D.1 j) - (M.2.2 j + D.2.2 j)
theorem check_keyRows (Δ : Fin 982 → F) (M D : Auth) :
    checks (fun j => Held.whole (Δ j) (keyRowValues M j)) (keyRowClaim D) = ∑ j, Δ j * keyError M D j :=
  sum_congr rfl fun j _ => by
    rw [Held.check_whole]; congr 1
    simp only [keyRowClaim, keyRowValues, keyError, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
/-- For the masks `K - ref`, the test reads the shift of the returned sums from `ref`. -/
theorem keyError_ref (s : Pair) (χ : F) (ref D : Auth) (j : Fin 982) : keyError (authOf s χ - ref) D j =
    loadError (keyVec s) χ (D - ref).1 (D - ref).2.1 (D - ref).2.2 j := by
  simp only [keyError, loadError, authOf, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem keyError_true (s : Pair) (χ : F) (ref : Auth) (j : Fin 982) : keyError (authOf s χ - ref) ref j = 0 := by
  rw [keyError_ref, sub_self]; simp [loadError]

/-! ## The masked `t` -/
/-- The quotient mask is fixed by the masked vector. -/
theorem maskedImage_injective (A : Mat) (s : Pair) : Injective (maskedImage A s) := fun κ κ' e => funext fun c => by
  have h := congrFun e c
  simp only [maskedImage, Int.cast_add, add_right_inj, Int.cast_mul, Int.cast_natCast] at h
  have hq : ((q : ℕ) : Fp) ≠ 0 := by decide +kernel
  have h2 := congrArg ZMod.val (mul_left_cancel₀ hq h)
  have b (x : Fin (2 ^ 20)) : x.val < Moulin.P := x.2.trans (by norm_num)
  rw [ZMod.val_cast_of_lt (b _), ZMod.val_cast_of_lt (b _)] at h2
  exact Fin.ext h2

/-! ## Normal forms -/
namespace Keying
variable (x : Keying) (s : Pair) (gen : Bool)
/-- The true values `⟨cw_l, s₁(M)⟩ + mb_l` of the conversion rows. -/
def X (g : Weights) (l : Fin 21) : Fp := ∑ k, cw g l k * x.M.1.s1 k + x.mb l
theorem first_total (wide : Wide ℤ) (held : Auth) : (x.total s).first gen wide held =
    (if gen then 0 else Field.load.of (held - x.M)) +
      Field.conv.of (fun k => x.M.1.s1 k - wide.1 k, fun l => x.mb l - wide.2 l) := by
  unfold KeyingShare.first
  congr 2
  refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
  · exact congrArg (· - (wide.1 k : Fp)) (fst_el _)
  · refine congrArg (· - (wide.2 l : Fp)) ((fst_el _).trans (congrArg x.mb (Fin.ext (Nat.div_add_mod _ _))))
theorem seed_total : (x.total s).seed = Field.seed.of fun ι => group x.sd ι :=
  congrArg Field.seed.of (funext fun ι => (group_eq_sum x.sd ι (by omega)).symm)
theorem seedCheck_total (sd : LateSeed) (D : Auth) : (x.total s).seedCheck gen sd D =
    ∑ ι, x.Δ.2.2.1 ι * (group x.sd ι - group sd ι) + if gen then 0 else ∑ j, x.Δ.1 j * keyError x.M D j := by
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun ι _ => (Held.check_whole ..).trans (by rw [group_eq_sum x.sd ι (by omega)]; rfl)
  · exact congrArg (if gen then 0 else ·) (check_keyRows ..)
theorem sum_conv (g : Weights) (Y : Fin 21 → Fp) (ι : Fin 7) : ∑ k, (convClaim g Y ι).a k *
    Sum.elim (el ∘ x.M.1.s1) (fun a : Fin 3 => el (x.mb ⟨3 * ι.val + a.val, by omega⟩)) k = group (x.X g) ι := by
  have e : x.X g = ∑ k, x.M.1.s1 k • (fun l => (cw g l k : Fp)) + x.mb := funext fun l => by
    simp only [X, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, group_add, group_sum, group_eq_sum x.mb ι (by omega), Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => by rw [group_smul, ← mul_el]; rfl) rfl
theorem sum_bits (b : Bool × Bool) (b' : F) : ∑ k, (bitsClaim b').a k * ![el b.1.toNat, el b.2.toNat] k = bitsOf b := by
  simp only [bitsClaim, bitsOf, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
theorem opened_total (g : Weights) (A : Mat) : (x.total s).opened gen g A = Field.opened.of (fun ι => group (x.X g) ι,
    if gen then (bitsOf (testBits s), slotsAt (maskedImage A s x.κ)) else 0) := by
  have e1 : openings (x.total s).2.2.1 (convClaim g 0) = fun ι : Fin 7 => group (x.X g) ι := by
    funext ι; rw [← x.sum_conv g 0 ι, openings, total, Held.opening_whole]
  have e2 : (x.total s).2.2.2.2.1.opening (bitsClaim 0) = bitsOf (testBits s) := by
    rw [← sum_bits _ 0, total, Held.opening_whole]
  have e3 : openings (x.total s).2.2.2.2.2 (tildeClaim A 0) = slotsAt (maskedImage A s x.κ) := by
    funext j; rw [← sum_tilde A s x.κ 0 j, openings, total, Held.opening_whole]
  rw [KeyingShare.opened, e1, e2, e3]
theorem openedCheck_total (g : Weights) (A : Mat) (Y : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) :
    (x.total s).openedCheck gen g A Y b t = ∑ ι, x.Δ.2.1 ι * (group (x.X g) ι - group Y ι) +
      if gen then x.Δ.2.2.2.1 * (bitsOf (testBits s) - b) +
        ∑ j, x.Δ.2.2.2.2 j * (slotsAt (maskedImage A s x.κ) j - slotsAt t j) else 0 := by
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun ι _ => (Held.check_whole ..).trans (by rw [x.sum_conv g Y ι]; rfl)
  · refine congrArg (if gen then · else 0) (congrArg₂ (· + ·) ?_ ?_)
    · exact (Held.check_whole ..).trans (by rw [sum_bits]; rfl)
    · exact sum_congr rfl fun j _ => (Held.check_whole ..).trans (by rw [sum_tilde]; rfl)
end Keying
theorem Batch.first_total (x : Batch) (ρ : Moulin.Row) (held : Auth) (w : Slot → Fin 768 → Fp) :
    (x.total ρ).first held w = Field.load.of (held - x.M) + Field.dw.of fun a => w a - (x.tries a).mw := rfl
theorem Batch.check_total (x : Batch) (ρ : Moulin.Row) (D : Auth) : (x.total ρ).check D = ∑ j, x.Δ j * keyError x.M D j :=
  check_keyRows ..
/-- The receivers' lists at 0, from what the ideal signer shows. -/
theorem listing_wide (g : Weights) (s₁ wm : Vec 5 ℤ) (wb : Fin 21 → ℤ) (l : Fin 21) :
    listing g (modq wm, fun l => (wb l : Fq)) l = ((weigh g s₁ + wb) l : ℤ) - ∑ k, (cw g l k : Fq) * ((s₁ - wm) k : ℤ) := by
  simp only [listing, weigh, cw, modq, Pi.add_apply, Pi.sub_apply]
  push_cast
  simp only [mul_sub, sum_sub_distrib]; ring
theorem weigh_cast (g : Weights) (s : Pair) (l : Fin 21) : (weigh g s.1 l : Fp) = ∑ k, (cw g l k : Fp) * (modP s).1 k := by
  simp only [weigh, cw, modP]; push_cast; rfl

/-! ## The published key -/
/-- If the masked vector is kept, it reduces to `t = A s₁ + s₂`. -/
theorem reduceQ_maskedImage {A : Mat} {s : Pair} {κ : QuotientMask} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4)
    (h : ∀ c, (maskedImage A s κ c).val < 2 ^ 20 * q) : reduceQ (maskedImage A s κ) = image A s := funext fun c => by
  set y : ℤ := ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c + q * (κ c).val with hy
  have ha (j k) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
    have := ZMod.natAbs_valMinAbs_le (A c.divNat j k); rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have h1 : |∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 5 * (256 * (4190208 * 4)) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ =>
      abs_ringMul_le (ha j) (size_le_iff_abs.1 hs.1) j _).trans (by simp))
  have h2 := size_le_iff_abs.1 hs.2 c
  have h3 := (κ c).2
  have hv : ((maskedImage A s κ c).val : ℤ) = y % Moulin.P := ZMod.val_intCast y
  have h4 := h c
  have e : ((maskedImage A s κ c).val : ℤ) = y := by
    have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
    have hq' : q = 8380417 := rfl
    have hP : ((Moulin.P : ℕ) : ℤ) = 16476570255361 := rfl
    rw [abs_le] at h1 h2
    rw [hq] at hy; rw [hP] at hv; rw [hq'] at h4
    omega
  rw [reduceQ, ← Int.cast_natCast, e, hy]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_ringMul, ZMod.coe_valMinAbs, ZMod.natCast_self,
    zero_mul, add_zero]
  rfl
/-- The scheme's test on the returned bits and `t~` is the ideal signer's. -/
theorem accepted_iff (b : Bool × Bool) (t : Vec 6 Fp) : Accepted (bitsOf b) t ↔ Kept b t :=
  ⟨fun h => ⟨bits_injective h.1, h.2.2⟩, fun h => ⟨congrArg bitsOf h.1, rfl, h.2⟩⟩
end Block
