import NistP.Protocol.Vartime
import NistP.Protocol.ShellFormulas
import NistP.Protocol.SchnorrCheckExec
import NistP.Protocol.SlotCheck
import NistP.Protocol.ApiMoreExec

/-!
# The functions for public inputs, with their fallback

A model of a design, not of a text: `a G + b P` in variable time, also with a prepared point, the variable-time forms of
ECDSA verification (plain, with a prepared key, with a guess of the sign of `R`) and the check of a
Schnorr equation. A fast routine is known by its contract only: if it returns `Z ≠ 0`, it returns the
sum. Where it returns `Z = 0` a complete sum answers. The lattice reduction is an arbitrary function.

One way to meet the contracts is an arbitrary recoder, the check of its steps, and a loop over the
steps that returns `Z = 0` or the sum for every list that passes the check; the structure `Summer` holds
these. `NistP.Protocol.VartimeTables` gives such loops, with the making of their tables. Routines that
recode by themselves, as some designs in vector lanes do, have to meet the contracts by other proofs.

Most models go on with stand-ins after an invalid input, where the design branches and skips the work;
the outputs are the same. The inverse modulo `n` comes from a routine that is assumed right;
`ecdsa_of_steps` is a form with a checked inverse. The conversion to
affine form and the comparisons are done in the group, so the inversion modulo `p` is assumed right too,
in one design a variable-time proposal that is checked by a multiplication. The caps on loops and the
masks on table indices are left out: with the constants of the design the check makes them idle. Where a
design has no fast double multiplication, `mul2` and `ecdsaVerify` are the functions of
`NistP.Protocol.Shell`. Points are decoded as the specification does; `decodeC_test` covers roots that
are proposed and checked.
-/
namespace NistP.Vartime
open Curve Shell Api
variable {C : Curve}

/-- Jacobian coordinates, or `Z = 0` for "undecided". -/
abbrev Fast (C : Curve) := C.F × C.F × C.F

/-- The contract of a fast routine for `a G + b P`. -/
def IsSum2 (f : C.S → C.S → C.Point → Fast C) : Prop :=
  ∀ a b P, P ≠ 0 → (f a b P).2.2 ≠ 0 →
    IsJac (a • C.G + b • P) (f a b P).1 (f a b P).2.1 (f a b P).2.2

/-- The contract of a fast routine for `k₀ P₀ + k₁ P₁ + k₂ G + k₃ 2^h G`, for numbers up to `n` in
size; it is inconclusive if the mask `good` is not set. -/
def IsSum4 (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) : Prop :=
  ∀ (k₀ k₁ k₂ k₃ : ℤ) good P₀ P₁, P₀ ≠ 0 → P₁ ≠ 0 → (g k₀ k₁ k₂ k₃ good P₀ P₁).2.2 ≠ 0 →
    good = true ∧ (|k₀| ≤ C.n → |k₁| ≤ C.n → |k₂| ≤ C.n → |k₃| ≤ C.n →
      IsJac (k₀ • P₀ + k₁ • P₁ + (k₂ + k₃ * 2 ^ h) • C.G) (g k₀ k₁ k₂ k₃ good P₀ P₁).1
        (g k₀ k₁ k₂ k₃ good P₀ P₁).2.1 (g k₀ k₁ k₂ k₃ good P₀ P₁).2.2)

/-! ## Checked steps meet the contracts -/

/-- A recoder, of which nothing is known, and a routine that sums lists of at most `most` steps at
positions up to `top` on tables of the given sizes. -/
structure Summer (C : Curve) (h : ℕ) where
  sizes : List ℕ
  most : ℕ
  top : ℕ
  recode : List ℤ → List PosStep
  core : List PosStep → C.Point → C.Point → Fast C
  core_sound : ∀ steps P₀ P₁, P₀ ≠ 0 → P₁ ≠ 0 → steps.length ≤ most → (∀ s ∈ steps, s.pos ≤ top) →
    (steps = [] ∨ ∃ ks, checkSteps sizes ks steps) →
    SumResult h P₀ P₁ steps (core steps P₀ P₁).1 (core steps P₀ P₁).2.1 (core steps P₀ P₁).2.2

/-- `k`, or `-(n - k)` if the top bit of `k` is set. -/
def shorter (k : C.S) : ℤ :=
  if k.val.testBit (C.bits - 1) then -((C.n : ℤ) - k.val) else k.val

theorem shorter_cast (k : C.S) : ((shorter k : ℤ) : C.S) = k := by
  unfold shorter; split <;> simp

namespace Summer
variable {h : ℕ} (sm : Summer C h)

/-- The steps are within the bounds and pass the check. -/
def Accepts (ks : List ℤ) (steps : List PosStep) : Prop :=
  steps.length ≤ sm.most ∧ (∀ s ∈ steps, s.pos ≤ sm.top) ∧ checkSteps sm.sizes ks steps

instance (ks : List ℤ) (steps : List PosStep) : Decidable (sm.Accepts ks steps) := by
  unfold Accepts; infer_instance

/-- The proposed steps if they are accepted, and no steps otherwise. -/
def plan (ks : List ℤ) : List PosStep := if sm.Accepts ks (sm.recode ks) then sm.recode ks else []

/-- STATUS: For widths from 1 to 64, and width 1 for tables whose scalars are not compared, what the check
on 64-bit words accepts is accepted by the check of the model.

Remark: so a recoder followed by the check on words, with no steps on refusal, may be taken as the
recoder of the model. -/
theorem accepts_of_slotCheck {c : SlotParams} (hc : c.Ok) {rows : List ℕ} {steps : List Word}
    {count : Word} {k : ℕ → Word} {widths signs : Word} (hlen : c.most ≤ steps.length)
    (hw : ∀ t < 4, 1 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 64)
    (hr : ∀ t < 4, t ∉ rows → widthOf widths t = 1) (hm : sm.most = c.most) (ht : sm.top = c.bits)
    (hs : sm.sizes = [tableSize widths 0, tableSize widths 1, tableSize widths 2, tableSize widths 3])
    (h : slotCheck c rows steps count k widths signs) :
    sm.Accepts [tableScalar c rows k signs 0, tableScalar c rows k signs 1,
      tableScalar c rows k signs 2, tableScalar c rows k signs 3]
      ((steps.take count.toNat).map fun w => PosStep.ofWord w.toNat) := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := checkSteps_of_slotCheck hc hlen hw hr h
  exact ⟨by rw [h3, hm]; exact h2, by rw [ht]; exact h5, by rw [hs]; exact h6⟩

/-- The widths of the plain double multiplication on P-384: 16 and 256 entries, two unused tables. -/
example : (List.range 4).map (tableSize 0x010a0106) = [16, 0, 256, 0] := by decide

def sum4 (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P₀ P₁ : C.Point) : Fast C :=
  sm.core (if good then sm.plan [k₀, k₁, k₂, k₃] else []) P₀ P₁

def sum2 (a b : C.S) (P : C.Point) : Fast C := sm.sum4 (shorter b) 0 (shorter a) 0 true P P

theorem sum4_spec (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) {P₀ P₁ : C.Point} (h₀ : P₀ ≠ 0) (h₁ : P₁ ≠ 0)
    (hZ : (sm.sum4 k₀ k₁ k₂ k₃ good P₀ P₁).2.2 ≠ 0) : good = true ∧
      IsJac (k₀ • P₀ + k₁ • P₁ + (k₂ + k₃ * 2 ^ h) • C.G) (sm.sum4 k₀ k₁ k₂ k₃ good P₀ P₁).1
        (sm.sum4 k₀ k₁ k₂ k₃ good P₀ P₁).2.1 (sm.sum4 k₀ k₁ k₂ k₃ good P₀ P₁).2.2 := by
  unfold sum4 at hZ ⊢
  generalize hs : (if good = true then sm.plan [k₀, k₁, k₂, k₃] else []) = steps at hZ ⊢
  have hne : steps ≠ [] := by
    rintro rfl
    exact (sm.core_sound [] P₀ P₁ h₀ h₁ (by simp) (by simp) (.inl rfl) hZ).1 rfl
  cases good
  · exact absurd hs.symm hne
  · have hc : sm.Accepts [k₀, k₁, k₂, k₃] steps := by
      simp only [ite_true, plan] at hs
      split at hs
      · rwa [← hs]
      · exact absurd hs.symm hne
    exact ⟨rfl, isJac_iff.2 ⟨hZ,
      (sm.core_sound steps P₀ P₁ h₀ h₁ hc.1 hc.2.1 (.inr ⟨_, hc.2.2⟩)).isAff hc.2.2 hZ⟩⟩

/-- STATUS: Given a loop that returns `Z = 0` or Jacobian coordinates of the sum for every list of steps
that passes the check, a recoder, the check and this loop meet the contracts for sums of two and of
four multiples, whatever the recoder does. -/
theorem isSum : IsSum2 sm.sum2 ∧ IsSum4 h sm.sum4 := by
  refine ⟨fun a b P hP hZ => ?_, fun k₀ k₁ k₂ k₃ good P₀ P₁ h₀ h₁ hZ =>
    (sm.sum4_spec k₀ k₁ k₂ k₃ good h₀ h₁ hZ).imp_right fun h _ _ _ _ => h⟩
  have := (sm.sum4_spec _ _ _ _ _ hP hP hZ).2
  rwa [zero_zsmul, add_zero, zero_mul, add_zero, ← intCast_smul, ← intCast_smul, shorter_cast,
    shorter_cast, add_comm] at this

open Classical in
/-- The contract can be met by a routine that decides whenever the sum is finite. -/
noncomputable example (h most top : ℕ) (sizes : List ℕ) (recode : List ℤ → List PosStep) :
    Summer C h where
  sizes := sizes
  most := most
  top := top
  recode := recode
  core steps P₀ P₁ :=
    if hh : steps ≠ [] ∧ runSteps (tables h P₀ P₁) steps ≠ 0 then
      ((exists_isAff hh.2).choose, (exists_isAff hh.2).choose_spec.choose, 1)
    else (0, 0, 0)
  core_sound steps P₀ P₁ _ _ _ _ _ := by
    split
    · rename_i hh
      exact fun _ => ⟨hh.1, by simpa using (exists_isAff hh.2).choose_spec.choose_spec⟩
    · exact fun hZ => absurd rfl hZ

end Summer

/-- The affine coordinates of a finite point. -/
def coords (P : C.Point) : C.F × C.F := let A := (C.toExec P).getD (0, 0); (A.1, A.2)

theorem isAff_coords {P : C.Point} (h : P ≠ 0) : IsAff P (coords P).1 (coords P).2 := by
  obtain ⟨x, y, h⟩ := exists_isAff h
  simpa [coords, toExec_of_isAff h] using h

/-- From a routine on coordinates. -/
def Summer.ofCoords {h : ℕ} (sizes : List ℕ) (most top : ℕ) (recode : List ℤ → List PosStep)
    (core : C.F × C.F → C.F × C.F → List PosStep → Fast C) (empty : ∀ p q, (core p q []).2.2 = 0)
    (sound : ∀ {P₀ P₁ p q steps ks}, IsAff P₀ p.1 p.2 → IsAff P₁ q.1 q.2 → checkSteps sizes ks steps →
      SumResult h P₀ P₁ steps (core p q steps).1 (core p q steps).2.1 (core p q steps).2.2) :
    Summer C h where
  sizes := sizes
  most := most
  top := top
  recode := recode
  core steps P₀ P₁ := core (coords P₀) (coords P₁) steps
  core_sound steps P₀ P₁ h₀ h₁ _ _ hs := by
    rcases hs with rfl | ⟨ks, hs⟩
    · exact fun hZ => absurd (empty _ _) hZ
    · exact sound (isAff_coords h₀) (isAff_coords h₁) hs

/-! ## The double multiplication -/

/-- `a G + b P` by the fast routine, and by the complete one if that leaves `Z = 0`. -/
noncomputable def withFallback (f : C.S → C.S → C.Point → Fast C)
    (slow : C.S → C.S → C.Point → C.Point × Bool) (a b : C.S) (P : C.Point) : C.Point × Bool :=
  let o := f a b P
  if o.2.2 = 0 then slow a b P else (ofJac o.1 o.2.1 o.2.2, false)

variable {slow : C.S → C.S → C.Point → C.Point × Bool} {f : C.S → C.S → C.Point → Fast C}
  {h : ℕ} {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C}

/-- STATUS: A fast double multiplication with its fallback gives `a G + b P`, and a flag for infinity,
for all scalars and every finite `P`. -/
theorem withFallback_isMul2 (hf : IsSum2 f) (hs : IsMul2 slow) : IsMul2 (withFallback f slow) :=
  fun a b P hP => by
  simp only [withFallback]
  split
  · exact hs a b P hP
  · rename_i hZ
    have hJ := hf a b P hP hZ
    exact ⟨by simp [(isJac_iff.1 hJ).2.ne_zero], fun _ => hJ.ofJac_eq⟩

/-- STATUS: The variable-time model equals the specification of `mul2` for all strings, given
routines that meet their contracts. -/
theorem mul2Vartime_eq (hf : IsSum2 f) (sh : Shell C) (a b P : Bytes) :
    mul2With (withFallback f sh.jacMul2) a b P = Api.mul2 C.toParams a b P :=
  mul2With_eq (withFallback_isMul2 hf sh.jacMul2_isMul2) a b P

/-- STATUS: The model of the variable-time `ecdsaVerify` equals the specification for all strings with
a signature of `2 L` bytes, given routines that meet their contracts. -/
theorem ecdsaVerifyVartime_eq (hf : IsSum2 f) (sh : Shell C) {rs : Bytes}
    (hl : rs.length = 2 * C.bytes) (Q e : Bytes) :
    sh.ecdsaVerifyWith (withFallback f sh.jacMul2) rs Q e = Api.ecdsaVerify C.toParams rs Q e :=
  sh.ecdsaVerifyWith_eq (withFallback_isMul2 hf sh.jacMul2_isMul2) hl Q e

private theorem halves (t h : ℕ) : ((t % 2 ^ h : ℕ) : ℤ) + (t / 2 ^ h : ℕ) * 2 ^ h = t := by
  exact_mod_cast Nat.mod_add_div' t (2 ^ h)

private theorem halves_le (k : C.S) (h : ℕ) :
    |((k.val % 2 ^ h : ℕ) : ℤ)| ≤ C.n ∧ |((k.val / 2 ^ h : ℕ) : ℤ)| ≤ C.n := by
  have := ZMod.val_lt k
  have := Nat.mod_le k.val (2 ^ h)
  have := Nat.div_le_self k.val (2 ^ h)
  rw [Nat.abs_cast, Nat.abs_cast]
  omega

/-- `a G + b P` with a point `H` that is taken for `2^h P`: four numbers of half the length, those for
the two points odd. -/
def preparedSumWith (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (H : C.Point)
    (a b : C.S) (P : C.Point) : Fast C :=
  let x := if b.val % 2 = 0 then C.n - b.val else b.val
  let σ : ℤ := if b.val % 2 = 0 then -1 else 1
  let high := x / 2 ^ h
  let low := x % 2 ^ h
  let k₀ := if high % 2 = 0 then high + 1 else high
  let k₁ : ℤ := if high % 2 = 0 then -((2 ^ h - low : ℕ) : ℤ) else low
  g (σ * k₀) (σ * k₁) (a.val % 2 ^ h : ℕ) (a.val / 2 ^ h : ℕ) true H P

/-- The same with the right point. -/
noncomputable def preparedSum (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
    (a b : C.S) (P : C.Point) : Fast C := preparedSumWith h g ((2 : ℤ) ^ h • P) a b P

/-- STATUS: With the point `2^h P` given, `1 ≤ h` and `2^h ≤ n`, the four half-length numbers and a
routine for sums of four multiples meet the contract for `a G + b P`. -/
theorem preparedSum_isSum2 (hg : IsSum4 h g) (h1 : 1 ≤ h) (hn : 2 ^ h ≤ C.n) :
    IsSum2 (preparedSum h g) := fun a b P hP hZ => by
  have hb := ZMod.val_lt b
  have h2 := C.two_lt_n
  have hH : (2 : ℤ) ^ h • P ≠ 0 := by
    rw [← intCast_smul]
    push_cast
    exact smul_ne_zero (pow_ne_zero _ C.two_ne_zero_S) hP
  simp only [preparedSum, preparedSumWith] at hZ ⊢
  generalize hx : (if b.val % 2 = 0 then C.n - b.val else b.val) = x at hZ ⊢
  generalize hσ : (if b.val % 2 = 0 then (-1 : ℤ) else 1) = σ at hZ ⊢
  have hxn : x ≤ C.n := by rw [← hx]; split <;> omega
  have hσ1 : |σ| = 1 := by rw [← hσ]; split <;> rfl
  have hxb : ((σ * x : ℤ) : C.S) = b := by
    rw [← hx, ← hσ]; split <;> simp [Nat.cast_sub hb.le]
  have hlow := Nat.mod_lt x (show 0 < 2 ^ h by positivity)
  have hhigh : x / 2 ^ h ≤ x / 2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right two_pos h1) two_pos
  have hsum := halves x h
  generalize hk₀ : (if x / 2 ^ h % 2 = 0 then x / 2 ^ h + 1 else x / 2 ^ h) = k₀ at hZ ⊢
  generalize hk₁ : (if x / 2 ^ h % 2 = 0 then -((2 ^ h - x % 2 ^ h : ℕ) : ℤ) else (x % 2 ^ h : ℕ)) = k₁
    at hZ ⊢
  have e : (k₀ : ℤ) * 2 ^ h + k₁ = x := by
    rw [← hk₀, ← hk₁, ← hsum]
    split
    · rw [Nat.cast_sub hlow.le]; push_cast; ring
    · ring
  have b₀ : |σ * k₀| ≤ C.n := by
    rw [abs_mul, hσ1, one_mul, Nat.abs_cast, ← hk₀]; split <;> omega
  have b₁ : |σ * k₁| ≤ C.n := by
    rw [abs_mul, hσ1, one_mul, ← hk₁]
    split
    · rw [abs_neg, Nat.abs_cast]; omega
    · rw [Nat.abs_cast]; omega
  have := (hg _ _ _ _ _ _ _ hH hP hZ).2 b₀ b₁ (halves_le a h).1 (halves_le a h).2
  rwa [halves, ← mul_zsmul, ← add_zsmul, mul_assoc, ← mul_add, e, ← intCast_smul, ← intCast_smul, hxb,
    Int.cast_natCast, ZMod.natCast_zmod_val, add_comm] at this

variable (h g slow) in
/-- The variable-time model of `mul2Prepared`: the second point is read from the input. -/
noncomputable def mul2Prepared (a b PP : Bytes) : Status × Bytes :=
  let H := loadPoint C (PP.drop (2 * C.bytes))
  if H.2 then mul2With (withFallback (preparedSumWith h g H.1) slow) a b (PP.take (2 * C.bytes))
  else (.invalid, zeros (2 * C.bytes))

variable (h g slow) in
/-- The model of `ecdsaVerifyPrepared`. -/
noncomputable def ecdsaVerifyPrepared (sh : Shell C) (rs QQ e : Bytes) : Status :=
  let H := loadPoint C (QQ.drop (2 * C.bytes))
  if H.2 then
    sh.ecdsaVerifyWith (withFallback (preparedSumWith h g H.1) slow) rs (QQ.take (2 * C.bytes)) e
  else .invalid

theorem halfBits_ok : 1 ≤ halfBits C.toParams ∧ 2 ^ halfBits C.toParams ≤ C.n := by
  have := C.bits_large
  unfold halfBits
  exact ⟨by omega, (Nat.pow_le_pow_right two_pos (by omega)).trans C.n_lower.le⟩

/-- A string is trusted exactly if, where both halves are points, the second is `2^h` times the first. -/
theorem trusted_iff {PP : Bytes} : trusted C.toParams PP ↔ ∀ P H,
    C.decodeXY (PP.take (2 * C.bytes)) = some P → C.decodeXY (PP.drop (2 * C.bytes)) = some H →
      H = (2 : ℤ) ^ halfBits C.toParams • P := by
  unfold trusted
  cases hP : C.decodeXY (PP.take (2 * C.bytes)) with
  | none => simp [exec_decodeXY_of_none hP]
  | some P =>
    cases hH : C.decodeXY (PP.drop (2 * C.bytes)) with
    | none => simp [exec_decodeXY_of_none hH]
    | some H =>
      obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some hP
      obtain ⟨B, h3, h4⟩ := exec_decodeXY_of_some hH
      simp only [h1, h3, beq_iff_eq, Option.some.injEq, forall_eq', forall_apply_eq_imp_iff]
      rw [← h2, ← h4, toExec_mul, toExec_injective.eq_iff, ← natCast_zsmul, eq_comm]
      simp

/-- STATUS: The models of `mul2Prepared` and `ecdsaVerifyPrepared` equal their specifications
for all strings in which the second point is `2^h` times the first, given routines that meet their
contracts. The design does not check this, and for another second point nothing is claimed. -/
theorem prepared_eq (hg : IsSum4 (halfBits C.toParams) g) (hs : IsMul2 slow) (sh : Shell C)
    {PP : Bytes} (ht : trusted C.toParams PP) (a b : Bytes) :
    mul2Prepared slow (halfBits C.toParams) g a b PP = Api.mul2Prepared C.toParams a b PP ∧
    (a.length = 2 * C.bytes → ecdsaVerifyPrepared slow (halfBits C.toParams) g sh a PP b =
      Api.ecdsaVerifyPrepared C.toParams a PP b) := by
  have hm := withFallback_isMul2 (preparedSum_isSum2 hg halfBits_ok.1 halfBits_ok.2) hs
  unfold mul2Prepared ecdsaVerifyPrepared Api.mul2Prepared Api.ecdsaVerifyPrepared withPoint
  cases hH : C.decodeXY (PP.drop (2 * C.bytes)) with
  | none => simp [loadPoint, hH, exec_decodeXY_of_none hH]
  | some H =>
    obtain ⟨B, h3, -⟩ := exec_decodeXY_of_some hH
    simp only [loadPoint, hH, h3, Option.isSome_some, ite_true, Option.getD_some, ← mul2With_eq hm]
    refine ⟨?_, fun hl => sh.ecdsaVerifyWith_eq hm hl _ _ ▸ ?_⟩ <;>
      cases hP : C.decodeXY (PP.take (2 * C.bytes))
    · simp [mul2With, loadPoint, hP, finish_invalid]
    · simp only [mul2With, loadPoint, hP, Option.getD_some, trusted_iff.1 ht _ _ hP hH]; rfl
    · simp [ecdsaVerifyWith, loadPoint, hP]
    · simp only [ecdsaVerifyWith, loadPoint, hP, Option.getD_some, trusted_iff.1 ht _ _ hP hH]; rfl

/-- STATUS: A valid point followed by what `mul` writes for `2^h` is trusted, and on it the functions with
a prepared point are specified to give what `mul2` and `ecdsaVerify` give on the point alone. -/
theorem prepare_spec {bs : Bytes} {P : C.Point} (hP : C.decodeXY bs = some P) (a b : Bytes) :
    trusted C.toParams (prepare C.toParams bs) ∧
    Api.mul2Prepared C.toParams a b (prepare C.toParams bs) = Api.mul2 C.toParams a b bs ∧
    Api.ecdsaVerifyPrepared C.toParams a (prepare C.toParams bs) b =
      Api.ecdsaVerify C.toParams a bs b := by
  have hl : bs.length = 2 * C.bytes := by rw [(decodeXY_eq_some_iff.1 hP).2, length_encodeXY]
  have hk : C.scalar (beBytes C.bytes (2 ^ halfBits C.toParams)) = 2 ^ halfBits C.toParams := by
    rw [scalar, beNat_beBytes (halfBits_ok.2.trans_lt C.n_lt_bytes)]; simp
  have h0 : (2 : C.S) ^ halfBits C.toParams • P ≠ 0 :=
    smul_ne_zero (pow_ne_zero _ C.two_ne_zero_S) (decodeXY_eq_some_iff.1 hP).1
  have hH : C.decodeXY ((prepare C.toParams bs).drop (2 * C.bytes)) =
      some ((2 : C.S) ^ halfBits C.toParams • P) := by
    rw [prepare, List.drop_left' hl, api_mul _ hP, hk, result, ite_eq_right h0]
    exact decodeXY_eq_some_iff.2 ⟨h0, rfl⟩
  have ht : (prepare C.toParams bs).take (2 * C.bytes) = bs := List.take_left' hl
  obtain ⟨B, h3, -⟩ := exec_decodeXY_of_some hH
  refine ⟨trusted_iff.2 fun P' H h1 h2 => ?_, ?_, ?_⟩
  · rw [ht, hP] at h1
    rw [hH] at h2
    rw [← Option.some.inj h1, ← Option.some.inj h2, ← intCast_smul]; simp
  · simp only [Api.mul2Prepared, withPoint, h3, ht]
  · simp only [Api.ecdsaVerifyPrepared, h3, ht, Option.isSome_some, ite_true]

/-! ## The equation `s G = R + e A` with half-size scalars -/

/-- A proposal: `v e = u`, or `v e = -u` if `minus`. -/
structure Hint where
  u : ℕ
  v : ℕ
  minus : Bool

/-- The numbers for `A`, `R` and `G`, the point that their sum is compared with, and a mask. -/
structure Setup (C : Curve) where
  good : Bool
  k₀ : ℤ
  k₁ : ℤ
  t : C.S
  target : C.Point

def Hint.sign (x : Hint) : ℤ := if x.minus then -1 else 1

/-- The check of a proposal. -/
def Hint.Good (x : Hint) (e : C.S) : Prop :=
  0 < x.v ∧ x.v < C.n ∧ x.u < C.n ∧ (x.v : C.S) * e = (x.sign * x.u : ℤ)

instance (x : Hint) (e : C.S) : Decidable (x.Good e) := by unfold Hint.Good; infer_instance

/-- `-u`, `-(v - 1)`, `v s`, compared with `R`. -/
def plainSetup (x : Hint) (s e : C.S) (_A R : C.Point) : Setup C :=
  ⟨x.Good e, -(x.sign * x.u), -(x.v - 1), x.v * s, R⟩

/-- The same with odd numbers for `A` and `R`; what is added shows in the target. -/
noncomputable def oddSetup (x : Hint) (s e : C.S) (A R : C.Point) : Setup C :=
  if x.u % 2 = 0 then
    ⟨x.Good e ∧ x.v % 2 = 1, -(x.sign * (x.u + 1)), -x.v, x.v * s, if x.minus then A else -A⟩
  else if x.v % 2 = 0 then plainSetup x s e A R
  else ⟨x.Good e, -(x.sign * x.u), -x.v, x.v * s + 1, C.G⟩

/-- If the mask is set, the numbers are in range and their sum is the target exactly if the equation
holds. -/
def Setup.Sound (x : Setup C) (s e : C.S) (A R : C.Point) : Prop :=
  |x.k₀| ≤ C.n ∧ |x.k₁| ≤ C.n ∧ (x.k₀ • A + x.k₁ • R + x.t • C.G = x.target ↔ s • C.G = R + e • A)

private theorem target_iff {x : Hint} {s e : C.S} (hx : x.Good e) (A R T : C.Point) {S : C.Point}
    (hS : S = T + (x.v : C.S) • (s • C.G - (R + e • A))) : S = T ↔ s • C.G = R + e • A := by
  rw [hS, add_eq_left, smul_eq_zero, sub_eq_zero,
    or_iff_right ((natCast_S_ne_zero_iff hx.2.1).2 hx.1)]

/-- STATUS: Both choices of numbers and target are sound for every proposal that passes the check. -/
theorem setup_sound (x : Hint) (s e : C.S) (A R : C.Point) :
    ((plainSetup x s e A R).good → (plainSetup x s e A R).Sound s e A R) ∧
    ((oddSetup x s e A R).good → (oddSetup x s e A R).Sound s e A R) := by
  have hσ : |x.sign| = 1 := by unfold Hint.sign; split <;> rfl
  have hp : (plainSetup x s e A R).good → (plainSetup x s e A R).Sound s e A R := fun hx => by
    have hx : x.Good e := of_decide_eq_true hx
    obtain ⟨h1, h2, h3, h4⟩ := id hx
    refine ⟨?_, ?_, target_iff hx A R R ?_⟩ <;> simp only [plainSetup]
    · rw [abs_neg, abs_mul, hσ, one_mul, Nat.abs_cast]; omega
    · rw [abs_le]; omega
    · rw [← intCast_smul, ← intCast_smul, Int.cast_neg, ← h4]; push_cast; module
  refine ⟨hp, ?_⟩
  unfold oddSetup
  split_ifs with hu hm hv
  any_goals exact hp
  all_goals
    intro hx
    have hx : x.Good e := by first | exact (of_decide_eq_true hx).1 | exact of_decide_eq_true hx
    obtain ⟨h1, h2, h3, h4⟩ := id hx
    refine ⟨?_, by simp only [abs_neg, Nat.abs_cast]; omega, target_iff hx A R _ ?_⟩
  · simp only [abs_neg, abs_mul, hσ, one_mul]; rw [abs_le]; omega
  · simp only [mul_add, neg_add, add_zsmul, ← intCast_smul, Int.cast_neg, ← h4]
    simp only [Hint.sign, hm]; push_cast; module
  · simp only [abs_neg, abs_mul, hσ, one_mul]; rw [abs_le]; omega
  · simp only [mul_add, neg_add, add_zsmul, ← intCast_smul, Int.cast_neg, ← h4]
    simp only [Hint.sign, hm]; push_cast; module
  · simp only [abs_neg, abs_mul, hσ, one_mul, Nat.abs_cast]; omega
  · simp only [← intCast_smul, Int.cast_neg, ← h4]; push_cast; module

open Classical in
/-- The verdict of the fast routine; `none` is "undecided". -/
noncomputable def halfEquation (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
    (x : Setup C) (A R : C.Point) : Option Bool :=
  let o := g x.k₀ x.k₁ (x.t.val % 2 ^ h : ℕ) (x.t.val / 2 ^ h : ℕ) x.good A R
  if o.2.2 = 0 then none else some (IsJac x.target o.1 o.2.1 o.2.2)

theorem halfEquation_sound (hg : IsSum4 h g) {x : Setup C} {s e : C.S} {A R : C.Point} (hA : A ≠ 0)
    (hR : R ≠ 0) (hx : x.good → x.Sound s e A R) {b : Bool} (hb : halfEquation h g x A R = some b) :
    b = true ↔ s • C.G = R + e • A := by
  classical
  simp only [halfEquation] at hb
  split at hb
  · cases hb
  rename_i hZ
  obtain ⟨hgood, hJ⟩ := hg _ _ _ _ _ _ _ hA hR hZ
  obtain ⟨h0, h1, h2⟩ := hx hgood
  replace hJ := hJ h0 h1 (halves_le _ h).1 (halves_le _ h).2
  rw [halves, ← intCast_smul (x.t.val : ℤ), Int.cast_natCast, ZMod.natCast_zmod_val] at hJ
  rw [← Option.some.inj hb, decide_eq_true_eq, ← h2]
  exact ⟨fun hT => hJ.ofJac_eq.symm.trans hT.ofJac_eq, fun e => e ▸ hJ⟩

/-- A way to set up the equation that is sound for all inputs: `plainSetup` or `oddSetup` after any
function that makes proposals. -/
def SoundSetup (su : C.S → C.S → C.Point → C.Point → Setup C) : Prop :=
  ∀ s e A R, (su s e A R).good → (su s e A R).Sound s e A R

theorem soundSetup (hint : C.S → Hint) :
    SoundSetup (fun s e => plainSetup (hint e) s e) ∧ SoundSetup fun s e => oddSetup (hint e) s e :=
  ⟨fun s e A R => (setup_sound _ s e A R).1, fun s e A R => (setup_sound _ s e A R).2⟩

variable {su : C.S → C.S → C.Point → C.Point → Setup C}

variable (h g su slow) in
open Classical in
/-- The check of `s G = R + e A`, by the complete sum where the fast one is inconclusive. -/
noncomputable def halfCheck (s e : C.S) (A R : C.Point) : Bool :=
  (halfEquation h g (su s e A R) A R).getD (!(slow s (-e) A).2 && (slow s (-e) A).1 = R)

/-- STATUS: The check with half-size scalars and its fallback decides `s G = R + e A` for all scalars,
all finite points and every proposal for the short pair. -/
theorem halfCheck_iff (hg : IsSum4 h g) (hu : SoundSetup su) (hs : IsMul2 slow) (s e : C.S)
    {A R : C.Point} (hA : A ≠ 0) (hR : R ≠ 0) :
    halfCheck slow h g su s e A R = true ↔ s • C.G = R + e • A := by
  unfold halfCheck
  cases hb : halfEquation h g (su s e A R) A R with
  | some b => exact halfEquation_sound hg hA hR (hu s e A R) hb
  | none =>
    obtain ⟨h1, h2⟩ := hs s (-e) A hA
    have e1 : s • C.G = R + e • A ↔ s • C.G + (-e) • A = R := by
      rw [neg_smul, add_neg_eq_iff_eq_add]
    rw [Option.getD_none, e1, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h1,
      decide_eq_true_eq]
    exact ⟨fun h => h2 h.1 ▸ h.2, fun h => ⟨h ▸ hR, (h2 (h ▸ hR)).trans h⟩⟩

variable (h g su slow) in
/-- `u₁ G + u₂ P` by a guess: the point with x-coordinate `r` and even `y`, if the half-size equation
confirms it. The method takes `n - u₂` for `-u₂`; there `u₂` is not zero. -/
noncomputable def guessEven (r : Bytes) (u₁ u₂ : C.S) (P : C.Point) : C.Point × Bool :=
  match C.decodeC (2 :: r) with
  | some T => if halfEquation h g (su u₁ (-u₂) P T) P T = some true then (T, false) else slow u₁ u₂ P
  | none => slow u₁ u₂ P

/-- STATUS: The model of ECDSA verification that first tries the point with x-coordinate `r` and even `y`
equals the specification of `ecdsaVerify` for all strings with a signature of `2 L` bytes, given
routines that meet their contracts. -/
theorem ecdsaVerifyEven_eq (hg : IsSum4 h g) (hu : SoundSetup su) (hs : IsMul2 slow) (sh : Shell C)
    {rs : Bytes} (hl : rs.length = 2 * C.bytes) (Q e : Bytes) :
    sh.ecdsaVerifyWith (guessEven slow h g su (rs.take C.bytes)) rs Q e =
      Api.ecdsaVerify C.toParams rs Q e := by
  refine sh.ecdsaVerifyWith_eq (fun a b P hP => ?_) hl Q e
  unfold guessEven
  split
  · rename_i T hT
    have hT0 := (decodeC_eq_some_iff.1 hT).1
    split
    · rename_i hb
      have := (halfEquation_sound hg hP hT0 (hu _ _ _ _) hb).1 rfl
      have e1 : a • C.G + b • P = T := by rw [this]; module
      rw [e1]
      exact ⟨by simp [hT0], fun _ => rfl⟩
    · exact hs a b P hP
  · exact hs a b P hP

variable (h g su slow) in
/-- The model of `schnorrCheck` and `schnorrCheckXY`, for a key that has been decoded. -/
noncomputable def schnorrCheck (key : Option C.Point) (s e R : Bytes) : Status :=
  match key, C.decodeC R with
  | some A, some R =>
    if beNat s < C.n ∧ halfCheck slow h g su (C.scalar s) (C.scalar e) A R then .ok else .invalid
  | _, _ => .invalid

private theorem schnorrCheck_with (hg : IsSum4 h g) (hu : SoundSetup su) (hs : IsMul2 slow)
    {key : Option C.Point}
    {key' : Option (ℕ × ℕ)} (hk : key.map C.toExec = key'.map some) (s e R : Bytes) :
    schnorrCheck slow h g su key s e R = schnorrCheckWith C.toParams key' s e R := by
  have hR := decodeC_refines (C := C) R
  unfold schnorrCheck schnorrCheckWith
  cases key <;> cases key' <;> cases h : C.decodeC R <;> cases h' : Exec.decodeC C.toParams R <;>
    simp only [h, h', Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hk hR ⊢
  rename_i A A' P P'
  have hA : A ≠ 0 := fun h0 => by simp [h0] at hk
  have hP : P ≠ 0 := fun h0 => by simp [h0] at hR
  simp only [halfCheck_iff hg hu hs _ _ hA hP]
  rw [← hk, ← hR, exec_mul_scalar, toExec_add, ← toExec_G, toExec_mul, ← natCast_smul]
  simp only [toExec_injective.eq_iff, scalar]
  congr

/-- STATUS: The models of `schnorrCheck` and `schnorrCheckXY` equal their specifications for all
strings and every proposal for the short pair, given routines that meet their contracts. -/
theorem schnorrCheck_eq (hg : IsSum4 h g) (hu : SoundSetup su) (hs : IsMul2 slow) (s e A R : Bytes) :
    schnorrCheck slow h g su (C.decodeC A) s e R = Api.schnorrCheck C.toParams s e A R ∧
    schnorrCheck slow h g su (C.decodeXY A) s e R = Api.schnorrCheckXY C.toParams s e A R :=
  ⟨schnorrCheck_with hg hu hs (decodeC_refines A) s e R,
    schnorrCheck_with hg hu hs (decodeXY_refines A) s e R⟩

/-! ## All together -/

variable (f g su) in
/-- The models of the seven functions for public inputs equal their specifications on bytes. -/
def PublicApi (sh : Shell C) : Prop := ∀ a b P R : Bytes,
  let h := halfBits C.toParams
  mul2With (withFallback f sh.jacMul2) a b P = Api.mul2 C.toParams a b P ∧
  schnorrCheck sh.jacMul2 h g su (C.decodeC P) a b R = Api.schnorrCheck C.toParams a b P R ∧
  schnorrCheck sh.jacMul2 h g su (C.decodeXY P) a b R = Api.schnorrCheckXY C.toParams a b P R ∧
  (trusted C.toParams P →
    mul2Prepared sh.jacMul2 h g a b P = Api.mul2Prepared C.toParams a b P) ∧
  (a.length = 2 * C.bytes →
    sh.ecdsaVerifyWith (withFallback f sh.jacMul2) a P b = Api.ecdsaVerify C.toParams a P b ∧
    sh.ecdsaVerifyWith (guessEven sh.jacMul2 h g su (a.take C.bytes)) a P b =
      Api.ecdsaVerify C.toParams a P b ∧
    (trusted C.toParams P → ecdsaVerifyPrepared sh.jacMul2 h g sh a P b =
      Api.ecdsaVerifyPrepared C.toParams a P b))

/-- STATUS: Given fast sums, complete sums and an inversion modulo `n` that meet their contracts, and
a sound choice of half-size numbers (two are proved), the variable-time models of `mul2`, `ecdsaVerify`,
`ecdsaVerify` with a guess of an even `y`, `schnorrCheck`, `schnorrCheckXY`, `mul2Prepared` and
`ecdsaVerifyPrepared` equal their specifications for all strings, with ECDSA signatures of `2 L` bytes
and, for the last two, a second point that is `2^h` times the first. -/
theorem publicApi (hf : IsSum2 f) (hg : IsSum4 (halfBits C.toParams) g) (hu : SoundSetup su)
    (sh : Shell C) : PublicApi f g su sh := fun a b P R =>
  have hs := sh.jacMul2_isMul2
  ⟨mul2Vartime_eq hf sh a b P, (schnorrCheck_eq hg hu hs a b P R).1,
    (schnorrCheck_eq hg hu hs a b P R).2, fun ht => (prepared_eq hg hs sh ht a b).1,
    fun hl => ⟨ecdsaVerifyVartime_eq hf sh hl P b, ecdsaVerifyEven_eq hg hu hs sh hl P b,
      fun ht => (prepared_eq hg hs sh ht a b).2 hl⟩⟩

open Exec.Schnorr in
/-- STATUS: A Schnorr signature is accepted by the verifier of the scheme exactly if it has the right
length and `schnorrCheck` says OK for its two parts, the key and the challenge. -/
theorem verify_iff_schnorrCheck (S : Suite) (pk ctx m sig : Bytes) :
    verify C.toParams S pk ctx m sig = true ↔ sig.length = 2 * C.bytes + 1 ∧
      Api.schnorrCheck C.toParams (sig.drop (C.bytes + 1))
        (beBytes C.bytes (challenge C.toParams S (sig.take (C.bytes + 1)) pk ctx m)) pk
        (sig.take (C.bytes + 1)) = .ok := by
  have hc := Curve.Schnorr.challenge_lt (C := C) (S := S) (sig.take (C.bytes + 1)) pk ctx m
  rw [Curve.Schnorr.verify_eq_verifyDecoded]
  unfold Api.schnorrCheck schnorrCheckWith
  simp only [verifyDecoded, parse, beNat_beBytes (hc.trans C.n_lt_bytes), Nat.mod_eq_of_lt hc]
  by_cases hl : sig.length = 2 * C.bytes + 1 <;> by_cases hs : beNat (sig.drop (C.bytes + 1)) < C.n <;>
    cases Exec.decodeC C.toParams pk <;> cases Exec.decodeC C.toParams (sig.take (C.bytes + 1)) <;>
    simp [hl, hs]

end NistP.Vartime
