import NistP.Protocol.VartimeBackends521
import NistP.Models.Vartime.P521Ifma128
import NistP.Models.Vartime.P521Ifma256Net
import NistP.Models.Vartime.P521Avx512fHalfChecked
import NistP.Models.Vartime.P521Avx512fTable

/-!
# The designs for P-521 that have a variable-time sum for half-size numbers only

The designs in two and four IFMA lanes and in eight lanes of doubles compute `mul2` and `ecdsaVerify` by the complete sum; here
this is a fast routine that never decides. The first sums a checked list of steps, the other two recode
by themselves, with odd numbers for the caller's points.
How often the first and the third give up is bounded in `NistP.Protocol.RareSteps` and `RareLanes521`. No code is tied to these models here.
-/
set_option exponentiation.threshold 600

set_option maxRecDepth 100000

namespace NistP.Vartime
open Curve Shell Api Models.Vartime

/-- No fast routine. -/
def never {C : Curve} (_ _ : C.S) (_ : C.Point) : Fast C := (0, 0, 0)

theorem never_isSum2 {C : Curve} : IsSum2 (never (C := C)) := fun _ _ _ _ h => absurd rfl h

/-- With it the models are those over the complete sum alone. -/
theorem withFallback_never {C : Curve} (slow : C.S → C.S → C.Point → C.Point × Bool) :
    withFallback never slow = slow := by
  funext a b P; simp [withFallback, never]

variable (hint : P521.S → Hint) (sh : Shell P521)

/-! ## Two IFMA lanes -/

/-- At most 176 steps on 16 odd multiples of each of two points, 128 of `G` and 64 of `2^260 G`. -/
def p521Ifma128Steps (recode : List ℤ → List PosStep) : Summer P521 260 :=
  .ofCoords [16, 16, 128, 64] 176 521 recode
    (fun p q => P521Ifma128.coreSum (·⁻¹) p q (P521Ifma128.pair 0) (P521Ifma128.pair 1) 18⁻¹ true)
    (fun _ _ => by simp [P521Ifma128.coreSum])
    fun h₀ h₁ hs => P521Ifma128.coreSum_shipped
      (mul_inv_cancel₀ (by exact_mod_cast P521.natCast_ne_zero (m := 18) (by omega) (by norm_num)))
      (fun _ => inv_mul_cancel₀) h₀ (fun _ => h₁) hs

/-- STATUS: P-521, two IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, `mul2` and `ecdsaVerify` being the complete sum, for a routine that
returns the results of the field-level model of the variable-time sum or gives up, with any recoder and
the stored tables.

Remark: the method guesses carries, and gives up where a guess was wrong. -/
theorem p521Ifma128_publicApi (recode : List ℤ → List PosStep) {g} (hg : ∀ k₀ k₁ k₂ k₃ m P Q,
      Refines (g k₀ k₁ k₂ k₃ m P Q) ((p521Ifma128Steps recode).sum4 k₀ k₁ k₂ k₃ m P Q)) :
    PublicApi never g (fun s e => plainSetup (hint e) s e) sh :=
  publicApi521 never_isSum2 (isSum_of_refines.2 (Summer.isSum _).2 hg) (soundSetup hint).1 sh

theorem isJac_fastOf {P : P521.Point} :
    ∀ {l : List P521.F}, Link.uncurry 3 (Rep.jac P) l → IsJac P (fastOf l).1 (fastOf l).2.1 (fastOf l).2.2
  | [_, _, _], h => isJac_of_rep h
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => h.elim

/-! ## Eight lanes of doubles -/

section
open P521Avx512f

/-- The number whose `m + 1` bits are the signs of the odd number `k`. -/
def signsOf (m : ℕ) (k : ℤ) : ℕ := (k / 2 + 2 ^ m).toNat

/-- The tests, the recoding, and the sum; the number for `G` is made odd by adding `n`. -/
def p521Avx512fFour (tab : ℤ → P521.F × P521.F) (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P521.Point) :
    Fast P521 :=
  let t := k₂ + k₃ * 2 ^ 260
  let x := signsOf 529 (if t % 2 = 1 then t else t + P521.n)
  if good ∧ (k₀ % 2 = 1 ∧ k₁ % 2 = 1) ∧ ∀ k ∈ [k₀, k₁, k₂, k₃], k.natAbs < 2 ^ 264 then
    fastOf (Model.coreHalf tab [signsOf 264 k₀, signsOf 264 k₁, (x % 2 ^ 265 : ℕ), (x / 2 ^ 265 : ℕ),
      (coords P).1, (coords P).2, (coords Q).1, (coords Q).2])
  else (0, 0, 0)

/-- `tab m` has the coordinates of `m G` for `m = d + 2^265 e` with odd `d`, `e` below 32 in size. -/
def IsDigitTable (tab : ℤ → P521.F × P521.F) : Prop := ∀ u w : ℕ,
  let m : ℤ := 2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31)
  IsAff (m • P521.G) (tab m).1 (tab m).2

theorem p521Avx512f_isSum4 {tab : ℤ → P521.F × P521.F} (ht : IsDigitTable tab) :
    IsSum4 260 (p521Avx512fFour tab) := fun k₀ k₁ k₂ k₃ good P Q hP hQ hz => by
  simp only [p521Avx512fFour] at hz ⊢
  generalize hT : (if (k₂ + k₃ * 2 ^ 260) % 2 = 1 then k₂ + k₃ * 2 ^ 260
    else k₂ + k₃ * 2 ^ 260 + P521.n) = T at hz ⊢
  split at hz
  swap; · exact absurd rfl hz
  rename_i g
  rw [ite_eq_left g]
  obtain ⟨hg, ⟨o₀, o₁⟩, hk⟩ := g
  refine ⟨hg, fun _ _ _ _ => ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hk
  have n1 : 2 ^ 265 < P521.n ∧ P521.n < 2 ^ 521 ∧ P521.n % 2 = 1 := by decide +kernel
  have hTs : T % 2 = 1 ∧ -2 ^ 525 < T ∧ T < 2 ^ 525 := by rw [← hT]; split <;> omega
  have hG : T • P521.G = (k₂ + k₃ * 2 ^ 260) • P521.G := by
    rw [← hT]; split
    · rfl
    · rw [add_zsmul _ _ (P521.n : ℤ), P521.primeExponent.zsmul_eq_zero_iff.2 (.inl dvd_rfl), add_zero]
  have v {y : ℕ} (h : y < 2 ^ 265) : (y : P521.F).val = y := val_of_lt (by omega)
  have b₀ : signsOf 264 k₀ < 2 ^ 265 := by unfold signsOf; omega
  have b₁ : signsOf 264 k₁ < 2 ^ 265 := by unfold signsOf; omega
  have b₂ : signsOf 529 T % 2 ^ 265 < 2 ^ 265 := Nat.mod_lt _ (by positivity)
  have b₃ : signsOf 529 T / 2 ^ 265 < 2 ^ 265 := by unfold signsOf; omega
  have := Model.coreHalf_correct tab ht ((v b₀).trans_lt b₀) ((v b₁).trans_lt b₁) ((v b₂).trans_lt b₂)
    ((v b₃).trans_lt b₃) (isAff_coords hP) (isAff_coords hQ) hz
  rw [v b₀, v b₁, v b₂, v b₃, signed_odd o₀ (by unfold signsOf; omega),
    signed_odd o₁ (by unfold signsOf; omega), signed_long hTs.1 (by unfold signsOf; omega), hG] at this
  exact isJac_fastOf this

/-- STATUS: P-521, eight lanes of doubles: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, `mul2` and `ecdsaVerify` being the complete sum, with the stored steps
and the stored table. -/
theorem p521Avx512f_publicApi :
    PublicApi never (p521Avx512fFour (entryOf stored)) (fun s e => oddSetup (hint e) s e) sh :=
  publicApi521 never_isSum2 (p521Avx512f_isSum4 table_ok) (soundSetup hint).2 sh

end

/-! ## Four IFMA lanes -/

section
open P521Ifma256 Link Arith.Net

instance (k : ℕ) : Decidable (P521Ifma256.Short k) := by unfold P521Ifma256.Short; infer_instance

/-- The tests, the multiple of `G` by `base`, and the model, which gets the two signs as bits of a word. -/
def p521Ifma256Four (base : ℕ → Fast P521) (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P521.Point) : Fast P521 :=
  let B := base (k₂ + k₃ * 2 ^ 260).toNat
  if good ∧ Short k₀.natAbs ∧ Short k₁.natAbs ∧ Halves k₂ k₃ then
    fastOf (Model.coreHalf [k₀.natAbs, k₁.natAbs, (coords P).1, (coords P).2, (coords Q).1, (coords Q).2,
      B.1, B.2.1, B.2.2, ((decide (k₀ < 0)).toNat + 2 * (decide (k₁ < 0)).toNat : ℕ)])
  else (0, 0, 0)

variable {base : ℕ → Fast P521}

theorem p521Ifma256_isSum4
    (hb : ∀ t < P521.n, 0 < t → Rep.jac (t • P521.G) (base t).1 (base t).2.1 (base t).2.2) :
    IsSum4 260 (p521Ifma256Four base) := fun k₀ k₁ k₂ k₃ good P Q hP hQ hz => by
  simp only [p521Ifma256Four] at hz ⊢
  split at hz
  swap; · exact absurd rfl hz
  rename_i g
  rw [ite_eq_left g]
  obtain ⟨hg, h₀, h₁, -, -, h₂, h₃⟩ := g
  refine ⟨hg, fun _ _ _ _ => ?_⟩
  have n1 : 2 ^ 265 < P521.n := by decide +kernel
  have v₀ := val_of_lt (h₀.1.trans n1)
  have v₁ := val_of_lt (h₁.1.trans n1)
  have v (a b : Bool) : let w := ((a.toNat + 2 * b.toNat : ℕ) : P521.F).val
      w.testBit 0 = a ∧ w.testBit 1 = b := by
    rw [val_of_lt (lt_trans (by cases a <;> cases b <;> decide +kernel) n1)]
    cases a <;> cases b <;> decide
  have hB := hb (k₂ + k₃ * 2 ^ 260).toNat (by omega) (by omega)
  have := Model.coreHalf_correct (v₀.symm ▸ h₀) (v₁.symm ▸ h₁) (isAff_coords hP) (isAff_coords hQ) hB hz
  rw [v₀, v₁, (v _ _).1, (v _ _).2, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, sgn_natAbs,
    sgn_natAbs, ← natCast_zsmul, Int.toNat_of_nonneg h₂.le, add_comm] at this
  exact isJac_fastOf this

/-- STATUS: P-521, four IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, `mul2` and `ecdsaVerify` being the complete sum, with the stored steps
for the default order, given a right multiplication of `G`. -/
theorem p521Ifma256_publicApi
    (hb : ∀ t < P521.n, 0 < t → Rep.jac (t • P521.G) (base t).1 (base t).2.1 (base t).2.2) :
    PublicApi never (p521Ifma256Four base) (fun s e => oddSetup (hint e) s e) sh :=
  publicApi521 never_isSum2 (p521Ifma256_isSum4 hb) (soundSetup hint).2 sh

end

end NistP.Vartime
