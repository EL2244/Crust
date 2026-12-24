import NistP.Models.Vartime.P384IfmaApi
import NistP.Models.Vartime.P384LanesApi

/-!
# The functions for public inputs in vector lanes on P-384

The field-level models of the variable-time sums (`NistP.Models.Vartime`) are put under the models on
bytes of `NistP.Protocol.VartimeApi`, as `NistP.Protocol.VartimeTables` does for the plain
and the signed design. All five designs recode the half-size numbers by themselves and want those for the
caller's points odd (`oddSetup`). For `a G + b P`, the one in two IFMA lanes sums a checked list of steps and the others
recode by themselves. The complete sums and the inversions are assumed right; decoding, the last
conversion and the comparisons are in the group.

A sum may give up (`Z = 0`), and then the complete sum decides. The statements here also hold for sums
that always give up; `NistP.Protocol.RareSteps`, `RareIfma384` and `RareDoubles384` bound how often the models do.
No code is tied to these models here.
-/
namespace NistP.Vartime
open Curve Shell Api Models.Vartime Models.P384Avx512f

/-- Steps that pass the check for some tables pass it for larger ones. -/
theorem checkSteps.mono {sizes sizes' : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (hl : sizes'.length = sizes.length) (hs : ∀ t, sizes.getD t 0 ≤ sizes'.getD t 0)
    (h : checkSteps sizes ks steps) : checkSteps sizes' ks steps := by
  simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hl] at h ⊢
  exact ⟨⟨h.1.1, fun s m => (h.1.2 s m).trans_le (hs _)⟩, h.2⟩

/-- Without a table for `2^h G`. -/
theorem checkSteps.withH {a b c d : ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps [a, b, c, 0] ks steps) : checkSteps [a, b, c, d] ks steps :=
  checkSteps.mono (sizes := [a, b, c, 0]) rfl
    (fun | 0 | 1 | 2 | _ + 4 => le_rfl | 3 => Nat.zero_le _) h

/-- `r'` is inconclusive, or it is `r` in another scale. -/
def Refines {C : Curve} (r' r : Fast C) : Prop :=
  r'.2.2 = 0 ∨ ∃ t, r' = (r.1 * t ^ 2, r.2.1 * t ^ 3, r.2.2 * t)

theorem Refines.refl {C : Curve} (r : Fast C) : Refines r r := .inr ⟨1, by simp⟩

private theorem Refines.isJac {C : Curve} {r' r : Fast C} (h : Refines r' r) (hz : r'.2.2 ≠ 0) :
    r.2.2 ≠ 0 ∧ ∀ {P}, IsJac P r.1 r.2.1 r.2.2 → IsJac P r'.1 r'.2.1 r'.2.2 := by
  obtain ⟨t, rfl⟩ := h.resolve_left hz
  exact ⟨left_ne_zero_of_mul hz, fun ⟨_, x, y, a, eX, eY⟩ =>
    ⟨hz, x, y, a, by simp only [eX]; ring, by simp only [eY]; ring⟩⟩

/-- STATUS: A routine that gives up more often than one that meets the contract for sums of two or of
four multiples, or that scales its results, meets the contract too. -/
theorem isSum_of_refines {C : Curve} {h : ℕ} :
    (∀ {f f'}, IsSum2 (C := C) f → (∀ a b P, Refines (f' a b P) (f a b P)) → IsSum2 f') ∧
    ∀ {g g'}, IsSum4 (C := C) h g →
      (∀ k₀ k₁ k₂ k₃ m P Q, Refines (g' k₀ k₁ k₂ k₃ m P Q) (g k₀ k₁ k₂ k₃ m P Q)) → IsSum4 h g' :=
  ⟨fun hf e a b P hP hz => let r := (e a b P).isJac hz; r.2 (hf a b P hP r.1),
    fun hg e k₀ k₁ k₂ k₃ m P Q hP hQ hz =>
      let r := (e k₀ k₁ k₂ k₃ m P Q).isJac hz
      (hg k₀ k₁ k₂ k₃ m P Q hP hQ r.1).imp_right fun j a b c d => r.2 (j a b c d)⟩

private theorem odd384 {f g} (hf : IsSum2 f) (hg : IsSum4 192 g) (hint : P384.S → Hint)
    (sh : Shell P384) : PublicApi f g (fun s e => oddSetup (hint e) s e) sh :=
  publicApi (C := P384) hf ((by decide : 192 = halfBits P384.toParams) ▸ hg) (soundSetup hint).2 sh

/-- The loop in two IFMA lanes over at most 120 steps on 32 odd multiples of `P` and 256 of `G`. -/
def p384Ifma128Steps (recode : List ℤ → List PosStep) : Summer P384 192 where
  sizes := [32, 0, 256, 0]
  most := 120
  top := 384
  recode := recode
  core steps P Q := P384Ifma128.coreSum false (coords P) (coords Q) (P384Ifma128.pair 0)
    (P384Ifma128.pair 1) 3⁻¹ 4⁻¹ steps
  core_sound steps P₀ P₁ h₀ h₁ hl hp hs := (P384Ifma128.summer false 384 recode).core_sound
    steps P₀ P₁ h₀ h₁ hl hp (hs.imp_right fun ⟨ks, h⟩ => ⟨ks, checkSteps.withH h⟩)

def p384Ifma128Four (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P384.Point) : Fast P384 :=
  P384Ifma128.Half.coreHalf P384Ifma128.Half.pair 3⁻¹ 4⁻¹ k₀ k₁ k₂ k₃ good (coords P) (coords Q)

variable (hint : P384.S → Hint) (sh : Shell P384)

/-- STATUS: P-384, two IFMA lanes: with the field-level models of the two variable-time sums and the stored constant
tables, the models of the seven functions for public inputs equal
their specifications, for any recoder and any proposals for short pairs, given complete sums and an
inversion modulo `n`, ECDSA signatures of `2 L` bytes and, for prepared points, a second point that is
`2^192` times the first. -/
theorem p384Ifma128_publicApi (recode : List ℤ → List PosStep) :
    PublicApi (p384Ifma128Steps recode).sum2 p384Ifma128Four
      (fun s e => oddSetup (hint e) s e) sh :=
  odd384 (Summer.isSum _).1 P384Ifma128.isSum4 hint sh

open P384Ifma256 in
/-- STATUS: P-384, four IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums and the
stored tables of `G`, given routines that make right tables of the caller's points
(`NistP.Protocol.VartimeIfma256Tables` has them). -/
theorem p384Ifma256_publicApi {tab : P384.Point → ℕ → ℕ → P384.F × P384.F} {p q : P384.Point → P384.F}
    (hT : ∀ P ≠ 0, ∀ j < 4, P384Ifma256.Holds (partTeeth j 0) P (tab P j) (p P * q P))
    {tab' : P384.Point → P384.Point → ℕ → ℕ → P384.F × P384.F}
    {p' q' : P384.Point → P384.Point → P384.F}
    (hT' : ∀ P ≠ 0, ∀ Q ≠ 0, ∀ j < 4,
      P384Ifma256.Holds (halfTeeth (j % 2) 0) (both P Q (j / 2)) (tab' P Q j) (p' P Q * q' P Q)) :
    PublicApi
      (fun a b P => triple
        (P384Ifma256.coreMul2 (tab P) (entryAt (wordTables mul2Words 2)) (p P) (q P) a.val b.val))
      (fun k₀ k₁ k₂ k₃ good P Q => guarded (· ≤ P384.n)
        (P384Ifma256.coreHalf (tab' P Q) (entryAt (wordTables halfWords 2)) (p' P Q) (q' P Q))
        k₀ k₁ k₂ k₃ good)
      (fun s e => oddSetup (hint e) s e) sh :=
  odd384 (ifma256_isSum2 hT) (ifma256_isSum4 hT') hint sh

open P384Ifma256 in
/-- Right tables exist for every finite point, so the hypotheses can be met. -/
example {P : P384.Point} (hP : P ≠ 0) (j : ℕ) :
    (j < 4 → ∃ T, Holds (partTeeth j 0) P T 1) ∧ (j < 2 → ∃ T, Holds (halfTeeth j 0) P T 1) := by
  have ex {t} (h : ∀ i < 2 ^ t.1.length, ¬ (P384.n : ℤ) ∣ (tableOf t.1 t.2).entry i) :
      ∃ T, Holds t P T 1 :=
    ⟨fun i => coords ((tableOf t.1 t.2).entry i • P), fun i hi => ⟨_, _, isAff_coords (by
      rw [Ne, P384.primeExponent.zsmul_eq_zero_iff, not_or]; exact ⟨h i hi, hP⟩),
      one_ne_zero, by simp, by simp⟩⟩
  refine ⟨fun hj => ex ?_, fun hj => ex ?_⟩ <;> interval_cases j <;> decide +kernel

section
open P384Ifma512

def p384Ifma512Two (a b : P384.S) (P : P384.Point) : Fast P384 :=
  P384Ifma512.coreMul2 pair a.val b.val (coords P).1 (coords P).2

def p384Ifma512Four (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P384.Point) : Fast P384 :=
  coreHalf pair (fun i => ([k₀, k₁, k₂, k₃].getD i 0).natAbs) (fun i => [k₀, k₁, k₂, k₃].getD i 0 < 0)
    good (coords P) (coords Q)

/-- STATUS: P-384, eight IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums and the
stored tables. -/
theorem p384Ifma512_publicApi :
    PublicApi p384Ifma512Two p384Ifma512Four (fun s e => oddSetup (hint e) s e) sh :=
  odd384 isSum2 isSum4 hint sh

end

def p384Avx2Two (a b : P384.S) (P : P384.Point) : Fast P384 :=
  triple (P384Avx2.coreMul2 (entryAt (doubleTables P384Avx2.mul2Words 2)) a.val b.val (coords P).1
    (coords P).2)

def p384Avx2Four (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P384.Point) : Fast P384 :=
  guarded (fun _ => True) (P384Avx2.Half.coreHalf (both (coords P) (coords Q)) 3⁻¹
    (entryAt (doubleTables P384Avx2.halfWords 2))) k₀ k₁ k₂ k₃ good

/-- STATUS: P-384, four lanes of doubles: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums and the
stored tables. -/
theorem p384Avx2_publicApi :
    PublicApi p384Avx2Two p384Avx2Four (fun s e => oddSetup (hint e) s e) sh :=
  odd384 avx2_isSum2 avx2_isSum4 hint sh

def p384Avx512fTwo (a b : P384.S) (P : P384.Point) : Fast P384 :=
  triple (coreMul2 2⁻¹ (entryAt (doubleTables sumsWords 4)) a.val b.val (coords P).1 (coords P).2)

def p384Avx512fFour (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P384.Point) : Fast P384 :=
  guarded (halfSigns · < 2 ^ 384) (fun k m w => Half.coreHalf 2⁻¹ (entryAt (doubleTables oddWords 2))
    k m w (both (coords P) (coords Q))) k₀ k₁ k₂ k₃ good

/-- STATUS: P-384, eight lanes of doubles: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums and the
stored tables. -/
theorem p384Avx512f_publicApi :
    PublicApi p384Avx512fTwo p384Avx512fFour (fun s e => oddSetup (hint e) s e) sh :=
  odd384 avx512f_isSum2 avx512f_isSum4 hint sh

end NistP.Vartime
