import NistP.Models.Common.Words
import NistP.Spec.P521

/-! # P-521, AVX-512F design, variable time: the stored table of multiples of `G` -/
set_option exponentiation.threshold 600

namespace NistP.Models.Vartime.P521Avx512f
open Isa NistP.Word NistP.Sched

asm_words tableWords "tables/P521Avx512f.S" "table"

/-- The places of the eleven limbs, and the end. -/
def place (i : Nat) : Nat := (521 * i + 10) / 11

/-- Where the limbs of `x` and of `y` stand in a row of 17 words: in the low bits of one word, or in the top 16 bits
of three. -/
def fields : List (List (List Nat)) :=
  [[[0], [1], [2], [3], [4], [0, 1, 2], [5], [6], [3, 4, 5], [7], [8]],
    [[9], [10], [9, 10, 11], [11], [12], [12, 13, 14], [13], [14], [15, 16, 8], [15], [16]]]

def limb (r : List W) (i : Nat) : List Nat → Nat
  | [j] => (r.getD j 0).toNat % 2 ^ (place (i + 1) - place i)
  | l => sumTo (fun k => (r.getD (l.getD k 0) 0).toNat / 2 ^ 48 * 2 ^ (16 * k)) 3

def coordinate (r : List W) (c : Nat) : Int :=
  (sumTo (fun i => limb r i ((fields.getD c []).getD i []) * 2 ^ place i) 11 : Nat)

def stored : List (Int × Int) := (rows 17 512 tableWords).map fun r => (coordinate r 0, coordinate r 1)

/-- Each limb is stored with half its range added. -/
def centred : Scale :=
  let b : Int := -(sumTo (fun i => 2 ^ (place (i + 1) - 1)) 11 : Nat)
  ⟨1, b, 1, b⟩

/-- `2 ^ 269 ± 1 ± .. ± 16 ± 2 ^ 265 ± .. ± 2 ^ 268`. -/
def teeth : Table := ⟨2 ^ 269, [1, 2, 4, 8, 16, 2 ^ 265, 2 ^ 266, 2 ^ 267, 2 ^ 268]⟩

theorem stored_check : areCombs params521 centred (params521.gx, params521.gy) [teeth] [stored] = true := by
  decide +kernel

/-- The row for `± m`: the signs of the lower teeth as bits, five from the first digit and four from the second. The
method takes them from the bits of the digits, complemented if the top bit is clear. -/
def rowOf (m : ℤ) : ℕ :=
  let y := (m.natAbs + 31 + 31 * 2 ^ 265) / 2
  y % 2 ^ 265 + 32 * (y / 2 ^ 265 - 16)

theorem rowOf_spec : ∀ u < 32, ∀ w < 32, let m : ℤ := 2 * (u : ℕ) - 31 + 2 ^ 265 * (2 * (w : ℕ) - 31)
    rowOf m < 512 ∧ teeth.entry (rowOf m) = if m < 0 then -m else m := by decide +kernel

/-- The point for `m`; `y` is turned for a negative one. -/
def entryOf (l : List (Int × Int)) (m : ℤ) : P521.F × P521.F :=
  let e := l.getD (rowOf m) (0, 0)
  (centred.x P521 e.1, if m < 0 then -centred.y P521 e.2 else centred.y P521 e.2)

theorem entryOf_ok {l : List (Int × Int)}
    (hl : areCombs params521 centred (params521.gx, params521.gy) [teeth] [l] = true) {m : ℤ}
    (hm : rowOf m < 512 ∧ teeth.entry (rowOf m) = if m < 0 then -m else m) :
    IsAff (m • P521.G) (entryOf l m).1 (entryOf l m).2 := by
  obtain ⟨h₁, h₂⟩ := areCombs_sound (C := P521) P521.G_isAff hl 0 (by simp)
  have hl : rowOf m < l.length := hm.1.trans_eq h₁.symm
  have := h₂ (rowOf m) (l.getD (rowOf m) (0, 0))
    (by rw [List.getD_eq_getElem?_getD (l := l)]; simp [List.getElem?_eq_getElem hl])
  rw [List.getD_cons_zero, hm.2] at this
  unfold entryOf
  split <;> rename_i h <;> simp only [h, ite_true, ite_false] at this
  · simpa using this.neg
  · exact this

/-- STATUS: The stored table holds the multiples `(d + 2 ^ 265 e) G`, up to sign, for all odd `d, e`
below 32 in size. -/
theorem table_ok (u w : ℕ) :
    let m : ℤ := 2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31)
    IsAff (m • P521.G) (entryOf stored m).1 (entryOf stored m).2 :=
  entryOf_ok stored_check (rowOf_spec _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)))

end NistP.Models.Vartime.P521Avx512f
