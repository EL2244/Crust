import Rust.Proof.Math.Bits
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Division
import Rust.Proof.Math.Splice

/-! The lemmas of the Verus module frodo::math::adding. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_tiles_start (x tiles : Seq u8) (n : Nat) :
    tiles_added x x tiles n 0 := by
  have h2 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → k * (n : Int) + j ≥ 0 := by
    intro k j h1
    have h3 := sums_lemma_index k j 8 n (by omega) (by omega)
    omega
  grind [tiles_added]

theorem lemma_tiles_step (start before after tiles : Seq u8) (n : Nat) (k j : Int)
    (h1 : valid_n n)
    (h2 : 0 ≤ k ∧ k < 8)
    (h3 : 0 ≤ j ∧ j < (n : Int))
    (h4 : j % 8 = 0)
    (h5 : Seq.len before = 16 * n)
    (h6 : tiles_added start before tiles n (k * (n : Int) + j))
    (h7 : ∀ (i : Int), k * (n : Int) + j ≤ i ∧ i < k * (n : Int) + j + 8 → word after i = (word before i + word tiles (8 * (j + k) + (i - (k * (n : Int) + j)))) % 65536)
    (h8 : ∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len before / 2 : Nat) : Int) ∧ ¬(k * (n : Int) + j ≤ i ∧ i < k * (n : Int) + j + 8) → word after i = word before i) :
    tiles_added start after tiles n (k * (n : Int) + j + 8) := by
  let at_ : Int := k * (n : Int) + j
  have h9 := sums_lemma_index k (j + 7) 8 n (by assumption) (by omega)
  have h10 := sums_lemma_index k j 8 n (by assumption) (by assumption)
  have h12 : ∀ (k2 j2 : Int), 0 ≤ k2 ∧ k2 < 8 ∧ 0 ≤ j2 ∧ j2 < (n : Int) ∧ k2 * (n : Int) + j2 < at_ + 8 → word after (k2 * (n : Int) + j2) = (word start (k2 * (n : Int) + j2) + word tiles (place true n k2 j2)) % 65536 := by
    intro k2 j2 h11
    let i : Int := k2 * (n : Int) + j2
    have h13 := sums_lemma_index k2 j2 8 n (by omega) (by omega)
    by_cases h14 : i ≥ at_
    · have h15 := Div.div_mod_unique i (n : Int) k2 j2 (by grind) (by omega) (by omega)
      have h16 := Div.div_mod_unique i (n : Int) k (j + (i - at_)) (by grind) (by omega) (by omega)
      have h17 : place true n k j2 = 8 * (j + k) + (i - at_) := by grind [vd, tiles_added]
      have h18 : word before i = word start i := by grind [tiles_added]
      grind [tiles_added]
    · have h19 : word after i = word before i := by grind [tiles_added]
      grind [tiles_added]
  have h21 : ∀ (i : Int), at_ + 8 ≤ i ∧ i < ((8 * n : Nat) : Int) → word after i = word start i := by
    intro i h20
    have h22 : word after i = word before i := by grind [tiles_added]
    rw [h22]; exact h6.2 i (by omega)
  grind [tiles_added]

theorem lemma_tiles_end (start x tiles : Seq u8) (n : Nat)
    (h1 : tiles_added start x tiles n ((8 * n : Nat) : Int)) :
    (∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word x (k * (n : Int) + j) = (word start (k * (n : Int) + j) + word tiles (place true n k j)) % 65536) := by
  have h3 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word x (k * (n : Int) + j) = (word start (k * (n : Int) + j) + word tiles (place true n k j)) % 65536 := by
    intro k j h2
    have h4 := sums_lemma_index k j 8 n (by omega) (by omega)
    grind [tiles_added]
  assumption

theorem lemma_add_reduced (e d : Int) :
    (e + d % 65536) % 65536 = (e + d) % 65536 := by
  have h1 := lemma_mod_word d 65536 (by omega)
  have h2 := lemma_add_cong e e (d % 65536) d 65536 (by omega) (by omega) (by omega)
  omega

theorem lemma_added_sa (tiled : Bool) (n : Nat) (a : Int → Int → Int) (s product before after : Seq u8)
    (h1 : is_sa tiled n a s product)
    (h2 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word after (k * (n : Int) + j) = (word before (k * (n : Int) + j) + word product (place tiled n k j)) % 65536) :
    adds_sa n a s before after := by
  have h4 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word after (k * (n : Int) + j) = (word before (k * (n : Int) + j) + dot n (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j)) % 65536 := by
    intro k j h3
    let d : Int := dot n (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j)
    have h5 : word product (place tiled n k j) = d % 65536 := by exact h1 k j h3
    have h6 := lemma_add_reduced (word before (k * (n : Int) + j)) d
    grind [is_sa, adds_sa]
  assumption

theorem adding_lemma_dot_ext (n : Nat) (x x2 y y2 : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → x k = x2 k)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → y k = y2 k) :
    dot n x y = dot n x2 y2 := by
  have h3 := lemma_sum_ext n (fun (k : Int) => x k * y k) (fun (k : Int) => x2 k * y2 k) (by grind)
  assumption

theorem lemma_added_as (n : Nat) (a : Int → Int → Int) (st product table raw e same after : Seq u8)
    (h1 : Seq.len raw = 16 * n)
    (h2 : is_as n a 0 n st product)
    (h3 : samples table raw e)
    (h4 : samples table raw same)
    (h5 : ∀ (i : Int), 0 ≤ i ∧ i < ((8 * n : Nat) : Int) → word after i = (word e i + word product i) % 65536) :
    adds_as n a st same after := by
  have h7 : ∀ (i k : Int), 0 ≤ i ∧ i < (n : Int) ∧ 0 ≤ k ∧ k < 8 → word after (8 * i + k) = (word same (8 * i + k) + dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))) % 65536 := by
    intro i k h6
    let y : Int → Int := fun (j : Int) => word st (k * (n : Int) + j)
    let x : Int → Int := fun (j : Int) => a i j
    let x0 : Int → Int := fun (j : Int) => a (0 + i) j
    have h8 : word product (8 * i + k) = dot n x0 y % 65536 := by
      grind [adds_as, is_as]
    have h9 := adding_lemma_dot_ext n x x0 y y (by grind [adds_as]) (by omega)
    have h10 : word e (8 * i + k) = word same (8 * i + k) := by
      rw [h3.2 _ (by omega), h4.2 _ (by omega)]
    have h11 := lemma_add_reduced (word e (8 * i + k)) (dot n x y)
    rw [h5 _ (by omega), h8, ← h9, h11, h10]
  assumption

theorem lemma_dot8_rows (n : Nat) (x s rows part : Seq u8) (first : Int) (count : Nat) (a b : Int)
    (h1 : valid_n n)
    (h2 : Seq.len x = 16 * n)
    (h3 : 0 ≤ first)
    (h4 : first + (count : Int) ≤ 8)
    (h5 : rows = Seq.subrange x (first * ((2 * n : Nat) : Int)) ((first + (count : Int)) * ((2 * n : Nat) : Int)))
    (h6 : is_as n (stored rows (2 * n)) 0 count s part)
    (h7 : 0 ≤ a ∧ a < (count : Int))
    (h8 : 0 ≤ b ∧ b < 8) :
    word part (8 * a + b) = dot n (fun (j : Int) => word x ((first + a) * (n : Int) + j)) (fun (j : Int) => word s (b * (n : Int) + j)) % 65536 := by
  let m : Int → Int → Int := stored rows (2 * n)
  let y : Int → Int := fun (j : Int) => word s (b * (n : Int) + j)
  let f : Int → Int := fun (j : Int) => m (0 + a) j
  let g : Int → Int := fun (j : Int) => word x ((first + a) * (n : Int) + j)
  have h9 : word part (8 * a + b) = dot n f y % 65536 := by
    grind [is_as]
  let lo : Int := first * ((2 * n : Nat) : Int)
  let hi : Int := (first + (count : Int)) * ((2 * n : Nat) : Int)
  let at_ : Int := a * ((2 * n : Nat) : Int)
  let row : Int := (first + a) * (n : Int)
  have h10 : (0 ≤ lo ∧ 0 ≤ at_ ∧ lo + at_ = 2 * row ∧ lo + at_ + ((2 * n : Nat) : Int) ≤ hi ∧ hi ≤ ((16 * n : Nat) : Int)) := by
    have h11 : lo = first * ((2 * n : Nat) : Int) := by omega
    have h12 : hi = (first + (count : Int)) * ((2 * n : Nat) : Int) := by omega
    have h13 : at_ = a * ((2 * n : Nat) : Int) := by omega
    have h14 : row = (first + a) * (n : Int) := by omega
    have h15 : 0 ≤ first := by assumption
    have h16 : first + (count : Int) ≤ 8 := by assumption
    have h17 : 0 ≤ a ∧ a < (count : Int) := by assumption
    grind
  have h19 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → f j = g j := by
    intro j h18
    have h20 : f j = ((Seq.index rows (at_ + 2 * j)).toNat : Int) + 256 * ((Seq.index rows (at_ + 2 * j + 1)).toNat : Int) := by grind [vd]
    grind [vd]
  have h21 := adding_lemma_dot_ext n f g y y (by assumption) (by omega)
  grind

theorem lemma_dot8 (n : Nat) (x s out front upper : Seq u8) (count : Nat) (back lower : Seq u8)
    (h1 : valid_n n)
    (h2 : Seq.len x = 16 * n)
    (h3 : count = 8 → front = x ∧ out = upper)
    (h4 : count = 4 → front = Seq.subrange x 0 (8 * (n : Int)) ∧ back = Seq.subrange x (8 * (n : Int)) (16 * (n : Int)))
    (h5 : count = 4 → Seq.len upper = 64 ∧ Seq.len lower = 64 ∧ out = Seq.add upper lower)
    (h6 : count = 4 → is_as n (stored back (2 * n)) 0 4 s lower)
    (h7 : count = 4 ∨ count = 8)
    (h8 : is_as n (stored front (2 * n)) 0 count s upper) :
    is_dot8 n x s out := by
  have h9 : (0 * ((2 * n : Nat) : Int) = 0 ∧ ((0 : Int) + 8) * ((2 * n : Nat) : Int) = ((16 * n : Nat) : Int) ∧ ((0 : Int) + 4) * ((2 * n : Nat) : Int) = ((8 * n : Nat) : Int) ∧ 4 * ((2 * n : Nat) : Int) = ((8 * n : Nat) : Int) ∧ ((4 : Int) + 4) * ((2 * n : Nat) : Int) = ((16 * n : Nat) : Int)) := by
    omega
  have h10 : x = Seq.subrange x 0 (16 * (n : Int)) := by (apply Seq.ext <;> grind [vd])
  have h12 : ∀ (a b : Int), 0 ≤ a ∧ a < 8 ∧ 0 ≤ b ∧ b < 8 → word out (8 * a + b) = dot n (fun (j : Int) => word x (a * (n : Int) + j)) (fun (j : Int) => word s (b * (n : Int) + j)) % 65536 := by
    intro a b h11
    let y : Int → Int := fun (j : Int) => word s (b * (n : Int) + j)
    let f : Int → Int := fun (j : Int) => word x (a * (n : Int) + j)
    by_cases h13 : a < (count : Int)
    · have h14 := lemma_dot8_rows n x s front upper 0 count a b (by assumption) (by assumption) (by omega) (by omega) (by grind) (by assumption) (by omega) (by omega)
      have h15 := adding_lemma_dot_ext n f (fun (j : Int) => word x ((0 + a) * (n : Int) + j)) y y (by grind) (by omega)
      have h16 : word out (8 * a + b) = word upper (8 * a + b) := by grind [vd]
      grind
    · have h17 := lemma_dot8_rows n x s back lower 4 4 (a - 4) b (by assumption) (by assumption) (by omega) (by omega) (by grind) (by grind) (by omega) (by omega)
      have h18 := adding_lemma_dot_ext n f (fun (j : Int) => word x ((4 + (a - 4)) * (n : Int) + j)) y y (by grind) (by omega)
      have h19 : word out (8 * a + b) = word lower (8 * (a - 4) + b) := by grind [vd]
      grind
  assumption

end FrodoAsm.Verus.Kem
