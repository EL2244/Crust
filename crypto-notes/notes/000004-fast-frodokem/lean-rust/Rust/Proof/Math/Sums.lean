import Rust.Proof.Math.Bits
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::sums. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_sum_zero_tail (d n : Nat) (f : Int → Int)
    (h1 : d ≤ n)
    (h2 : ∀ (k : Int), (d : Int) ≤ k ∧ k < (n : Int) → f k = 0) :
    sum n f = sum d f := by
  by_cases h3 : d < n
  · have h4 := lemma_sum_zero_tail d (asNat ((n : Int) - 1)) f (by grind) (by grind)
    grind [vd, vr]
  · grind
termination_by n
decreasing_by all_goals vdec

theorem lemma_sum_count (n : Nat) (f : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → 0 ≤ f k ∧ f k ≤ 1) :
    (0 ≤ sum n f ∧ sum n f ≤ (n : Int)) := by
  by_cases h2 : n > 0
  · have h3 := lemma_sum_count (asNat ((n : Int) - 1)) f (by grind)
    grind [vd, vr]
  · grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_sum_add (n : Nat) (f g h : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → h k = f k + g k) :
    sum n h = sum n f + sum n g := by
  by_cases h2 : n > 0
  · have h3 := lemma_sum_add (asNat ((n : Int) - 1)) f g h (by grind)
    grind [vd, vr]
  · grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_sum_scale (n : Nat) (c : Int) (f g : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → g k = c * f k) :
    sum n g = c * sum n f := by
  by_cases h2 : n > 0
  · let m : Nat := asNat ((n : Int) - 1)
    have h3 := lemma_sum_scale m c f g (by grind)
    let x : Int := sum m f
    let y : Int := f (m : Int)
    have h4 : c * (x + y) = c * x + c * y := by
      grind
    grind [vd, vr]
  · have h5 : c * 0 = 0 := by omega
    grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_add_cong (a a2 b b2 m : Int)
    (h1 : 0 < m)
    (h2 : mod a m = mod a2 m)
    (h3 : mod b m = mod b2 m) :
    mod (a + b) m = mod (a2 + b2) m ∧
    mod (a - b) m = mod (a2 - b2) m := by
  have h4 := Div.add_mod a b m (by assumption)
  have h5 := Div.add_mod a2 b2 m (by assumption)
  have h6 := Div.sub_mod a b m (by assumption)
  have h7 := Div.sub_mod a2 b2 m (by assumption)
  refine ⟨?_, ?_⟩
  · grind
  · grind

theorem lemma_mul_cong (a a2 b b2 m : Int)
    (h1 : 0 < m)
    (h2 : mod a m = mod a2 m)
    (h3 : mod b m = mod b2 m) :
    mod (a * b) m = mod (a2 * b2) m := by
  have h4 := Div.mul_mod a b m (by assumption)
  have h5 := Div.mul_mod a2 b2 m (by assumption)
  grind

theorem lemma_sum_cong (n : Nat) (f g : Int → Int) (m : Int)
    (h1 : 0 < m)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (f k) m = mod (g k) m) :
    mod (sum n f) m = mod (sum n g) m := by
  by_cases h3 : n > 0
  · let j : Nat := asNat ((n : Int) - 1)
    have h4 := lemma_sum_cong j f g m (by assumption) (by grind)
    have h5 := lemma_add_cong (sum j f) (sum j g) (f (j : Int)) (g (j : Int)) m (by assumption) (by assumption) (by grind)
    grind [vd, vr]
  · grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_dot_cong (n : Nat) (x x2 y y2 : Int → Int) (m : Int)
    (h1 : 0 < m)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (x k) m = mod (x2 k) m)
    (h3 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (y k) m = mod (y2 k) m) :
    mod (dot n x y) m = mod (dot n x2 y2) m := by
  let f : Int → Int := fun (k : Int) => x k * y k
  let g : Int → Int := fun (k : Int) => x2 k * y2 k
  have h5 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (f k) m = mod (g k) m := by
    intro k h4
    have h6 := lemma_mul_cong (x k) (x2 k) (y k) (y2 k) m (by assumption) (by grind) (by grind)
    assumption
  have h7 := lemma_sum_cong n f g m (by assumption) (by assumption)
  assumption

theorem lemma_dot_comm (n : Nat) (x y : Int → Int) :
    dot n x y = dot n y x := by
  let f : Int → Int := fun (k : Int) => x k * y k
  let g : Int → Int := fun (k : Int) => y k * x k
  have h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → f k = g k := by
    intro k h1
    let a : Int := x k
    let b : Int := y k
    have h3 : a * b = b * a := by
      grind
    assumption
  have h4 := lemma_sum_ext n f g (by assumption)
  assumption

theorem lemma_dot_add (n : Nat) (x y z w : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → w k = y k + z k) :
    dot n x w = dot n x y + dot n x z := by
  let f : Int → Int := fun (k : Int) => x k * y k
  let g : Int → Int := fun (k : Int) => x k * z k
  let h : Int → Int := fun (k : Int) => x k * w k
  have h3 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → h k = f k + g k := by
    intro k h2
    let a : Int := x k
    let b : Int := y k
    let c : Int := z k
    have h4 : a * (b + c) = a * b + a * c := by
      grind
    grind
  have h5 := lemma_sum_add n f g h (by assumption)
  assumption

theorem lemma_dot_step (n : Nat) (x y : Int → Int) :
    dot (n + 1) x y = dot n x y + x (n : Int) * y (n : Int) ∧
    dot 0 x y = 0 := by
  refine ⟨?_, ?_⟩
  · grind [vd, vr]
  · grind [vd, vr]

theorem lemma_dot_assoc (n m : Nat) (s : Int → Int) (a : Int → Int → Int) (t : Int → Int) :
    dot n s (times_column m a t) = dot m t (row_times n s a) := by
  by_cases h1 : n = 0
  · let f : Int → Int := fun (l : Int) => t l * (row_times 0 s a) l
    have h3 : ∀ (l : Int), 0 ≤ l ∧ l < (m : Int) → f l = 0 := by
      intro l h2
      have h4 := lemma_dot_step 0 s (fun (k : Int) => a k l)
      have h5 : t l * 0 = 0 := by omega
      grind [vd]
    have h6 := lemma_sum_zero_tail 0 m f (by omega) (by assumption)
    have h7 := lemma_dot_step 0 s (times_column m a t)
    have h8 : dot m t (row_times 0 s a) = sum m f := by
      let r : Int → Int := row_times 0 s a
      have h9 := lemma_sum_ext m (fun (k : Int) => t k * r k) f (by grind)
      assumption
    grind [vd, vr]
  · let j : Nat := asNat ((n : Int) - 1)
    have h10 := lemma_dot_assoc j m s a t
    have h11 := lemma_dot_step j s (times_column m a t)
    let c : Int := s (j : Int)
    let row : Int → Int := fun (l : Int) => a (j : Int) l
    let last : Int → Int := fun (l : Int) => c * row l
    have h13 : ∀ (l : Int), 0 ≤ l ∧ l < (m : Int) → (row_times n s a) l = (row_times j s a) l + last l := by
      intro l h12
      have h14 := lemma_dot_step j s (fun (k : Int) => a k l)
      grind [vd]
    have h15 := lemma_dot_add m t (row_times j s a) last (row_times n s a) (by assumption)
    let f : Int → Int := fun (k : Int) => row k * t k
    let g : Int → Int := fun (k : Int) => t k * last k
    have h17 : ∀ (k : Int), 0 ≤ k ∧ k < (m : Int) → g k = c * f k := by
      intro k h16
      let x : Int := row k
      let y : Int := t k
      have h18 : y * (c * x) = c * (x * y) := by
        grind
      assumption
    have h19 := lemma_sum_scale m c f g (by assumption)
    have h20 : (times_column m a t) (j : Int) = dot m row t := by grind [vd]
    grind [vd]
termination_by n
decreasing_by all_goals vdec

theorem lemma_products_cancel (n : Nat) (m : Int) (s : Int → Int) (a : Int → Int → Int) (t e e1 b b1 : Int → Int)
    (h1 : 0 < m)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod (b k) m = mod ((times_column n a t) k + e k) m)
    (h3 : ∀ (l : Int), 0 ≤ l ∧ l < (n : Int) → mod (b1 l) m = mod ((row_times n s a) l + e1 l) m) :
    mod (dot n s b - dot n b1 t) m = mod (dot n s e - dot n e1 t) m := by
  let at_ : Int → Int := times_column n a t
  let sa : Int → Int := row_times n s a
  let x : Int → Int := fun (k : Int) => at_ k + e k
  let y : Int → Int := fun (l : Int) => sa l + e1 l
  have h4 := lemma_dot_cong n s s b x m (by assumption) (by omega) (by assumption)
  have h5 := lemma_dot_cong n b1 y t t m (by assumption) (by assumption) (by omega)
  have h6 := lemma_dot_add n s at_ e x (by grind)
  have h7 := lemma_dot_add n t sa e1 y (by grind)
  have h8 := lemma_dot_comm n y t
  have h9 := lemma_dot_comm n e1 t
  have h10 := lemma_dot_assoc n n s a t
  have h11 := lemma_add_cong (dot n s b) (dot n s x) (dot n b1 t) (dot n y t) m (by assumption) (by assumption) (by assumption)
  have h12 : dot n s x - dot n y t = dot n s e - dot n e1 t := by grind
  grind

theorem lemma_mod_word (x m : Int)
    (h1 : m = 32768 ∨ m = 65536) :
    mod (x % 65536) m = mod x m ∧
    mod (x - 65536) m = mod x m ∧
    mod (mod x m) m = mod x m ∧
    (0 ≤ mod x m ∧ mod x m < m) := by
  let c : Int := if m = 32768 then 2 else 1
  have h2 : (m * c = 65536 ∧ m * (0 - c) = (0 : Int) - 65536) := by
    have h3 : m = 32768 ∧ c = 2 ∨ m = 65536 ∧ c = 1 := by grind
    grind
  have h4 := Div.mod_mul_mod x m c (by omega) (by omega)
  have h5 := Div.mul_add_mod_self_left x m (0 - c) (by omega)
  have h6 := Div.mod_mod x m (by omega)
  have h7 := Div.mod_range x m (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · assumption
  · assumption

theorem sums_lemma_index (i j : Int) (n1 n2 : Nat)
    (h1 : 0 ≤ i ∧ i < (n1 : Int))
    (h2 : 0 ≤ j ∧ j < (n2 : Int)) :
    (0 ≤ i * (n2 : Int) + j ∧ i * (n2 : Int) + j < ((n1 * n2 : Nat) : Int)) := by
  have h3 : (0 ≤ i * (n2 : Int) + j ∧ i * (n2 : Int) + j < ((n1 * n2 : Nat) : Int)) := by
    have h4 : 0 ≤ i ∧ i < (n1 : Int) := by assumption
    have h5 : 0 ≤ j ∧ j < (n2 : Int) := by assumption
    push_cast; constructor <;> nlinarith
  assumption

theorem lemma_row_column (e : Int) (n1 n2 : Nat)
    (h1 : 0 ≤ e ∧ e < ((n1 * n2 : Nat) : Int))
    (h2 : 0 < n2) :
    (0 ≤ div e (n2 : Int) ∧ div e (n2 : Int) < (n1 : Int)) ∧
    (0 ≤ mod e (n2 : Int) ∧ mod e (n2 : Int) < (n2 : Int)) ∧
    div e (n2 : Int) * (n2 : Int) + mod e (n2 : Int) = e := by
  let d : Int := (n2 : Int)
  have h3 := Div.mul_div_add_mod e d (by omega)
  have h4 := Div.mod_range e d (by omega)
  let i : Int := div e d
  let j : Int := mod e d
  have h5 : (0 ≤ i ∧ i < (n1 : Int) ∧ i * d + j = e) := by
    have h6 : e = d * i + j := Eq.symm (by assumption)
    have h7 : 0 ≤ j ∧ j < d := by assumption
    have h8 : 0 ≤ e ∧ e < (n1 : Int) * d := by assumption
    (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · grind
  · assumption
  · grind

end FrodoAsm.Verus.Kem
