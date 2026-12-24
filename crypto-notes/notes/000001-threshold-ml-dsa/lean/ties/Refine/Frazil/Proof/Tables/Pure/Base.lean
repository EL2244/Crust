import Refine.Frazil.Statement.Tables
import Rust.Std.Spec
/-! # Terms, products and groups -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {B : Type} [Inhabited B] (inst : core.marker.Copy B)

/-- The terms hold at most n products and n linear parts. -/
def Short (t : Terms B) (n : ℕ) : Prop := t.products.val.length ≤ n ∧ t.linear.val.length ≤ n

theorem small_max : 2 ^ 30 < Usize.max := by scalar_tac
/-- trailing_zeros of a power of two. -/
theorem zeros_two_pow (x : Usize) (w : ℕ) (h : x.val = 2 ^ w) (hw : w ≤ 7) : core.num.Usize.trailing_zeros x ⦃ r => r.val = w ⦄ := by
  have all : ∀ w < 8, (List.range 32).findIdx (2 ^ w).testBit = w ∧ (List.range 64).findIdx (2 ^ w).testBit = w := by decide +kernel
  have e : (List.range System.Platform.numBits).findIdx (2 ^ w).testBit = w := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e]
    exacts [(all w (by omega)).1, (all w (by omega)).2]
  simp only [core.num.Usize.trailing_zeros, spec_ok, h, e]
  show (BitVec.ofNat 32 w).toNat = w
  rw [BitVec.toNat_ofNat]; omega
@[step] theorem index_spec (T : Table) (w : ℕ) (h : Fit T w) : Table.index T ⦃ r => r.val = w ⦄ := by
  unfold Table.index
  have := h.cells.2.2
  step with zeros_two_pow (alloc.vec.Vec.len T.cells) w (by simpa using h.cells.1) this as ⟨r, hr⟩
  scalar_tac
omit [Inhabited B] in
@[step] theorem new_spec : Terms.new inst ⦃ t => form t = .zero ∧ Short t 0 ⦄ := by
  simp [Terms.new, form, Form.zero, Short]
omit [Inhabited B] in
@[step] theorem add_spec (t : Terms B) (a b : Value B) (n : ℕ) (h : Short t n) (hn : n < 2 ^ 30) :
    Terms.add inst t a b ⦃ t' => form t' = (form t).add (a, b) ∧ Short t' (n + 1) ⦄ := by
  have m := small_max
  obtain ⟨h1, h2⟩ := h
  unfold Terms.add
  rcases a with (_ | _) | x <;> rcases b with (_ | _) | y <;> simp only [Bool.false_eq_true, if_false, if_true, spec_ok]
  all_goals first
    | (simp only [form, Form.add, Short]; simp; omega)
    | (step as ⟨v, hv⟩; simp only [form, Form.add, Short, hv]; simp; omega)
/-- coeff reads the values up to a alone. -/
theorem coeff_congr {f g : ℕ → Bool} {a : ℕ} (h : ∀ j ≤ a, f j = g j) : coeff f a = coeff g a := by
  unfold coeff
  rw [List.filter_congr fun j hj => by rw [h j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))]]
/-- What product reads. -/
def high (a : ℕ) : ℕ := naming ((factors a).drop (most (factors a).length))
def low (a : ℕ) : ℕ := naming ((factors a).take (most (factors a).length))
theorem one_factor : ∀ w < 8, ∀ a < 2 ^ w, (factors a).length = 1 → (factors a)[0]! < w ∧ a = 2 ^ (factors a)[0]! := by decide +kernel
theorem two_factors : ∀ a < 128, a ≠ 0 → (factors a).length ≠ 1 → high a < a ∧ low a < a ∧ a ^^^ high a = low a := by decide +kernel
/-- a with its lowest set bit cleared, k times. -/
def cleared (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => cleared a k &&& (cleared a k - 1)
def turns (a : ℕ) : ℕ := let d := ((List.range 32).filter a.testBit).length; (if d ≤ 1 then 1 else 2 ^ ((d - 1).log2 + 1)) / 2
theorem upper_facts : ∀ a < 128, a ≠ 0 → ((List.range 32).filter a.testBit).length ≤ 7 ∧ (∀ k < turns a, 1 ≤ cleared a k) ∧
    cleared a (turns a) = if (factors a).length = 1 then a else high a := by decide +kernel
@[step] theorem upper_spec (a : Usize) (h0 : 1 ≤ a.val) (h : a.val < 128) : tables.upper a ⦃ r =>
    r.val = if (factors a.val).length = 1 then a.val else naming ((factors a.val).drop (most (factors a.val).length)) ⦄ := by
  obtain ⟨f1, f2, f3⟩ := upper_facts a.val h (by omega)
  have c : (UScalar.cast .U32 a).val = a.val := by scalar_tac
  have m := small_max
  unfold tables.upper
  simp only [lift, bind_tc_ok, core.num.U32.count_ones, c]
  generalize hd : ((List.range 32).filter a.val.testBit).length = d at f1
  have c2 : (UScalar.cast .Usize (⟨BitVec.ofNat 32 d⟩ : U32)).val = d := by
    have : (⟨BitVec.ofNat 32 d⟩ : U32).val = d := by show (BitVec.ofNat 32 d).toNat = d; rw [BitVec.toNat_ofNat]; omega
    scalar_tac
  have b : (if d ≤ 1 then 1 else 2 ^ ((d - 1).log2 + 1)) ≤ 8 := by interval_cases d <;> decide
  step with core.num.Usize.next_power_of_two_spec _ (by rw [c2]; omega) as ⟨p, hp⟩
  step as ⟨n, hn⟩
  have en : n.val = turns a.val := by rw [hn, hp, c2, turns, hd]
  unfold tables.upper_loop
  refine index_loop _ (fun k (x : Usize) => x.val = cleared a.val k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have := f2 i.val (en ▸ hi)
    unfold tables.upper_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [cleared, ← hx, UScalar.val_and, hy]⟩
  · intro it it' x e hx
    unfold tables.upper_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hx, en, f3]; rfl⟩
@[step] theorem monomial_spec (all : Slice B) (a : Usize) (h : a.val < all.val.length) :
    tables.monomial inst all a ⦃ r => r = if a.val = 0 then .Fixed true else .Bits all.val[a.val]! ⦄ := by
  unfold tables.monomial
  split
  · rename_i e; simp [e]
  · rename_i e
    have : a.val ≠ 0 := fun z => e (by scalar_tac)
    step as ⟨t, ht⟩
    rw [if_neg this, ht, getElem!_pos]
/-- The groups are not empty and take all bits. -/
theorem sizes_facts (n left size : ℕ) (h : left ≤ n) (hs : 1 ≤ size) :
    (∀ x ∈ sizes n left size, 1 ≤ x) ∧ (sizes n left size).sum = left := by
  induction n generalizing left size with
  | zero => simp [sizes]; omega
  | succ n ih =>
    unfold sizes
    split
    · simp_all
    · obtain ⟨a, b⟩ := ih (left - min left size) (size + 1) (by omega) (by omega)
      refine ⟨fun x hx => ?_, by rw [List.sum_cons, b]; omega⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [by omega, a x hx]
@[step] theorem groups_spec (T : Table) (w : ℕ) (h : Fit T w) :
    tables.groups T ⦃ r => nats r.val = sizes T.bits.val T.bits.val (Nat.clog 2 w + 1) ⦄ := by
  have all : ∀ w < 8, 1 ≤ w → (if w ≤ 1 then 1 else 2 ^ ((w - 1).log2 + 1)) = 2 ^ Nat.clog 2 w ∧ Nat.clog 2 w ≤ 3 := by decide +kernel
  obtain ⟨-, w1, w7⟩ := h.cells
  obtain ⟨e, le⟩ := all w (by omega) w1
  have m := small_max
  have hb := h.bits
  have p8 : 2 ^ Nat.clog 2 w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) le
  unfold tables.groups
  step with index_spec T w h as ⟨i, hi⟩
  step with core.num.Usize.next_power_of_two_spec _ (by rw [hi, e]; omega) as ⟨p, hp⟩
  step with zeros_two_pow p (Nat.clog 2 w) (by rw [hp, hi, e]) (by omega) as ⟨z, hz⟩
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .Usize z).val = Nat.clog 2 w := by scalar_tac
  step as ⟨s, hs⟩
  rw [c] at hs
  unfold tables.groups_loop
  refine loop.spec_decr_nat (fun x => x.2.1.val) (fun x => ∃ n, x.2.1.val ≤ n ∧ x.1.val.length + n ≤ 64 ∧ 1 ≤ x.2.2.val ∧
    x.2.2.val + n ≤ 68 ∧ nats x.1.val ++ sizes n x.2.1.val x.2.2.val = sizes T.bits.val T.bits.val (Nat.clog 2 w + 1)) _ _ _ ?_
    ⟨T.bits.val, le_rfl, by simpa using hb, by dsimp only; omega, by dsimp only; omega, by simp [hs, nats]⟩
  rintro ⟨out, left, size⟩ ⟨n, a, b, c, d, e⟩
  dsimp only at a b c d e ⊢
  unfold tables.groups_loop.body
  split
  · rename_i l
    have l : 0 < left.val := by simpa using l
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have nx : (if left < size then ok left else ok size : Result Usize) ⦃ r => r.val = min left.val size.val ⦄ := by
      split <;> simp only [spec_ok] <;> scalar_tac
    step with nx as ⟨x, hx⟩
    step as ⟨o, ho⟩
    step as ⟨l1, h1⟩
    step as ⟨s1, h2⟩
    refine ⟨⟨n, by omega, by simp [ho]; omega, by omega, by omega, ?_⟩, by omega⟩
    rw [← e, sizes, if_neg (by omega)]
    simp [ho, h1, h2, hx, nats]
  · rename_i l
    have l : left.val = 0 := by scalar_tac
    simp only [spec_ok]
    rw [← e, l]
    cases n <;> simp [sizes]
/-- The function that is 1 at one cell alone has the product of all bits as a term. -/
theorem coeff_cell : ∀ w < 8, ∀ x < 2 ^ w, coeff (· = x) (2 ^ w - 1) = true := by decide +kernel
/-- The low bit of a word, as the code tests it. -/
theorem low_bit (x y : U128) (h : y.val = x.val &&& 1) : decide (y = 1#u128) = x.val.testBit 0 := by
  rw [Nat.and_one_is_mod] at h
  rw [Nat.testBit_zero]
  exact decide_eq_decide.2 ⟨fun e => by rw [← h, e]; rfl, fun e => by scalar_tac⟩
/-- A bit moved to place j. -/
theorem placed (x j k : ℕ) (hj : j < 128) : ((x &&& 1) <<< j % U128.size).testBit k = (decide (k = j) && x.testBit 0) := by
  have s : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  rw [s, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and]
  by_cases e : k = j
  · simp [e, hj]
  · by_cases l : j ≤ k
    · have : (1 : ℕ).testBit (k - j) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      simp [e, this]
    · simp [e, l]

end Refine.Frazil.Tables.Proof
