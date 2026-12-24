import Proof.Verus.Aes

/-! # The predicates of `frodo/spec/kernels.rs` are those of `Spec/Frodo.lean` -/

namespace FrodoAsm.Verus

/-- The layout of `Spec/Frodo.lean` with the same name. -/
def Layout.spec : Layout → Frodo.Layout
  | .Mla => .Mla
  | .Dot => .Dot

theorem row_lt {k c j n : Nat} (hk : k < c) (hj : j < n) : k * n + j < c * n := by
  have := Nat.mul_le_mul_right n (show k + 1 ≤ c from hk)
  rw [Nat.add_mul] at this
  omega

theorem place_lt (tiled : Bool) {n k j : Nat} (hn : n % 8 = 0) (hk : k < 8) (hj : j < n) :
    Frodo.place tiled n k j < 8 * n := by
  have := row_lt hk hj
  unfold Frodo.place
  split <;> omega

theorem place_eq (tiled : Bool) (n k j : Nat) :
    place tiled n k j = (Frodo.place tiled n k j : Nat) := by
  unfold place Frodo.place
  split <;> simp

theorem forall₂_iff {m n : Nat} {P : Int → Int → Prop} {Q : Nat → Nat → Prop}
    (h : ∀ i j : Nat, i < m → j < n → (P i j ↔ Q i j)) :
    (∀ i j : Int, 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < n → P i j) ↔ ∀ i j : Nat, i < m → j < n → Q i j :=
  forall_range₂.trans ⟨fun H i j hi hj => (h i j hi hj).mp (H i j hi hj),
    fun H i j hi hj => (h i j hi hj).mpr (H i j hi hj)⟩

theorem forall_iff {n : Nat} {P : Int → Prop} {Q : Nat → Prop}
    (h : ∀ i : Nat, i < n → (P i ↔ Q i)) :
    (∀ i : Int, 0 ≤ i ∧ i < n → P i) ↔ ∀ i : Nat, i < n → Q i :=
  forall_range.trans ⟨fun H i hi => (h i hi).mp (H i hi), fun H i hi => (h i hi).mpr (H i hi)⟩

variable [Unspecified]

theorem dot_eq {n : Nat} {f g : Int → Int} {f' g' : Nat → Int} (hf : ∀ i, i < n → f i = f' i)
    (hg : ∀ i, i < n → g i = g' i) : dot n f g = Frodo.dot n f' g' :=
  sum_eq fun i hi => by simp only [hf i hi, hg i hi]

/-- Entry `[k,j]` of a matrix of 8 rows of `n`. -/
theorem word_row {n k j : Nat} {s : List (BitVec 8)} (hs : s.length = 16 * n) (hk : k < 8)
    (hj : j < n) : word s (k * n + j) = Frodo.word s (k * n + j) :=
  word_eq s (by simp) (by have := row_lt hk hj; omega)

theorem sample_word_eq {table : List (BitVec 8)} (ht : table.length = 24) (r : Int) :
    sample_word table r = Frodo.sample_word table r := by
  have h : sum 12 (fun i => if r / 2 > word table i then 1 else 0) =
      Frodo.sum 12 fun i => if r / 2 > Frodo.word table i then 1 else 0 :=
    sum_eq fun i hi => by simp only [word_eq table rfl (show 2 * i + 2 ≤ _ by omega)]
  simp only [sample_word, Frodo.sample_word, h, Int.zero_sub]

theorem samples_iff {table : List (BitVec 8)} (ht : table.length = 24)
    (before after : List (BitVec 8)) :
    samples table before after ↔ Frodo.samples table before after := by
  refine and_congr_right fun (hl : after.length = before.length) => forall_iff fun i hi => ?_
  have hi : i < before.length / 2 := hi
  rw [word_eq after rfl (by omega), word_eq before rfl (by omega), sample_word_eq ht]

theorem all_small_iff (m : List (BitVec 8)) : all_small m ↔ Frodo.all_small m := by
  refine forall_iff fun i hi => ?_
  have hi : i < m.length / 2 := hi
  rw [word_eq m rfl (by omega)]
  rfl

theorem stored_eq {rows : List (BitVec 8)} {n stride count : Nat} (hn : 2 * n ≤ stride)
    (hl : rows.length = count * stride) {x y : Int} {r j : Nat} (hx : x = r) (hy : y = j)
    (hr : r < count) (hj : j < n) : stored rows stride x y = Frodo.stored rows stride r j := by
  subst hx hy
  have := row_lt hr (show 2 * j + 1 < stride by omega)
  rw [stored, Frodo.stored, index_eq rows (i := r * stride + 2 * j) (by simp) (by omega),
    index_eq rows (i := r * stride + 2 * j + 1) (by simp) (by omega)]

variable {n : Nat} {a : Int → Int → Int} {a' : Nat → Nat → Int} {x : Int} {first count : Nat}
  {s out : List (BitVec 8)}

theorem is_as_iff (_hx : x = first) (hs : s.length = 16 * n) (ho : out.length = 16 * count)
    (ha : ∀ r j : Nat, r < count → j < n → a (x + r) j = a' (first + r) j) :
    is_as n a x count s out ↔ Frodo.is_as n a' first count s out := by
  refine forall₂_iff (n := 8) fun r k hr hk => ?_
  rw [word_eq out (i := 8 * r + k) (by omega) (by omega),
    dot_eq (fun j hj => ha r j hr hj) fun j hj => word_row hs hk hj]

theorem is_sa_iff (tiled : Bool) (hn : n % 8 = 0) (hs : s.length = 16 * n)
    (ho : out.length = 16 * n) (ha : ∀ i j : Nat, i < n → j < n → a i j = a' i j) :
    is_sa tiled n a s out ↔ Frodo.is_sa tiled n a' s out := by
  refine forall₂_iff (m := 8) fun k j hk hj => ?_
  have := place_lt tiled hn hk hj
  rw [word_eq out (place_eq tiled n k j) (by omega),
    dot_eq (fun i hi => word_row hs hk hi) fun i hi => ha i j hi hj]

theorem is_sa_tile_iff (_hx : x = first) (hs : s.length = 16 * n) (ho : out.length = 128)
    (ha : ∀ i t : Nat, i < n → t < 8 → a i (x + t) = a' i (first + t)) :
    is_sa_tile n a x s out ↔ Frodo.is_sa_tile n a' first s out := by
  refine forall₂_iff (m := 8) (n := 8) fun k t hk ht => ?_
  rw [word_eq out (i := 8 * k + t) (by omega) (by omega),
    dot_eq (fun i hi => word_row hs hk hi) fun i hi => ha i t hi ht]

theorem adds_rows_iff (tiled : Bool) {before : List (BitVec 8)} (hn : n % 8 = 0) (hx : x = first)
    (hf : first + count ≤ n) (hs : s.length = 16 * n) (hb : before.length = 16 * n)
    (ho : out.length = 16 * n) (ha : ∀ r j : Nat, r < count → j < n → a r j = a' r j) :
    adds_rows tiled n a x count s before out ↔
      Frodo.adds_rows tiled n a' first count s before out := by
  refine forall₂_iff (m := 8) fun k j hk hj => ?_
  have := place_lt tiled hn hk hj
  have hw : ∀ r : Nat, r < count →
      word s (k * n + x + r) = Frodo.word s (k * n + first + r) := fun r hr =>
    word_eq s (by simp [hx]) (by have := row_lt hk (show first + r < n by omega); omega)
  rw [word_eq out (place_eq tiled n k j) (by omega),
    word_eq before (place_eq tiled n k j) (by omega), dot_eq hw fun r hr => ha r j hr hj]

theorem holds_operand_iff (layout : Layout) {table : List (BitVec 8)} (hn : n % 4 = 0)
    (ht : table.length = 32 * n + 256) (hs : s.length = 16 * n) :
    holds_operand layout table s n ↔ Frodo.holds_operand layout.spec table s n := by
  cases layout
  · refine forall₂_iff (m := 8) fun k i hk hi => ?_
    rw [word_eq table (i := 16 * i + 8 + k) (by omega) (by omega), word_row hs hk hi]
  · refine and_congr (forall₂_iff (m := 8) fun k i hk hi => ?_) (forall_iff (n := 8) fun k hk => ?_)
    · rw [index_eq table (i := 128 * (i / 4) + 64 + 4 * k + i % 4) (by omega) (by omega),
        word_row hs hk hi]
    · rw [word_eq table (i := 16 * n + 120 + k) (by omega) (by omega),
        sum_eq fun i hi => word_row hs hk hi]

theorem holds_terms_iff (layout : Layout) {table rk : List (BitVec 8)} (by_column : Bool)
    (hn : n % 4 = 0) (hlt : n ≤ 65536) (ht : table.length = 32 * n + 256) (hk : rk.length = 176) :
    holds_terms layout table rk by_column n ↔
      Frodo.holds_terms layout.spec table rk by_column n := by
  refine forall_iff fun i hi => ?_
  rw [← index_term_eq hk by_column (show i < 65536 by omega)]
  cases layout <;> dsimp only
  · exact iff_of_eq (congrArg (· = _) (subrange_eq table (i := 32 * i) (j := 32 * i + 16)
      (by omega) (by omega) (by omega) (by omega)))
  · exact iff_of_eq (congrArg (· = _) (subrange_eq table (i := 128 * (i / 4) + 16 * (i % 4))
      (j := 128 * (i / 4) + 16 * (i % 4) + 16) (by omega) (by omega) (by omega) (by omega)))

end FrodoAsm.Verus
