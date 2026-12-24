import Refine.GlazeLasting.Proof.Setup.Transfers.Small
/-! # Columns side by side -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)

theorem sum_bits : ∀ a b c d e f g h : ZMod 2, ∀ k < 8, bit ((∑ i ∈ range 8, 2 ^ i * ([a, b, c, d, e, f, g, h].getD i 0).val) % 256) k =
    [a, b, c, d, e, f, g, h].getD k 0 := by decide +kernel
theorem has_of_bytes {l : List U8} {n x} (h : bytes l = bytesOf n x) : l.length = n ∧ Has l x := by
  have len : l.length = n := by simpa using congrArg List.length h
  refine ⟨len, fun i hi k hk => ?_⟩
  have hk : k < 8 := hk
  have := List.getElem_of_eq h (i := i) (by simpa using hi)
  simp only [Rust.bytes, bytesOf, List.getElem_map, List.getElem_range] at this
  have e := congrArg Fin.val this
  have := sum_bits (x (8 * i)) (x (8 * i + 1)) (x (8 * i + 2)) (x (8 * i + 3)) (x (8 * i + 4)) (x (8 * i + 5)) (x (8 * i + 6)) (x (8 * i + 7)) k hk
  rw [getElem!_pos l i hi, show l[i].val = _ from e]
  show bit (_ % 256) k = x (8 * i + k)
  simp only [sum_range_succ, range_zero, sum_empty] at this ⊢
  refine Eq.trans this ?_
  interval_cases k <;> rfl
variable {x : List U8} {k n : ℕ} {col : ℕ → Bits}
theorem chunk_at (h : x.length = k * n) {c i : ℕ} (hc : c < k) (hi : i < n) : ((x.drop (c * n)).take n)[i]! = x[c * n + i]! ∧ c * n + n ≤ k * n := by
  have up : c * n + n ≤ k * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  exact ⟨by rw [getElem!_pos _ i (by simp; omega), getElem!_pos x _ (by omega)]; simp, up⟩
theorem Cols.room (h : Cols x k n col) {c : ℕ} (hc : c < k) : c * n + n ≤ x.length := by
  rw [h.1, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
theorem Cols.at (h : Cols x k n col) {c i e : ℕ} (hc : c < k) (hi : i < n) (he : e < 8) : bit x[c * n + i]!.val e = col c (8 * i + e) := by
  have := h.room hc
  rw [← (chunk_at h.1 hc hi).1]; exact h.2 c hc i (by simp; omega) e he
theorem Cols.of (hl : x.length = k * n) (h : ∀ c < k, ∀ i < n, ∀ e < 8, bit x[c * n + i]!.val e = col c (8 * i + e)) : Cols x k n col :=
  ⟨hl, fun c hc i hi e he => by
    have hi : i < n := by simp at hi; omega
    rw [(chunk_at hl hc hi).1]; exact h c hc i hi e he⟩
theorem Cols.congr (h : Cols x k n col) {col' : ℕ → Bits} (e : ∀ c < k, col c = col' c) : Cols x k n col' := ⟨h.1, fun c hc => e c hc ▸ h.2 c hc⟩
theorem cols_zero (k n : ℕ) : Cols (List.replicate (k * n) 0#u8) k n 0 := .of (by simp) fun c hc i hi e _ => by
  have := (chunk_at (x := List.replicate (k * n) 0#u8) (by simp) hc hi).2
  rw [getElem!_pos _ _ (by simp; omega)]; simp
/-- m columns take the places from a on. -/
theorem Cols.put (h : Cols x k n col) {y : List U8} {a m : ℕ} {new : ℕ → Bits} (hy : Cols y m n new) (ha : a + m ≤ k) :
    Cols (x.setSlice! (a * n) y) k n fun c => if a ≤ c ∧ c < a + m then new (c - a) else col c := by
  refine .of (by simp [h.1]) fun c hc i hi e he => ?_
  have l := hy.1; have lx := h.1
  have up : a * n + m * n ≤ k * n := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ ha
  split_ifs with q
  · obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    have := hy.room (c := d) (by omega)
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by rw [Nat.add_mul]; omega), Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact hy.at (by omega) hi he
  · rw [List.getElem!_setSlice!_same _ _ _ _ ?_, h.at hc hi he]
    rcases Nat.lt_or_ge c a with lt | ge
    · have : c * n + n ≤ a * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
      omega
    · have : a * n + m * n ≤ c * n := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
theorem cols_one {y : List U8} {z : Bits} (hl : y.length = n) (h : Has y z) : Cols y 1 n fun _ => z :=
  ⟨by omega, fun c hc => by obtain rfl : c = 0 := by omega
                            simpa using h.take n⟩
theorem Cols.set (h : Cols x k n col) {y : List U8} {c : ℕ} {z : Bits} (hl : y.length = n) (hy : Has y z) (hc : c < k) :
    Cols (x.setSlice! (c * n) y) k n (Function.update col c z) :=
  (h.put (cols_one hl hy) hc).congr fun d _ => by
    by_cases e : d = c
    · simp [e]
    · rw [if_neg (by omega), Function.update_of_ne e]
theorem Cols.take (h : Cols x k n col) {m : ℕ} (hm : m ≤ k) : Cols (x.take (m * n)) m n col := by
  have up := Nat.mul_le_mul_right n hm
  refine .of (by simp [h.1]; omega) fun c hc i hi e he => ?_
  have : c * n + n ≤ m * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  have l := h.1
  rw [← h.at (by omega) hi he, getElem!_pos _ _ (by simp; omega), getElem!_pos x _ (by omega), List.getElem_take]
/-- The eight columns of tree b enter. -/
theorem Cols.tree {f : ℕ → ℕ → Bits} {b : ℕ} (h : Cols x 216 n fun c => if c < 8 * b then f (c / 8) (c % 8) else 0) {y : List U8} {g : ℕ → Bits} (hy : Cols y 9 n g)
    (e : ∀ i < 8, g i = f b i) (hb : b < 27) : Cols (x.setSlice! (8 * b * n) (y.take (8 * n))) 216 n fun c => if c < 8 * (b + 1) then f (c / 8) (c % 8) else 0 := by
  refine (h.put (hy.take (by omega)) (by omega)).congr fun c _ => ?_
  split_ifs with p1 p2 p3 <;> first | omega | rfl | skip
  rw [e _ (by omega), show c / 8 = b by omega, show c % 8 = c - 8 * b by omega]
theorem Cols.last (h : Cols x (k + 1) n col) : (x.drop (k * n)).length = n ∧ Has (x.drop (k * n)) (col k) := by
  have l : (x.drop (k * n)).length = n := by simp [h.1, Nat.succ_mul]
  exact ⟨l, by have := h.2 k (by omega); rwa [List.take_of_length_le l.le] at this⟩
theorem cols_iff : Cols x k n col ↔ bytes x = (List.range k).flatMap fun c => bytesOf n (col c) := by
  induction k generalizing x with
  | zero => simp [Cols, Rust.bytes]
  | succ k ih =>
    rw [flat_succ]
    constructor
    · intro h
      rw [← List.take_append_drop (k * n) x, bytes_append, ih.1 (h.take (by omega)), h.last.2.bytes, h.last.1]
    · intro h
      have l := flat_length (fun c => bytesOf n (col c)) n (by simp) k
      have lx : x.length = (k + 1) * n := by have := congrArg List.length h; simp only [bytes_length, List.length_append, l, bytesOf_length] at this; rw [this]; ring
      rw [← List.take_append_drop (k * n) x, bytes_append] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [l]; simp [lx, Nat.succ_mul, Nat.mul_comm])
      have a := ih.2 h1; have b := has_of_bytes h2
      refine .of lx fun c hc i hi e he => ?_
      rcases Nat.lt_or_ge c k with lt | ge
      · have := a.room lt
        simp only [List.length_take] at this
        rw [← a.at lt hi he, getElem!_pos x _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_take]
      · obtain rfl : c = k := by omega
        have := b.2 i (by omega) e he
        rw [getElem!_pos _ _ (by omega), List.getElem_drop] at this
        rw [getElem!_pos x _ (by rw [lx, Nat.succ_mul]; omega)]; exact this
end Refine.GlazeLasting.Setup.Turns
