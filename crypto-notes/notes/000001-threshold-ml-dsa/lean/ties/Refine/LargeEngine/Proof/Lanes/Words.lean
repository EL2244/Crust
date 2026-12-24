import Refine.LargeEngine.Statement.Readings
import Rust.Std.Spec
/-! Lanes of lists of words. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
variable {ρ : Ring} {ty : UScalarTy} {l l' r : List (UScalar ty)}

/-! ## Sizes -/
theorem per_pos (ρ : Ring) : 0 < per ρ := by cases ρ <;> simp [per]
theorem per_le (ρ : Ring) : per ρ ≤ 64 := by cases ρ <;> simp [per]
theorem per_of_ne (h : ρ ≠ .Bit) : per ρ = 1 := by cases ρ <;> simp_all [per]
theorem one_lt_size (ρ : Ring) : 1 < size ρ := by cases ρ <;> simp [size, q]
theorem size_pos (ρ : Ring) : 0 < size ρ := by have := one_lt_size ρ; omega
theorem pub_pos (ρ : Ring) : 0 < pub ρ := by cases ρ <;> simp [pub, q]
instance sizeNeZero (ρ : Ring) : NeZero (size ρ) := ⟨(size_pos ρ).ne'⟩
instance pubNeZero (ρ : Ring) : NeZero (pub ρ) := ⟨(pub_pos ρ).ne'⟩
theorem size_dvd_pub (ρ : Ring) : size ρ ∣ pub ρ := by cases ρ <;> simp only [size, pub] <;> first | rfl | norm_num
theorem block_pos (ρ : Ring) : 0 < blockOf ρ := by cases ρ <;> simp [blockOf]
theorem block_le (ρ : Ring) : blockOf ρ ≤ 32 := by cases ρ <;> simp [blockOf]
theorem wordsFor_of_ne (h : ρ ≠ .Bit) (n : ℕ) : wordsFor ρ n = n := by simp [wordsFor, per_of_ne h]
theorem wordsFor_bit (n : ℕ) : wordsFor .Bit n = (n + 63) / 64 := rfl
theorem le_wordsFor (ρ : Ring) (n : ℕ) : n ≤ per ρ * wordsFor ρ n := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem wordsFor_le (ρ : Ring) (n : ℕ) : wordsFor ρ n ≤ n := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem wordsFor_lt (ρ : Ring) (n : ℕ) : per ρ * wordsFor ρ n < n + per ρ := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem wordsFor_mul (ρ : Ring) (n : ℕ) : wordsFor ρ (per ρ * n) = n := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem wordsFor_mono (ρ : Ring) {m n : ℕ} (h : m ≤ n) : wordsFor ρ m ≤ wordsFor ρ n := Nat.div_le_div_right (by omega)

/-! ## Lanes -/
/-- Lane k of the word w. -/
def pick (ρ : Ring) (w k : ℕ) : ℕ := match ρ with | .Bit => (w.testBit k).toNat | _ => w
theorem lane_eq (ρ : Ring) (l : List (UScalar ty)) (i : ℕ) : lane ρ l i = pick ρ ((nats l).getD (i / per ρ) 0) (i % per ρ) := by
  cases ρ <;> simp [lane, pick, per]
@[simp] theorem pick_zero (ρ : Ring) (k : ℕ) : pick ρ 0 k = 0 := by cases ρ <;> simp [pick]
theorem nats_getD (l : List (UScalar ty)) (k : ℕ) : (nats l).getD k 0 = (l[k]?.map (·.val)).getD 0 := by
  simp [nats, List.getD_eq_getElem?_getD]
theorem nats_getD_of_lt {k : ℕ} (h : k < l.length) : (nats l).getD k 0 = l[k].val := by
  rw [nats_getD, List.getElem?_eq_getElem h]; rfl
theorem bang {α : Type} [Inhabited α] {l : List α} {k : ℕ} (h : k < l.length) : l[k]! = l[k] := getElem!_pos l k h
theorem nats_getD! (l : List (UScalar ty)) (k : ℕ) : (nats l).getD k 0 = l[k]!.val := by
  rw [nats_getD, List.getElem!_eq_getElem?_getD]; cases l[k]? <;> simp
theorem lane_of_ne (h : ρ ≠ .Bit) (l : List (UScalar ty)) (i : ℕ) : lane ρ l i = (nats l).getD i 0 := by cases ρ <;> simp_all [lane]
/-- Lanes in equal words at equal places are equal. -/
theorem lane_congr {i j : ℕ} (h : l[i / per ρ]? = l'[j / per ρ]?) (e : i % per ρ = j % per ρ) : lane ρ l i = lane ρ l' j := by
  rw [lane_eq, lane_eq, nats_getD, nats_getD, h, e]
/-- Lane k of word a. -/
theorem lane_word {a b k : ℕ} (h : l[a]? = l'[b]?) (hk : k < per ρ) : lane ρ l (per ρ * a + k) = lane ρ l' (per ρ * b + k) :=
  lane_congr (by rw [Nat.mul_add_div (per_pos ρ), Nat.mul_add_div (per_pos ρ), Nat.div_eq_of_lt hk]; exact h) (by simp)
theorem lane_past {i : ℕ} (h : per ρ * l.length ≤ i) : lane ρ l i = 0 := by
  have : l.length ≤ i / per ρ := (Nat.le_div_iff_mul_le (per_pos ρ)).2 (by rwa [Nat.mul_comm])
  rw [lane_eq, nats_getD, List.getElem?_eq_none this]; simp
@[simp] theorem lane_nil (i : ℕ) : lane ρ ([] : List (UScalar ty)) i = 0 := lane_past (by simp)
theorem div_lt_iff {i n : ℕ} : i / per ρ < n ↔ i < per ρ * n := by rw [Nat.div_lt_iff_lt_mul (per_pos ρ), Nat.mul_comm]
theorem lane_take (l : List (UScalar ty)) (n i : ℕ) : lane ρ (l.take n) i = if i < per ρ * n then lane ρ l i else 0 := by
  split
  · exact lane_congr (by rw [List.getElem?_take, if_pos (div_lt_iff.2 ‹_›)]) rfl
  · exact lane_past ((Nat.mul_le_mul_left _ (List.length_take_le ..)).trans (by omega))
theorem lane_drop (l : List (UScalar ty)) (n i : ℕ) : lane ρ (l.drop n) i = lane ρ l (per ρ * n + i) :=
  lane_congr (by rw [List.getElem?_drop, Nat.mul_add_div (per_pos ρ)]) (by simp)
theorem lane_append (l m : List (UScalar ty)) (i : ℕ) :
    lane ρ (l ++ m) i = if i < per ρ * l.length then lane ρ l i else lane ρ m (i - per ρ * l.length) := by
  split
  · exact lane_congr (List.getElem?_append_left (div_lt_iff.2 ‹_›)) rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ‹_›)
    rw [← lane_drop]; simp
theorem lane_slice (l : List (UScalar ty)) (a b i : ℕ) :
    lane ρ (l.slice a b) i = if i < per ρ * (b - a) then lane ρ l (per ρ * a + i) else 0 := by rw [List.slice, lane_take, lane_drop]
theorem lane_set (l : List (UScalar ty)) (k : ℕ) (v : UScalar ty) (i : ℕ) :
    lane ρ (l.set k v) i = if i / per ρ = k ∧ k < l.length then pick ρ v.val (i % per ρ) else lane ρ l i := by
  split
  · rename_i h
    rw [lane_eq, nats_getD, h.1, List.getElem?_set_self h.2]; rfl
  · rename_i h
    refine lane_congr ?_ rfl
    by_cases e : k = i / per ρ
    · rw [List.set_eq_of_length_le (by omega)]
    · exact List.getElem?_set_ne e
theorem lane_replicate (n : ℕ) (z : UScalar ty) (i : ℕ) :
    lane ρ (List.replicate n z) i = if i < per ρ * n then pick ρ z.val (i % per ρ) else 0 := by
  split
  · rw [lane_eq, nats_getD, List.getElem?_replicate, if_pos (div_lt_iff.2 ‹_›)]; rfl
  · exact lane_past (by simp; omega)
theorem lane_zeros {z : UScalar ty} (h : z.val = 0) (n i : ℕ) : lane ρ (List.replicate n z) i = 0 := by simp [lane_replicate, h]
theorem setSlice_eq {α : Type} (l s : List α) {a : ℕ} (h : a + s.length ≤ l.length) :
    l.setSlice! a s = l.take a ++ (s ++ l.drop (a + s.length)) := by
  simp only [List.setSlice!, show min s.length (l.length - a) = s.length by omega, List.take_length, List.append_assoc]
theorem lane_setSlice (l s : List (UScalar ty)) {a : ℕ} (h : a + s.length ≤ l.length) (i : ℕ) : lane ρ (l.setSlice! a s) i =
    if per ρ * a ≤ i ∧ i < per ρ * (a + s.length) then lane ρ s (i - per ρ * a) else lane ρ l i := by
  rw [setSlice_eq l s h, lane_append, lane_append, lane_take, lane_drop, List.length_take, min_eq_left (by omega), Nat.mul_add]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem lane_bit_lt (l : List (UScalar ty)) (i : ℕ) : lane .Bit l i < 2 := Bool.toNat_lt _
theorem lane_lt_word (l : List (UScalar ty)) (i : ℕ) : lane ρ l i < 2 ^ ty.numBits := by
  by_cases h : ρ = .Bit
  · subst h; exact (lane_bit_lt l i).trans_le (Nat.one_lt_two_pow ty.numBits_nonzero)
  · rw [lane_of_ne h, nats_getD!]; exact l[i]!.hBounds
/-- Words with the same lanes are equal. -/
theorem lane_ext (k : ty = wordOf ρ) (h : l.length = l'.length) (e : ∀ i < per ρ * l.length, lane ρ l i = lane ρ l' i) : l = l' := by
  refine List.ext_getElem h fun a h1 h2 => UScalar.eq_of_val_eq ?_
  by_cases b : ρ = .Bit
  · subst b k
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases c : j < 64
    · have := e (64 * a + j) (by simp only [per]; omega)
      simp only [lane, show (64 * a + j) / 64 = a by omega, show (64 * a + j) % 64 = j by omega, nats_getD_of_lt h1,
        nats_getD_of_lt h2] at this
      revert this
      cases l[a].val.testBit j <;> cases l'[a].val.testBit j <;> simp
    · have p : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l[a].hBounds p), Nat.testBit_lt_two_pow (lt_of_lt_of_le l'[a].hBounds p)]
  · have := e a (by rw [per_of_ne b]; omega)
    rwa [lane_of_ne b, lane_of_ne b, nats_getD_of_lt h1, nats_getD_of_lt h2] at this

/-! ## The same in the ring of values -/
theorem see_congr {i j : ℕ} (h : l[i / per ρ]? = l'[j / per ρ]?) (e : i % per ρ = j % per ρ) : see ρ l i = see ρ l' j := by
  rw [see, see, lane_congr h e]
theorem see_word {a b k : ℕ} (h : l[a]? = l'[b]?) (hk : k < per ρ) : see ρ l (per ρ * a + k) = see ρ l' (per ρ * b + k) := by
  rw [see, see, lane_word h hk]
theorem see_past {i : ℕ} (h : per ρ * l.length ≤ i) : see ρ l i = 0 := by simp [see, lane_past h]
@[simp] theorem see_nil (i : ℕ) : see ρ ([] : List (UScalar ty)) i = 0 := see_past (by simp)
theorem see_take (l : List (UScalar ty)) (n i : ℕ) : see ρ (l.take n) i = if i < per ρ * n then see ρ l i else 0 := by
  simp only [see, lane_take]; split <;> simp
theorem see_drop (l : List (UScalar ty)) (n i : ℕ) : see ρ (l.drop n) i = see ρ l (per ρ * n + i) := by simp only [see, lane_drop]
theorem see_append (l m : List (UScalar ty)) (i : ℕ) :
    see ρ (l ++ m) i = if i < per ρ * l.length then see ρ l i else see ρ m (i - per ρ * l.length) := by
  simp only [see, lane_append]; split <;> rfl
theorem see_slice (l : List (UScalar ty)) (a b i : ℕ) :
    see ρ (l.slice a b) i = if i < per ρ * (b - a) then see ρ l (per ρ * a + i) else 0 := by rw [List.slice, see_take, see_drop]
theorem see_set (l : List (UScalar ty)) (k : ℕ) (v : UScalar ty) (i : ℕ) :
    see ρ (l.set k v) i = if i / per ρ = k ∧ k < l.length then (pick ρ v.val (i % per ρ) : ZMod (size ρ)) else see ρ l i := by
  simp only [see, lane_set]; split <;> rfl
theorem see_zeros {z : UScalar ty} (h : z.val = 0) (n i : ℕ) : see ρ (List.replicate n z) i = 0 := by simp [see, lane_zeros h]
theorem see_setSlice (l s : List (UScalar ty)) {a : ℕ} (h : a + s.length ≤ l.length) (i : ℕ) : see ρ (l.setSlice! a s) i =
    if per ρ * a ≤ i ∧ i < per ρ * (a + s.length) then see ρ s (i - per ρ * a) else see ρ l i := by
  simp only [see, lane_setSlice l s h]; split <;> rfl

/-! ## Reduced words -/
theorem reduced_bit (l : List (UScalar ty)) : Reduced .Bit l := lane_bit_lt l
theorem reduced_of_ne (k : ty = wordOf ρ) (h : ρ ≠ .Q) (l : List (UScalar ty)) : Reduced ρ l := by
  subst k
  cases ρ
  exacts [reduced_bit l, lane_lt_word l, lane_lt_word l, (h rfl).elim, lane_lt_word l]
theorem reduced_iff (h : ρ ≠ .Bit) : Reduced ρ l ↔ ∀ x ∈ l, x.val < size ρ := by
  refine ⟨fun e x hx => ?_, fun e i => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := e i
    rwa [lane_of_ne h, nats_getD_of_lt hi] at this
  · by_cases c : i < l.length
    · rw [lane_of_ne h, nats_getD_of_lt c]; exact e _ (List.getElem_mem c)
    · rw [lane_past (by rw [per_of_ne h]; omega)]; exact size_pos ρ
theorem reduced_q : Reduced .Q l ↔ ∀ x ∈ l, x.val < q := reduced_iff (by simp)
theorem reduced_of_subset (h : Reduced ρ l) (s : l' ⊆ l) : Reduced ρ l' := by
  by_cases b : ρ = .Bit
  · subst b; exact reduced_bit _
  · exact (reduced_iff b).2 fun x hx => (reduced_iff b).1 h x (s hx)
theorem reduced_of_lt (h : ∀ i < per ρ * l.length, lane ρ l i < size ρ) : Reduced ρ l := fun i => by
  by_cases c : i < per ρ * l.length
  · exact h i c
  · rw [lane_past (by omega)]; exact size_pos ρ
theorem reduced_nil : Reduced ρ ([] : List (UScalar ty)) := fun _ => by simp [size_pos]
theorem reduced_zeros {z : UScalar ty} (h : z.val = 0) (n : ℕ) : Reduced ρ (List.replicate n z) := fun i => by
  rw [lane_zeros h]; exact size_pos ρ
theorem _root_.Refine.LargeEngine.Reduced.take (h : Reduced ρ l) (n : ℕ) : Reduced ρ (l.take n) := reduced_of_subset h (List.take_subset ..)
theorem _root_.Refine.LargeEngine.Reduced.drop (h : Reduced ρ l) (n : ℕ) : Reduced ρ (l.drop n) := reduced_of_subset h (List.drop_subset ..)
theorem _root_.Refine.LargeEngine.Reduced.slice (h : Reduced ρ l) (a b : ℕ) : Reduced ρ (l.slice a b) := (h.drop a).take _
theorem _root_.Refine.LargeEngine.Reduced.append (h : Reduced ρ l) (h' : Reduced ρ l') : Reduced ρ (l ++ l') := fun i => by
  rw [lane_append]; split <;> [exact h _; exact h' _]
theorem _root_.Refine.LargeEngine.Reduced.setSlice (h : Reduced ρ l) (h' : Reduced ρ l') (a : ℕ) : Reduced ρ (l.setSlice! a l') :=
  ((h.take _).append (h'.take _)).append (h.drop _)
theorem _root_.Refine.LargeEngine.Reduced.set (h : Reduced ρ l) (k : ℕ) {v : UScalar ty} (hv : ρ ≠ .Bit → v.val < size ρ) :
    Reduced ρ (l.set k v) := by
  by_cases b : ρ = .Bit
  · subst b; exact reduced_bit _
  · refine (reduced_iff b).2 fun x hx => ?_
    rcases List.mem_or_eq_of_mem_set hx with e | rfl
    exacts [(reduced_iff b).1 h x e, hv b]
theorem _root_.Refine.LargeEngine.Reduced.val_see (h : Reduced ρ l) (i : ℕ) : (see ρ l i).val = lane ρ l i := ZMod.val_cast_of_lt (h i)
theorem lane_eq_of_see (h : Reduced ρ l) (h' : Reduced ρ l') {i j : ℕ} (e : see ρ l i = see ρ l' j) : lane ρ l i = lane ρ l' j := by
  rw [← h.val_see, ← h'.val_see, e]
theorem lane_zero_of_see (h : Reduced ρ l) {i : ℕ} (e : see ρ l i = 0) : lane ρ l i = 0 := by rw [← h.val_see, e, ZMod.val_zero]
/-- A reduced lane is the residue of its value. -/
theorem lane_eq_toNat (h : Reduced ρ l) {i : ℕ} {x : ℤ} (e : see ρ l i = x) : lane ρ l i = (x % size ρ).toNat := by
  rw [← h.val_see, e, ← ZMod.val_intCast, Int.toNat_natCast]
theorem low_of_see (h : Reduced ρ l) {i : ℕ} {x : ℤ} (e : see ρ l i = x) (bits : ℕ) : low ρ bits x = lane ρ l i % 2 ^ bits := by
  rw [low, lane_eq_toNat h e]
theorem see_ext (k : ty = wordOf ρ) (h : l.length = l'.length) (hl : Reduced ρ l) (hl' : Reduced ρ l')
    (e : ∀ i < per ρ * l.length, see ρ l i = see ρ l' i) : l = l' := lane_ext k h fun i hi => lane_eq_of_see hl hl' (e i hi)

/-! ## Became -/
section
variable {f f' : ℕ → ZMod (size ρ)}
theorem _root_.Refine.LargeEngine.Became.length (h : Became ρ l r f) : r.length = l.length := h.1
theorem _root_.Refine.LargeEngine.Became.reduced (h : Became ρ l r f) : Reduced ρ r := h.2.1
theorem _root_.Refine.LargeEngine.Became.see (h : Became ρ l r f) {i : ℕ} (hi : i < per ρ * l.length) : see ρ r i = f i := h.2.2 i hi
theorem _root_.Refine.LargeEngine.Became.congr (h : Became ρ l r f) (e : ∀ i < per ρ * l.length, f i = f' i) : Became ρ l r f' :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2 i hi).trans (e i hi)⟩
theorem became_self (h : Reduced ρ l) : Became ρ l l (see ρ l) := ⟨rfl, h, fun _ _ => rfl⟩
/-- A second change, whose lanes are f' on the lanes of r. -/
theorem _root_.Refine.LargeEngine.Became.trans {s : List (UScalar ty)} (h : Became ρ l r f) (h' : Became ρ r s f') : Became ρ l s f' :=
  ⟨h'.1.trans h.1, h'.2.1, fun i hi => h'.2.2 i (h.1 ▸ hi)⟩
end

/-! ## Plane -/
section
variable {n : ℕ} {f g : ℕ → ℤ}
theorem _root_.Refine.LargeEngine.Plane.room (h : Plane ρ n l f) : n ≤ per ρ * l.length := h.length ▸ le_wordsFor ρ n
theorem _root_.Refine.LargeEngine.Plane.see (h : Plane ρ n l f) (i : ℕ) : see ρ l i = if i < n then (f i : ZMod (size ρ)) else 0 := by
  split
  · exact h.inside i ‹_›
  · simp [LargeEngine.see, h.outside i (by omega)]
theorem plane_of_see (hl : l.length = wordsFor ρ n) (hr : Reduced ρ l)
    (e : ∀ i < per ρ * wordsFor ρ n, see ρ l i = if i < n then (f i : ZMod (size ρ)) else 0) : Plane ρ n l f := by
  refine ⟨hl, hr, fun i hi => by rw [e i (hi.trans_le (le_wordsFor ρ n)), if_pos hi], fun i hi => ?_⟩
  by_cases c : i < per ρ * wordsFor ρ n
  · exact lane_zero_of_see hr (by rw [e i c, if_neg (by omega)])
  · exact lane_past (by rw [hl]; omega)
theorem _root_.Refine.LargeEngine.Plane.lane (h : Plane ρ n l f) {i : ℕ} (hi : i < n) : lane ρ l i = (f i % size ρ).toNat :=
  lane_eq_toNat h.reduced (h.inside i hi)
theorem _root_.Refine.LargeEngine.Plane.low (h : Plane ρ n l f) {i : ℕ} (hi : i < n) (bits : ℕ) :
    low ρ bits (f i) = LargeEngine.lane ρ l i % 2 ^ bits := low_of_see h.reduced (h.inside i hi) bits
theorem _root_.Refine.LargeEngine.Plane.congr (h : Plane ρ n l f) (e : ∀ i < n, (f i : ZMod (size ρ)) = g i) : Plane ρ n l g :=
  ⟨h.length, h.reduced, fun i hi => (h.inside i hi).trans (e i hi), h.outside⟩
/-- A change of a plane's words whose lanes are g inside and zero outside. -/
theorem _root_.Refine.LargeEngine.Became.plane {k : ℕ → ZMod (size ρ)} (h : Became ρ l r k) (hl : l.length = wordsFor ρ n)
    (e : ∀ i < per ρ * wordsFor ρ n, k i = if i < n then (g i : ZMod (size ρ)) else 0) : Plane ρ n r g :=
  plane_of_see (h.1.trans hl) h.2.1 fun i hi => (h.2.2 i (hl ▸ hi)).trans (e i hi)
/-- A plane to which the values d are added, with d zero outside. -/
theorem _root_.Refine.LargeEngine.Plane.add {d : ℕ → ZMod (size ρ)} (h : Plane ρ n l f)
    (hb : Became ρ l r fun i => LargeEngine.see ρ l i + d i) (e : ∀ i < n, (f i : ZMod (size ρ)) + d i = g i)
    (z : ∀ i, n ≤ i → i < per ρ * wordsFor ρ n → d i = 0) : Plane ρ n r g :=
  hb.plane h.length fun i hi => by
    rw [h.see]; split
    · exact e i ‹_›
    · rw [z i (by omega) hi, add_zero]
theorem plane_zeros {z : UScalar ty} (h : z.val = 0) (n : ℕ) : Plane ρ n (List.replicate (wordsFor ρ n) z) fun _ => 0 :=
  ⟨by simp, reduced_zeros h _, fun i _ => by simp [see_zeros h], fun i _ => lane_zeros h _ i⟩
theorem plane_self (hl : l.length = wordsFor ρ n) (hr : Reduced ρ l) (z : ∀ i, n ≤ i → lane ρ l i = 0) :
    Plane ρ n l fun i => lane ρ l i := ⟨hl, hr, fun i _ => by simp [see], z⟩
theorem _root_.Refine.LargeEngine.Plane.unique (k : ty = wordOf ρ) (h : Plane ρ n l f) (h' : Plane ρ n l' f) : l = l' :=
  see_ext k (h.length.trans h'.length.symm) h.reduced h'.reduced fun i _ => by rw [h.see, h'.see]
end

end Refine.LargeEngine.Proof
