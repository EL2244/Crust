import Refine.GlazeLasting.Proof.Setup.Transfers.Small
/-! # The sums of the streams of one tree's leaves -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (read)

theorem read_add (f : ℕ → Fin 256) (i m n) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  apply List.ext_getElem (by simp [Mldsa.read])
  intro j h1 h2
  simp only [Mldsa.read, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split
  · rfl
  · congr 1; omega
theorem le_number (x : Bytes) {n} (h : x.length = n) : le n (number x) = x := by
  subst h
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem read_four (f : ℕ → Fin 256) : ((List.range 4).flatMap fun w => le 8 (number (read f (8 * w) 8))) = read f 0 32 := by
  simp only [le_number _ (read_length ..), List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (32 : ℕ) = 8 + 8 + 8 + 8 from rfl, read_add, read_add, read_add]
theorem bytes_four (x : Bytes) (h : 32 ≤ x.length) : ((List.range 4).flatMap fun w => le 8 (number ((x.drop (8 * w)).take 8))) = x.take 32 := by
  have e (w) (hw : w < 4) : le 8 (number ((x.drop (8 * w)).take 8)) = (x.drop (8 * w)).take 8 := le_number _ (by simp; omega)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), show (32 : ℕ) = 8 + 8 + 8 + 8 from rfl, List.take_add, List.take_add, List.take_add]
  simp
theorem bit_number (x : Bytes) (e : ℕ) : bit (number x) e = bitsOf x e := by
  induction x generalizing e with
  | nil => rw [bitsOf_high _ (by simp)]; exact bit_zero e
  | cons a x ih =>
    rw [number_cons]
    by_cases c : e < 8
    · have : bit (a.val + 256 * number x) e = bit ((a.val + 256 * number x) % 2 ^ 8) e := by rw [bit_mod, if_pos c]
      rw [this, show (a.val + 256 * number x) % 2 ^ 8 = a.val by omega]
      simp [bitsOf, flowBits, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    · obtain ⟨k, rfl⟩ : ∃ k, e = 8 + k := ⟨e - 8, by omega⟩
      rw [← bit_shr, Nat.shiftRight_eq_div_pow, show (a.val + 256 * number x) / 2 ^ 8 = number x by omega, ih]
      simp [bitsOf, flowBits, show (8 + k) / 8 = k / 8 + 1 by omega]
theorem bit_word (f : ℕ → Fin 256) (w : ℕ) {e : ℕ} (he : e < 64) : bit (number (read f (8 * w) 8)) e = flowBits f (64 * w + e) := by
  rw [bit_number]
  simp only [bitsOf, flowBits, Mldsa.read]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, show (64 * w + e) / 8 = 8 * w + e / 8 by omega, show (64 * w + e) % 8 = e % 8 by omega]

abbrev Four := Std.Array U64 4#usize
/-- The first twelve words of lane l hold the bits x. -/
def Lane (s : List Four) (l : ℕ) (x : Bits) : Prop := ∀ w < 12, ∀ e < 64, bit (s[w]!.val[l]!).val e = x (64 * w + e)
theorem fold_spec {x y : ℕ → Bits} (s : Std.Array Four 12#usize) (t : Std.Array Four 25#usize) (hs : ∀ l < 4, Lane s.val l (x l)) (ht : ∀ l < 4, Lane t.val l (y l)) :
    setup.transfers.fold s t ⦃ r => ∀ l < 4, Lane r.val l (x l + y l) ⦄ := by
  unfold setup.transfers.fold setup.transfers.fold_loop0
  have wv := words_val
  refine each_loop (·.val) _ (fun w a => ∀ l < 4, ∀ e < 64, bit (a.val[l]!).val e = (x l + y l) (64 * w + e)) _ _ _ (by simp [wv]) ?_ ?_
  · intro w it it' a hw e _ eq
    have hw : w.val < 12 := wv ▸ hw
    simp only [setup.transfers.fold_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (r : Std.Array Four 12#usize) => ∃ v, r.val = a.val.set w.val v ∧
      ∀ l < 4, ∀ e < 64, bit (v.val[l]!).val e = (x l + y l) (64 * w.val + e)) ?_ fun r ⟨v, h⟩ => (spec_ok _).2 ⟨_, v, rfl, h⟩
    unfold setup.transfers.fold_loop0_loop0
    refine index_loop _ (fun k (r : Std.Array Four 12#usize) => ∃ v, r.val = a.val.set w.val v ∧
      ∀ l < 4, ∀ e < 64, bit (v.val[l]!).val e = (if l < k then x l + y l else x l) (64 * w.val + e)) _ _ _ _ (by simp)
      ⟨a.val[w.val]!, by rw [getElem!_pos a.val _ (by simpa using hw)]; simp, fun l hl e he => by rw [eq]; simpa using hs l hl _ hw e he⟩ ?_ ?_
    · rintro l it it' r hl e ⟨v, h1, h2⟩
      have hl : l.val < 4 := by simpa using hl
      simp only [setup.transfers.fold_loop0_loop0.body, e, bind_tc_ok, lift]
      have ev : r.val[w.val]'(by simpa using hw) = v := by simp [h1]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨p', hp'⟩
      step as ⟨q', hq'⟩
      step as ⟨u, back, hu, hb⟩
      step as ⟨u', hu'⟩
      refine ⟨_, rfl, u', by simp [hb, h1], fun j hj e he => ?_⟩
      rw [hu', Array.set_val_eq, hu, ev]
      by_cases c : j = l.val
      · subst c
        rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hj, rfl⟩, UScalar.val_xor, bit_xor, hq', hq, ← getElem!_pos p.val, ← getElem!_pos p'.val, hp', hp, ev,
          h2 _ hj e he, ← getElem!_pos t.val, ht _ hj _ hw e he]
        simp
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), h2 j hj e he]
        congr 1; split_ifs <;> first | rfl | omega
    · rintro it it' r e ⟨v, h1, h2⟩
      simp only [setup.transfers.fold_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, v, h1, fun l hl e he => by rw [h2 l hl e he, if_pos (by simpa using hl)]⟩
  · intro it it' r e _ h _
    simp only [setup.transfers.fold_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun l hl w hw => h w (wv ▸ hw) l hl⟩
theorem add_lane_spec {x y} (o : Slice U8) (s : Std.Array Four 12#usize) (l : Usize) (ho : Has o.val x) (small : o.val.length ≤ 96) (hl : l.val < 4)
    (hs : Lane s.val l.val y) : setup.transfers.add_lane o s l ⦃ r => r.val.length = o.val.length ∧ Has r.val (x + y) ⦄ := by
  unfold setup.transfers.add_lane setup.transfers.add_lane_loop
  refine each_loop (·.val) _ (fun j v => ∀ e < 8, bit v.val e = (x + y) (8 * j + e)) _ _ _ (by simp) ?_ ?_
  · intro i it it' a hi e l eq
    have hi : i.val < o.val.length := by simpa using hi
    simp only [setup.transfers.add_lane_loop.body, e, bind_tc_ok, lift]
    step as ⟨i0, h0⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4, _⟩
    step as ⟨v, hv⟩
    step as ⟨a', ha⟩
    refine ⟨_, v ^^^ UScalar.cast .U8 i4, rfl, by simp [ha], fun e he => ?_⟩
    rw [UScalar.val_xor, bit_xor, bit_low8 _ he, h4, bit_shr, hv, hq, ← getElem!_pos a.val, eq, ho _ hi e he, ← getElem!_pos p.val, hp, ← getElem!_pos s.val,
      hs _ (by omega) _ (by omega), show 64 * i0.val + (i3.val + e) = 8 * i.val + e by omega]; rfl
  · intro it it' a e l h _
    simp only [setup.transfers.add_lane_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, fun j hj => h j (by simpa [l] using hj)⟩

/-! ## Sums by lane -/
section
variable (g : ℕ → Bits)
/-- The sum over the groups before k, in lane l, of the places with bit i, or of all. -/
def part (i k l : ℕ) : Bits := ∑ γ ∈ range k, if i = 8 ∨ (2 ≤ i ∧ (4 * γ).testBit i) then g (4 * γ + l) else 0
def total (i : ℕ) : Bits := ∑ y ∈ range 256 with i = 8 ∨ y.testBit i, g y
def lanesTo (i k : ℕ) : Bits := ∑ l ∈ range k, if 2 ≤ i ∨ l.testBit i then part g (if 2 ≤ i then i else 8) 64 l else 0
theorem by_four (F : ℕ → Bits) (t : ℕ) : ∑ y ∈ range (4 * t), F y = ∑ l ∈ range 4, ∑ γ ∈ range t, F (4 * γ + l) := by
  induction t with
  | zero => simp
  | succ t ih => rw [show 4 * (t + 1) = 4 * t + 4 by ring, sum_range_add, ih, ← sum_add_distrib]; simp only [sum_range_succ (n := t)]
theorem high_place : ∀ i < 9, ∀ γ < 64, ∀ l < 4, (4 * γ + l).testBit i = if 2 ≤ i then (4 * γ).testBit i else l.testBit i := by decide +kernel
theorem lanes_total {i : ℕ} (hi : i < 9) : lanesTo g i 4 = total g i := by
  rw [total, sum_filter, show 256 = 4 * 64 from rfl, by_four, lanesTo]
  refine sum_congr rfl fun l hl => ?_
  have hp := fun γ (hγ : γ ∈ range 64) => high_place i hi γ (mem_range.1 hγ) l (mem_range.1 hl)
  by_cases c : 2 ≤ i
  · rw [if_pos (.inl c), if_pos c, part]
    exact sum_congr rfl fun γ hγ => by simp only [hp γ hγ, c, if_true, true_and]
  · rw [if_neg c]
    have n8 : i ≠ 8 := by omega
    by_cases d : l.testBit i
    · rw [if_pos (.inr d), part]
      exact sum_congr rfl fun γ hγ => by simp only [hp γ hγ, c, d, if_false, if_true, true_or, or_true]
    · rw [if_neg (by simp [c, d])]
      exact (sum_eq_zero fun γ hγ => by simp only [hp γ hγ, c, d, n8, if_false, false_or, Bool.false_eq_true]).symm
end
end Refine.GlazeLasting.Setup.Turns
