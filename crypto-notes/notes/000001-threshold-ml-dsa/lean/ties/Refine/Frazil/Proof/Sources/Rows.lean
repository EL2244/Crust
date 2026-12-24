import Refine.Frazil.Proof.Sources.Weights
import Refine.SeedEngine.Proof.K
/-! # The sums over K -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, alloc.vec.Vec.mk) := rfl
theorem lendZ {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, zeroize.Zeroizing.mk) := rfl
/-- A word as an element of K. -/
abbrev D (x : ℕ) : K := digits gen x
/-- A weight w goes to row r. -/
def InRow (w r : ℕ) : Prop := if r < 16 then w % 16 = r else w / 16 = r - 16
theorem cell_iff {row r r' j a n : ℕ} (hj : j < row) (h : a + n ≤ row) :
    (row * r' + a ≤ row * r + j ∧ row * r + j < row * r' + a + n) ↔ r = r' ∧ a ≤ j ∧ j < a + n := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e, h1, h2⟩ => by subst e; omega⟩
  have : r = r' := by
    rcases lt_trichotomy r r' with c | c | c
    · have := Nat.mul_le_mul_left row (show r + 1 ≤ r' from c); rw [Nat.mul_succ] at this; omega
    · exact c
    · have := Nat.mul_le_mul_left row (show r' + 1 ≤ r from c); rw [Nat.mul_succ] at this; omega
  subst this; omega
theorem cell_lt {row r n j : ℕ} (hr : r < n) (hj : j ≤ row) : row * r + j ≤ n * row := by
  have := Nat.mul_le_mul_left row (show r + 1 ≤ n from hr); rw [Nat.mul_succ, Nat.mul_comm row n] at this; omega
/-- The word that a chunk holds. -/
def chunk (part : List (Array U8 8#usize)) (j : ℕ) : ℕ := number (bytes (part[j]!).val)

theorem xor_into_spec (sums : Slice U64) (a : Usize) (part : Slice (Array U8 8#usize)) (h : a.val + part.val.length ≤ sums.val.length) :
    sources.xor_into sums a part ⦃ r => r.val.length = sums.val.length ∧ ∀ j,
      D (r.val[j]!).val = D (sums.val[j]!).val + if a.val ≤ j ∧ j < a.val + part.val.length then D (chunk part.val (j - a.val)) else 0 ⦄ := by
  have := sums.property
  unfold sources.xor_into sources.xor_into_loop
  step as ⟨e, he⟩
  simp only [Slice.len_val, Slice.length] at he
  step as ⟨into, back, h1, h2, h3⟩
  have hl : into.val.length = part.val.length := by simp only [Slice.length] at h2; omega
  refine spec_bind (Gaps.slice_loop _ (fun j (x : U64) => D x.val = D (into.val[j]!).val + D (chunk part.val j)) into ?_ ?_) ?_
  · intro i it it' x hi ee hx hx'
    simp only [sources.xor_into_loop.body, ee, bind_tc_ok, lift]
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, ?_, by rw [hz]⟩
    rw [UScalar.val_xor, D, digits_xor, u64_from_le, hy, ← getElem!_pos, hx', chunk, hc, ← getElem!_pos]
  · intro it it' x ee
    simp [sources.xor_into_loop.body, ee]
  rintro r ⟨lr, hr⟩
  rw [spec_ok, h3]
  refine ⟨by simp, fun j => ?_⟩
  simp only [Slice.setSlice!_val]
  split
  · rename_i c
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨c.1, by omega, by omega⟩, hr _ (by omega), h1, List.getElem!_slice _ _ _ _ (by omega),
      show a.val + (j - a.val) = j by omega]
  · rename_i c
    rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), add_zero]

/-- The parts of Rows that stay. -/
structure Fixed (k : seed_engine.keys.Keys) (w : List Want) (x : sources.Rows) : Prop where
  first : x.groups.val[0]! = 0#usize ∧ 0 < x.groups.val.length ∧ (x.groups.val[x.groups.val.length - 1]!).val = w.length
  groups : ∀ g, g + 1 < x.groups.val.length → (x.groups.val[g]!).val < (x.groups.val[g + 1]!).val ∧ (x.groups.val[g + 1]!).val ≤ w.length ∧
    ∀ i, (x.groups.val[g]!).val ≤ i → i < (x.groups.val[g + 1]!).val →
      (w[i]!).owner = (w[(x.groups.val[g]!).val]!).owner ∧ (w[i]!).slot = (w[(x.groups.val[g]!).val]!).slot
  small : x.small.val.length = k.terms.slots.val ∧ ∀ s (h : s < x.small.val.length), WeighsE k s x.small.val[s]
  weights : x.weights.val.length = k.terms.slots.val
  halves : x.halves.val = (degreeOf k.terms + 3) / 4
  row : x.row.val = 4 * w.length
  sums : x.sums.val.val.length = 16 * x.halves.val * x.row.val
/-- Word j of row r. -/
def cell (x : sources.Rows) (r j : ℕ) : K := D (x.sums.val.val[x.row.val * r + j]!).val

theorem xor_row_spec (sums : Slice U64) (l : List U64) (e : sums.val = l) (i : Usize) (part : Slice (Array U8 8#usize)) {row n r' a : ℕ}
    (hl : l.length = n * row) (hr : r' < n) (hi : i.val = row * r' + a) (ha : a + part.val.length ≤ row) :
    sources.xor_into sums i part ⦃ t => t.val.length = n * row ∧ ∀ r, ∀ j < row, D (t.val[row * r + j]!).val = D (l[row * r + j]!).val +
      if r = r' ∧ a ≤ j ∧ j < a + part.val.length then D (chunk part.val (j - a)) else 0 ⦄ := by
  subst e
  have := cell_lt hr ha
  refine spec_mono (xor_into_spec sums i part (by omega)) fun t ⟨lt, ht⟩ => ⟨lt.trans hl, fun r j hj => ?_⟩
  rw [ht, hi]
  congr 1
  refine if_ctx_congr (cell_iff hj ha) (fun h => ?_) fun _ => rfl
  rw [h.1, show row * r' + j - (row * r' + a) = j - a by omega]
theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} {α : Type} {a b : α} (h : p ↔ q) : ite p a b = ite q a b := if_congr h rfl rfl
theorem shr_four (x : Usize) : (x >>> 4#i32 : Result Usize) ⦃ r => r.val = x.val / 16 ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]
theorem put_spec (W : Words64) {k w} (x : sources.Rows) (hx : Fixed k w x) (hw : w.length < 2 ^ 40) (hh : x.halves.val = 1 ∨ x.halves.val = 2)
    (weight a : Usize) (hv : weight.val < if x.halves.val = 1 then 16 else 256) (part : Slice (Array U8 8#usize))
    (ha : a.val + part.val.length ≤ x.row.val) :
    sources.Rows.put x weight a part ⦃ y => Fixed k w y ∧ y.weights = x.weights ∧ y.groups = x.groups ∧
      ∀ r < 16 * x.halves.val, ∀ j < x.row.val, cell y r j = cell x r j +
        if InRow weight.val r ∧ a.val ≤ j ∧ j < a.val + part.val.length then D (chunk part.val (j - a.val)) else 0 ⦄ := by
  have := usize_max W
  have hrow := hx.row
  unfold sources.Rows.put
  simp only [lend, lendZ, bind_tc_ok, uncurry_apply_pair]
  rw [lift, bind_tc_ok]
  have lo : (weight &&& 15#usize).val = weight.val % 16 := Scalar.and_low (k := 4) rfl
  have l16 : weight.val % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have b1 : x.row.val * (weight.val % 16) ≤ x.row.val * 16 := Nat.mul_le_mul_left _ l16.le
  refine spec_bind (UScalar.mul_spec (by rw [lo]; scalar_tac)) fun i1 h1 => ?_
  rw [lo] at h1
  refine spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 h2 => ?_
  refine spec_bind (xor_row_spec _ x.sums.val.val rfl i2 part hx.sums (r' := weight.val % 16) (by omega) (by omega) ha) fun s ⟨ls, hs1⟩ => ?_
  split
  · rename_i c
    have two : x.halves.val = 2 := by have : 1 < x.halves.val := c; omega
    rw [if_neg (by omega)] at hv
    refine spec_bind (shr_four weight) fun i4 h4 => ?_
    refine spec_bind (UScalar.add_spec (by scalar_tac)) fun i5 h5 => ?_
    have h5 : i5.val = 16 + i4.val := h5
    have b2 : x.row.val * i5.val ≤ x.row.val * 32 := Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (UScalar.mul_spec (by scalar_tac)) fun i6 h6 => ?_
    refine spec_bind (UScalar.add_spec (by scalar_tac)) fun i7 h7 => ?_
    refine spec_bind (xor_row_spec s _ rfl i7 part ls (r' := i5.val) (by omega) (by omega) ha) fun t ⟨lt, ht⟩ => ?_
    refine (spec_ok _).2 ⟨⟨hx.first, hx.groups, hx.small, hx.weights, hx.halves, hx.row, lt⟩, rfl, rfl, fun r hr j hj => ?_⟩
    refine (ht r j hj).trans ?_
    rw [hs1 r j hj, add_assoc, cell]
    congr 1
    by_cases c1 : r < 16
    · rw [if_neg (fun h : r = i5.val ∧ _ => by omega), add_zero]
      exact ite_iff (and_congr_left' (by rw [InRow, if_pos c1]; exact eq_comm))
    · rw [if_neg (fun h : r = weight.val % 16 ∧ _ => by omega), zero_add]
      exact ite_iff (and_congr_left' (by rw [InRow, if_neg c1]; omega))
  · rename_i c
    have one : x.halves.val = 1 := by have : ¬ 1 < x.halves.val := c; omega
    refine (spec_ok _).2 ⟨⟨hx.first, hx.groups, hx.small, hx.weights, hx.halves, hx.row, ls⟩, rfl, rfl, fun r hr j hj => ?_⟩
    refine (hs1 r j hj).trans ?_
    rw [cell]
    congr 1
    exact ite_iff (and_congr_left' (by rw [InRow, if_pos (show r < 16 by omega)]; exact eq_comm))

theorem groups_spec (w : Slice Want) (hw : w.val.length < 2 ^ 30 ∨ Words64 ∧ w.val.length < 2 ^ 40) : sources.groups w ⦃ l =>
    (l.val[0]! = 0#usize ∧ 0 < l.val.length ∧ (l.val[l.val.length - 1]!).val = w.val.length) ∧
    ∀ g, g + 1 < l.val.length → (l.val[g]!).val < (l.val[g + 1]!).val ∧ (l.val[g + 1]!).val ≤ w.val.length ∧
      ∀ i, (l.val[g]!).val ≤ i → i < (l.val[g + 1]!).val →
        (w.val[i]!).owner = (w.val[(l.val[g]!).val]!).owner ∧ (w.val[i]!).slot = (w.val[(l.val[g]!).val]!).slot ⦄ := by
  have big : w.val.length + 2 < Usize.max := by
    have := usize_big
    rcases hw with h | ⟨W, h⟩
    · omega
    · rw [usize_max W]; omega
  let ends (l : List Usize) (k g : ℕ) : ℕ := if g + 1 < l.length then (l[g + 1]!).val else k
  let I (k : ℕ) (l : alloc.vec.Vec Usize) : Prop := l.val.length ≤ k ∧ (0 < k → 0 < l.val.length) ∧ (0 < l.val.length → l.val[0]! = 0#usize) ∧
    ∀ g < l.val.length, (l.val[g]!).val < ends l.val k g ∧ ends l.val k g ≤ k ∧ ∀ i, (l.val[g]!).val ≤ i → i < ends l.val k g →
      (w.val[i]!).owner = (w.val[(l.val[g]!).val]!).owner ∧ (w.val[i]!).slot = (w.val[(l.val[g]!).val]!).slot
  unfold sources.groups sources.groups_loop
  refine spec_bind (index_loop _ I (I w.val.length) _ _ _ (by simp) ⟨by simp, by simp, by simp, by simp⟩ ?_ ?_) ?_
  · rintro i it it' l hi e ⟨h0, h1, h2, h3⟩
    have hi : i.val < w.val.length := by simpa using hi
    have hf : sources.follows w i ⦃ b => b = true → 0 < i.val ∧ (w.val[i.val]!).owner = (w.val[i.val - 1]!).owner ∧
        (w.val[i.val]!).slot = (w.val[i.val - 1]!).slot ⦄ := by
      unfold sources.follows
      split
      · rename_i c
        have c : 0 < i.val := c
        step as ⟨j, hj⟩
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        split
        · rename_i c'
          step as ⟨j', hj'⟩
          step as ⟨a', ha'⟩
          step as ⟨b', hb'⟩
          intro h
          rw [← getElem!_pos] at ha hb ha' hb'
          rw [hj] at ha
          rw [hj'] at ha'
          exact ⟨c, by rw [← ha, ← hb, c'], by rw [← ha', ← hb']; exact (of_decide_eq_true h).symm⟩
        · simp
      · simp
    simp only [sources.groups_loop.body, e, bind_tc_ok]
    refine spec_bind hf fun b hb => ?_
    split
    · obtain ⟨p, o, s⟩ := hb ‹_›
      refine (spec_ok _).2 ⟨_, rfl, by omega, fun _ => h1 p, h2, fun g hg => ?_⟩
      obtain ⟨a1, a2, a3⟩ := h3 g hg
      by_cases c : g + 1 < l.val.length
      · simp only [ends, if_pos c] at a1 a2 a3 ⊢
        exact ⟨a1, by omega, a3⟩
      · simp only [ends, if_neg c] at a1 a2 a3 ⊢
        refine ⟨by omega, le_rfl, fun t t1 t2 => ?_⟩
        by_cases c' : t = i.val
        · subst c'; rw [o, s]; exact a3 _ (by omega) (by omega)
        · exact a3 t t1 (by omega)
    · step as ⟨l', hl⟩
      have z : l.val.length = 0 → i = 0#usize := fun h => UScalar.eq_of_val_eq (by
        by_contra c
        have := h1 (Nat.pos_of_ne_zero c); omega)
      refine ⟨_, rfl, by simp [hl]; omega, by simp [hl], fun _ => ?_, fun g hg => ?_⟩
      · rw [hl]
        by_cases c : l.val.length = 0
        · rw [List.eq_nil_of_length_eq_zero c, z c]; rfl
        · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h2 (by omega)
      · simp only [hl, List.length_append, List.length_singleton] at hg
        have top : (l.val ++ [i])[l.val.length]! = i := by simp
        by_cases c : g = l.val.length
        · subst c
          simp only [ends, hl, top, List.length_append, List.length_singleton, lt_irrefl, if_false]
          exact ⟨by omega, le_rfl, fun t t1 t2 => by rw [show t = i.val by omega]; exact ⟨rfl, rfl⟩⟩
        · obtain ⟨a1, a2, a3⟩ := h3 g (by omega)
          have e : ends l'.val (i.val + 1) g = ends l.val i.val g := by
            simp only [ends, hl, List.length_append, List.length_singleton]
            rw [if_pos (by omega)]
            split
            · rw [List.getElem!_append_left _ _ _ ‹_›]
            · rw [show g + 1 = l.val.length by omega, top]
          rw [e, hl, List.getElem!_append_left _ _ _ (by omega)]
          exact ⟨a1, by omega, a3⟩
  · rintro it it' l e h
    simp only [sources.groups_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Slice.len_val] at h⟩
  rintro l hI
  obtain ⟨h0, h1, h2, h3⟩ : I w.val.length l := hI
  refine spec_mono (alloc.vec.Vec.push_spec l w.len (by omega)) fun l' hl => ?_
  have top : (l.val ++ [w.len])[l.val.length]! = w.len := by simp
  refine ⟨⟨?_, by simp [hl], by simp [hl]⟩, fun g hg => ?_⟩
  · rw [hl]
    by_cases c : l.val.length = 0
    · rw [List.eq_nil_of_length_eq_zero c]
      exact UScalar.eq_of_val_eq (by
        by_contra c'
        have := h1 (Nat.pos_of_ne_zero (by simpa using c')); omega)
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h2 (by omega)
  · simp only [hl, List.length_append, List.length_singleton] at hg
    have e : (l'.val[g + 1]!).val = ends l.val w.val.length g := by
      simp only [ends, hl]
      split
      · rw [List.getElem!_append_left _ _ _ ‹_›]
      · rw [show g + 1 = l.val.length by omega, top]; simp
    rw [e, hl, List.getElem!_append_left _ _ _ (by omega)]
    exact h3 g (by omega)

end Refine.Frazil.Sources
