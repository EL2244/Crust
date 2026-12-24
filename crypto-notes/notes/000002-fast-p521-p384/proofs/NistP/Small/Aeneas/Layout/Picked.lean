import NistP.Small.Aeneas.Layout.Writes
/-! # What a call of pick has done after i points -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)

/-- The first k limbs of the elements x and n are written. -/
def One (F : Form) (m m' : List U64) (x n : ℕ) (a b : ℕ → W) (k : ℕ) : Prop :=
  m'.length = m.length ∧ (∀ j < k, g m' (cell F x j) = a j ∧ g m' (cell F n j) = b j) ∧ ∀ p, (∀ j < k, p ≠ cell F x j ∧ p ≠ cell F n j) → m'[p]? = m[p]?

section
variable {F : Form} (f : shape F ∈ forms) {m m' : List U64} {x n : ℕ} {a b : ℕ → W} (hx : x < room F) (hn : n < room F) (ne : x ≠ n)

theorem One.zero : One F m m x n a b 0 := ⟨rfl, nofun, fun _ _ => rfl⟩
include f hx hn ne

theorem One.step {k} (h : One F m m' x n a b k) (l : m.length = 7704) (hk : k < F.limbs) {p q} {u v : U64} (hp : p = cell F x k) (hq : q = cell F n k) (hu : u.bv = a k) (hv : v.bv = b k) :
    One F m ((m'.set p u).set q v) x n a b (k + 1) := by
  subst hp hq
  have i {e e' j j'} (he : e < room F) (he' : e' < room F) (hj : j ≤ k) (hj' : j' ≤ k) (c : e ≠ e' ∨ j ≠ j') : cell F e j ≠ cell F e' j' := fun q => by
    have := cell_inj f he he' (by omega) (by omega) q; omega
  refine ⟨by simp [h.1], fun j hj => ?_, fun p hp => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← (h.2.1 j c).1, ← (h.2.1 j c).2]
      constructor <;> apply g_congr <;> rw [List.getElem?_set_ne (i hn ‹_› le_rfl c.le (by omega)), List.getElem?_set_ne (i hx ‹_› le_rfl c.le (by omega))]
    · rw [g_eq, g_eq, List.getElem?_set_ne (i hn hx le_rfl le_rfl (.inl ne.symm)), List.getElem?_set_self (by have := (cell_in f hx hk).2; rw [h.1]; omega),
        List.getElem?_set_self (by have := (cell_in f hn hk).2; simp [h.1]; omega)]
      exact ⟨hu, hv⟩
  · rw [List.getElem?_set_ne (hp k (by omega)).2.symm, List.getElem?_set_ne (hp k (by omega)).1.symm]; exact h.2.2 p fun j hj => hp j (by omega)

theorem One.of_sets {m1} (h1 : Set m m1 (cell F x) a F.limbs) (h2 : Set m1 m' (cell F n) b F.limbs) : One F m m' x n a b F.limbs :=
  ⟨h2.1.trans h1.1, fun j hj => ⟨(g_congr (h2.2.2 _ fun k hk q => ne (cell_inj f hx hn hj hk q).1)).trans (h1.2.1 j hj), h2.2.1 j hj⟩,
    fun p hp => (h2.2.2 p fun j hj => (hp j hj).2).trans (h1.2.2 p fun j hj => (hp j hj).1)⟩
end

variable {p : ℕ} (X : Format p) (D : Dump) (x n cnt size first : ℕ) (m0 t : List U64)

/-- Half h of the entry for point j -/
def chosen (j h : ℕ) : List W := words (wl t) (List.range' (D.form.entry * (digit (wl m0) (first + j) / 2 % size) + h * D.form.limbs) D.form.limbs)

def Picked (i : ℕ) (m : List U64) : Prop := m.length = m0.length ∧
  (∀ j < i, (∀ v, X.rep 0 (chosen D size first m0 t j 0) v → X.rep 0 (words (wl m) (D.form.element (x + j))) v) ∧
    ∀ v, X.rep 0 (chosen D size first m0 t j 1) v → X.rep 1 (words (wl m) (D.form.element (n + j))) (if digit (wl m0) (first + j) % 2 = 1 then -v else v)) ∧
  ∀ q, (∀ j < i, ∀ k < D.form.limbs, q ≠ cell D.form (x + j) k ∧ q ≠ cell D.form (n + j) k) → m[q]? = m0[q]?

/-- What Sane says of a call. -/
structure Call : Prop where
  f : shape D.form ∈ forms
  apart : x + cnt ≤ n
  room : n + cnt ≤ room D.form
  digits : first + cnt ≤ 256
  power : ∃ g < 11, size = 2 ^ g

variable {X D x n cnt size first m0 t}

theorem Sane.call (c : Sane D) (h : [x, n, cnt, size, first] ∈ picks D) : Call D x n cnt size first :=
  let ⟨a, b, d, e⟩ := c.2.2.2 _ h; ⟨c.1, a, b, d, e⟩

theorem Picked.zero : Picked X D x n size first m0 t 0 m0 := ⟨rfl, nofun, fun _ _ => rfl⟩

theorem Picked.step (c : Call D x n cnt size first) {i m m' a b} (h : Picked X D x n size first m0 t i m) (hi : i < cnt) (o : One D.form m m' (x + i) (n + i) a b D.form.limbs)
    (ha : ∀ v, X.rep 0 (chosen D size first m0 t i 0) v → X.rep 0 ((List.range D.form.limbs).map a) v)
    (hb : ∀ v, X.rep 0 (chosen D size first m0 t i 1) v → X.rep 1 ((List.range D.form.limbs).map b) (if digit (wl m0) (first + i) % 2 = 1 then -v else v)) :
    Picked X D x n size first m0 t (i + 1) m' := by
  obtain ⟨f, c1, c2, -, -⟩ := c
  have same (e) (he : e < room D.form) (d : e ≠ x + i ∧ e ≠ n + i) : words (wl m') (D.form.element e) = words (wl m) (D.form.element e) := by
    rw [element_eq, words_g, words_g]
    exact List.map_congr_left fun k hk => g_congr (o.2.2 _ fun j hj =>
      ⟨fun q => d.1 (cell_inj f he (by omega) (List.mem_range.1 hk) hj q).1, fun q => d.2 (cell_inj f he (by omega) (List.mem_range.1 hk) hj q).1⟩)
  refine ⟨o.1.trans h.1, fun j hj => ?_, fun q hq => (o.2.2 q (hq i (by omega))).trans (h.2.2 q fun j hj => hq j (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
  · rw [same _ (by omega) (by omega), same _ (by omega) (by omega)]; exact h.2.1 j d
  · rw [element_eq, element_eq, words_g, words_g, List.map_congr_left fun k hk => (o.2.1 k (List.mem_range.1 hk)).1, List.map_congr_left fun k hk => (o.2.1 k (List.mem_range.1 hk)).2]
    exact ⟨ha, hb⟩

theorem Picked.picks (c : Call D x n cnt size first) {m} (l : m0.length = 7704) (h : Picked X D x n size first m0 t cnt m) :
    Picks X D [x, n, cnt, size, first] (wl m0 ++ wl t) (wl m) := by
  have lw : (wl m0).length = 7704 := by simp [wl, l]
  have mem {q : ℕ × ℕ} : q ∈ Seam.written [x, n, cnt, size, first] ↔ q.1 < cnt ∧ q.2 < 2 := by
    simp only [Seam.written, List.mem_flatMap, List.mem_range, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro ⟨j, hj, rfl | rfl⟩ <;> simp [hj], fun ⟨a, b⟩ => ⟨q.1, a, by obtain ⟨_, k⟩ := q; interval_cases k <;> simp⟩⟩
  refine ⟨fun ⟨j, k⟩ hq => ?_, fun a ha o => ?_⟩
  · obtain ⟨hj, hk⟩ := mem.1 hq
    have d : digit (wl m0 ++ wl t) (first + j) = digit (wl m0) (first + j) := by
      have := c.digits
      rw [digit, digit, List.getD_append _ _ _ _ (by simp only [lw, digitsAt] at *; omega)]
    have w (a L) : words (wl m0 ++ wl t) (List.range' (memoryWords + a) L) = words (wl t) (List.range' a L) := by
      simp only [words, List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun r _ => by
        simp only [Function.comp]; rw [List.getD_append_right _ _ _ _ (by rw [lw]; unfold memoryWords; omega), lw, show memoryWords + a + r - 7704 = a + r by unfold memoryWords; omega]
    simp only [List.getD_cons_succ, List.getD_cons_zero, d, Nat.add_assoc memoryWords, w]
    simp only at hj hk
    interval_cases k
    · simpa [chosen] using (h.2.1 j hj).1
    · simpa [chosen] using (h.2.1 j hj).2
  · rw [List.getD_append _ _ _ _ (by rw [lw]; exact ha)]
    refine g_congr (h.2.2 a fun j hj k hk => ⟨fun q => o (j, 0) (mem.2 ⟨hj, Nat.two_pos⟩) ?_, fun q => o (j, 1) (mem.2 ⟨hj, Nat.one_lt_two⟩) ?_⟩) <;>
      exact List.mem_map.2 ⟨k, List.mem_range.2 hk, q.symm⟩

/-- The digit, which the points before have left alone. -/
theorem Picked.digit (c : Call D x n cnt size first) {i} {m : machine.Memory} (h : Picked X D x n size first m0 t i m.val) (hi : i < cnt) (u : Usize) (e : u.val = first + i) :
    machine.Memory.digit m u ⦃ d => d.val = digit (wl m0) (first + i) % 2 ^ 15 ⦄ := by
  obtain ⟨f, c1, c2, c3, -⟩ := c
  apply spec_mono (digit_spec m u (by omega))
  intro d hd
  have := g_congr (h.2.2 (250 + (first + i) / 4) fun j hj k hk =>
    ⟨by have := (cell_in f (e := x + j) (by omega) hk).1; omega, by have := (cell_in f (e := n + j) (by omega) hk).1; omega⟩)
  have lt : 250 + (first + i) / 4 < m.val.length := by simp; omega
  rw [g_get lt] at this
  rw [hd, e, Seam.digit, Nat.mod_mod_of_dvd _ (by decide), getElem!_pos m.val _ lt]
  exact congrArg (fun w : W => w.toNat / 2 ^ (16 * ((first + i) % 4)) % 2 ^ 15) this

theorem slice_words (l : List U64) {a L} (h : a + L ≤ l.length) : wl ((l.drop a).take L) = words (wl l) (List.range' a L) := by
  apply List.ext_getElem (by simp [wl, words]; omega)
  intro i h1 h2
  have : a + i < l.length := by simp [words] at h2; omega
  simp [wl, words, this]

theorem Call.entry (c : Call D x n cnt size first) (L z : Usize) (s : Slice U64) (d : U64) {i} (hL : L.val = D.form.limbs) (hz : z.val = size) (hs : s.val = t)
    (l : D.form.entry * size ≤ s.length) (hd : d.val = digit (wl m0) (first + i) % 2 ^ 15) :
    machine.entry L s z d ⦃ r => wl r.1.val = chosen D size first m0 t i 0 ∧ wl r.2.val = chosen D size first m0 t i 1 ⦄ := by
  obtain ⟨k, hk, rfl⟩ := c.power
  have e : D.form.entry = 2 * L.val ∧ L.val ≤ 11 := by have f := c.f; rw [hL]; by_forms f
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have le : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  have key : digit (wl m0) (first + i) % 2 ^ 15 / 2 % 2 ^ k = digit (wl m0) (first + i) / 2 % 2 ^ k := by
    rw [show 2 ^ 15 = 2 * 2 ^ 14 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  unfold machine.entry
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨b', hb'⟩
  step as ⟨y, hy⟩
  step as ⟨w, hw⟩
  have hw' : w.val = digit (wl m0) (first + i) / 2 % 2 ^ k := by
    rw [hw, UScalar.val_and, hy, hz, Nat.and_two_pow_sub_one_eq_mod, ← key, ← hd, hb', UScalar.cast_val_eq, hb, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := _ / _)]
    have : d.val < 2 ^ 15 := hd ▸ Nat.mod_lt _ (by decide)
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega
  have lt : w.val < 2 ^ k := hw' ▸ Nat.mod_lt _ pos
  have room : a.val * w.val + 2 * L.val ≤ s.length := le_trans (by rw [e.1, ha]; nlinarith) l
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  step as ⟨o', ho'⟩
  step as ⟨r', hr'⟩
  rw [hr, hr', slice_words _ (by scalar_tac), slice_words _ (by scalar_tac), ho', ho, ha, hw', hs, chosen, chosen, e.1, ← hL]
  simp

/-- All ones for an odd digit. -/
theorem sign_spec (d s : U64) (h : s.val = (d &&& 1#u64).val) : core.num.U64.wrapping_neg s ⦃ r => r.bv = if d.val % 2 = 1 then .allOnes 64 else 0 ⦄ := by
  unfold core.num.U64.wrapping_neg
  have : s.val = d.val % 2 := by rw [h, UScalar.val_and]; exact Nat.and_one_is_mod _
  simp only [spec_ok, U64.wrapping_sub_bv_eq]
  split
  · rw [show s.bv = 1#64 from BitVec.eq_of_toNat_eq (by simpa using this.trans ‹_›)]; rfl
  · rw [show s.bv = 0#64 from BitVec.eq_of_toNat_eq (by simp; omega)]; rfl

end NistP.Small.Aeneas.Layout
