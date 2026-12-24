import Refine.Registry.Proof.CodeArith

/-! # A column: its folds, and the transform that reads it at the points of a coset -/

namespace Refine.Registry.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow aggregate_registry Rust Finset

/-- Coefficient pos of the column whose coefficient 64 i + l is value 64 part + l of row i stride + row. -/
def coefAt (rows : List (Array U32 256#usize)) (stride row part pos : ℕ) : ℕ :=
  rows[pos / 64 * stride + row]!.val[64 * part + pos % 64]!.val

theorem getElem!_set {α : Type} [Inhabited α] (xs : List α) (i j : ℕ) (x : α) (hi : i < xs.length) :
    (xs.set i x)[j]! = if j = i then x else xs[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem fold_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (a : Slice U32) (ha : a.val.length = 8192)
    (factor : U32) (rows : Slice (Array U32 256#usize)) (stride row part b : Usize) (hp : part.val < 4)
    (hr : (8192 * b.val + 8191) / 64 * stride.val + row.val < rows.val.length) (hb : 8192 * b.val + 8192 ≤ 2 ^ 32) :
    code.fold Q a factor rows (stride, row, part) b ⦃ r => r.val.length = 8192 ∧ ∀ j < 8192,
      r.val[j]!.val = (a.val[j]!.val * factor.val % Q.val + coefAt rows.val stride.val row.val part.val (8192 * b.val + j)) % Q.val ⦄ := by
  unfold code.fold code.fold_loop
  have hP : code.POINTS.val = 8192 := by simp [code.POINTS]
  simp only []
  refine index_loop _ (fun j (v : Slice U32) => v.val.length = 8192 ∧ (∀ i < j, v.val[i]!.val =
      (a.val[i]!.val * factor.val % Q.val + coefAt rows.val stride.val row.val part.val (8192 * b.val + i)) % Q.val) ∧
      ∀ i, j ≤ i → v.val[i]! = a.val[i]!) _ _ _ _ ?_ ⟨ha, fun i h => by simp at h, fun i _ => rfl⟩ ?_ ?_
  · simp
  · rintro j it it' v hj e ⟨h1, h2, h3⟩
    rw [hP] at hj
    unfold code.fold_loop.body
    simp only [e, bind_tc_ok]
    have hj' : 8192 * b.val + j.val ≤ 8192 * b.val + 8191 := by omega
    have hrow : (8192 * b.val + j.val) / 64 * stride.val + row.val < rows.val.length :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right hj')) _) hr
    step as ⟨i, ei⟩
    step as ⟨at', eat⟩
    step as ⟨i1, ei1⟩
    have hi1s : i1.val * stride.val ≤ (8192 * b.val + 8191) / 64 * stride.val := by
      rw [ei1, eat, ei, hP]; exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hj')
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    step as ⟨i6, ei6⟩
    step as ⟨r1, er1⟩
    have hi6 : i6.val < 256 := by rw [ei6, ei4, ei5]; omega
    step as ⟨c, ec⟩
    step as ⟨i7, ei7⟩
    step as ⟨i8, ei8⟩
    step as ⟨i9, ei9⟩
    step as ⟨i10, ei10⟩
    have b8 : i8.val < Q.val := by rw [ei8]; exact Nat.mod_lt _ (by omega)
    have b10 : i10.val < 2 ^ 32 := by rw [ei10]; scalar_tac
    step as ⟨i11, ei11⟩
    step as ⟨i12, ei12⟩
    step as ⟨i13, ei13⟩
    step as ⟨s, es⟩
    have hpos : at'.val = 8192 * b.val + j.val := by rw [eat, ei, hP]
    have hl3 : i3.val < rows.val.length := by rw [ei3, ei2, ei1, hpos]; exact hrow
    have hr1 : r1 = rows.val[i3.val]! := by rw [getElem!_pos rows.val i3.val hl3]; exact er1
    have hc1 : c = r1.val[i6.val]! := by rw [getElem!_pos r1.val i6.val (by simp; omega)]; exact ec
    have hc : c.val = coefAt rows.val stride.val row.val part.val (8192 * b.val + j.val) := by
      rw [hc1, hr1, coefAt, ← hpos, ei3, ei2, ei1, ei6, ei4, ei5]
    have h7 : i7.val = a.val[j.val]!.val := by
      rw [← h3 j.val le_rfl, getElem!_pos v.val j.val (by omega)]; exact congrArg _ ei7
    have v13 : i13.val = (a.val[j.val]!.val * factor.val % Q.val + coefAt rows.val stride.val row.val part.val
        (8192 * b.val + j.val)) % Q.val := by
      have : (i7.val * factor.val % Q.val + c.val) % Q.val < Q.val := Nat.mod_lt _ (by omega)
      rw [ei13, UScalar.cast_val_eq, ei12, ei11, ei9, ei10, ei8, ← h7, ← hc]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le this (by simp only [UScalarTy.numBits]; omega))
    have es' : s.val = v.val.set j.val i13 := by rw [es]; simp
    refine ⟨_, rfl, by rw [es']; simp [h1], fun i hi => ?_, fun i hi => ?_⟩
    · rw [es', getElem!_set _ _ _ _ (by omega)]
      split_ifs with c1
      · subst c1; exact v13
      · exact h2 i (by omega)
    · rw [es', getElem!_set _ _ _ _ (by omega), if_neg (by omega)]; exact h3 i (by omega)
  · rintro it it' v e ⟨h1, h2, h3⟩
    unfold code.fold_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => h2 j (by rw [hP]; exact hj)⟩

/-- One butterfly on places i and i + half. -/
def butterfly (Q c : ℕ) (a : List U32) (fr half i : ℕ) : ℕ :=
  if fr ≤ i ∧ i < fr + half then (a[i]!.val + a[i + half]!.val * c % Q) % Q
  else if fr + half ≤ i ∧ i < fr + 2 * half then (a[i - half]!.val + Q - a[i]!.val * c % Q) % Q
  else a[i]!.val

theorem split_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (a : Slice U32) (ha : a.val.length = 8192)
    (fr half : Usize) (c : U32) (hf : fr.val + 2 * half.val ≤ 8192) :
    code.split Q a fr half c ⦃ r => r.val.length = 8192 ∧ ∀ i < 8192,
      r.val[i]!.val = butterfly Q.val c.val a.val fr.val half.val i ⦄ := by
  unfold code.split code.split_loop
  step as ⟨e0, ee0⟩
  refine index_loop _ (fun t (v : Slice U32) => fr.val ≤ t ∧ v.val.length = 8192 ∧ ∀ i < 8192, v.val[i]!.val =
      if (fr.val ≤ i ∧ i < t) ∨ (fr.val + half.val ≤ i ∧ i < t + half.val) then butterfly Q.val c.val a.val fr.val half.val i
      else a.val[i]!.val) _ _ _ _ ?_ ⟨le_rfl, ha, fun i hi => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rw [ee0]; omega
  · rintro i it it' v hi e ⟨h0, h1, h2⟩
    rw [ee0] at hi
    unfold code.split_loop.body
    simp only [e, bind_tc_ok]
    have hv : ∀ k < 8192, ¬ ((fr.val ≤ k ∧ k < i.val) ∨ (fr.val + half.val ≤ k ∧ k < i.val + half.val)) →
        v.val[k]! = a.val[k]! := fun k hk hn => by
      have := h2 k hk; rw [if_neg hn] at this
      exact UScalar.eq_of_val_eq this
    have va : v.val[i.val]! = a.val[i.val]! := hv _ (by omega) (by omega)
    have vb : v.val[i.val + half.val]! = a.val[i.val + half.val]! := hv _ (by omega) (by omega)
    step as ⟨x, ex⟩
    step as ⟨lo, elo⟩
    step as ⟨i2, ei2⟩
    step as ⟨y, ey⟩
    step as ⟨hi', ehi⟩
    step as ⟨hi2, ehi2⟩
    have bl : lo.val < 2 ^ 32 := by rw [elo]; scalar_tac
    have bh : hi2.val < Q.val := by rw [ehi2, ehi]; exact Nat.mod_lt _ (by omega)
    step as ⟨i5, ei5⟩
    step as ⟨i6, ei6⟩
    step as ⟨i7, ei7⟩
    step as ⟨v1, ev1⟩
    step as ⟨i8, ei8⟩
    step as ⟨i9, ei9⟩
    step as ⟨i10, ei10⟩
    step as ⟨i11, ei11⟩
    step as ⟨i12, ei12⟩
    step as ⟨s, es⟩
    have xl : x.val = a.val[i.val]!.val := by rw [← va, getElem!_pos v.val i.val (by omega)]; exact congrArg _ ex
    have yl : y.val = a.val[i.val + half.val]!.val := by
      rw [← vb, getElem!_pos v.val (i.val + half.val) (by omega)]; simp only [ey, ei2]
    have v7 : i7.val = butterfly Q.val c.val a.val fr.val half.val i.val := by
      have : i6.val < Q.val := by rw [ei6]; exact Nat.mod_lt _ (by omega)
      rw [ei7, UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le this (by simp only [UScalarTy.numBits]; omega)),
        ei6, ei5, elo, ehi2, ehi, xl, yl, butterfly, if_pos (by omega)]
    have v12 : i12.val = butterfly Q.val c.val a.val fr.val half.val (i.val + half.val) := by
      have : i10.val < Q.val := by rw [ei10]; exact Nat.mod_lt _ (by omega)
      rw [ei12, UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le this (by simp only [UScalarTy.numBits]; omega)),
        ei10, ei9, ei8, elo, ehi2, ehi, xl, yl, butterfly, if_neg (by omega), if_pos (by omega),
        show i.val + half.val - half.val = i.val by omega]
    have es' : s.val = (v.val.set i.val i7).set i11.val i12 := by rw [es, ev1]; simp
    refine ⟨_, rfl, by omega, by rw [es']; simp [h1], fun k hk => ?_⟩
    rw [es', getElem!_set _ _ _ _ (by simp; omega), getElem!_set _ _ _ _ (by omega), ei11]
    by_cases c1 : k = i.val + half.val
    · rw [if_pos c1, v12, ← c1, if_pos (by omega)]
    · rw [if_neg c1]
      by_cases c2 : k = i.val
      · rw [if_pos c2, v7, ← c2, if_pos (by omega)]
      · rw [if_neg c2, h2 k hk]
        by_cases c3 : (fr.val ≤ k ∧ k < i.val) ∨ (fr.val + half.val ≤ k ∧ k < i.val + half.val)
        · rw [if_pos c3, if_pos (by omega)]
        · rw [if_neg c3, if_neg (by omega)]
  · rintro it it' v e ⟨h0, h1, h2⟩
    unfold code.split_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi, ee0]
    unfold butterfly
    split_ifs <;> first | rfl | omega

/-- Place y after one level of butterflies on blocks of m places, with the values c at the blocks. -/
def levelOut (Q : ℕ) (c : ℕ → ℕ) (a : List U32) (m y : ℕ) : ℕ :=
  if y % m < m / 2 then (a[y]!.val + a[y + m / 2]!.val * c (y / m) % Q) % Q
  else (a[y - m / 2]!.val + Q - a[y]!.val * c (y / m) % Q) % Q

/-- Where place y lies among blocks of m places. -/
theorem blocks (m J y : ℕ) (hm : 2 ≤ m) (he : m / 2 * 2 = m) :
    (J * m ≤ y ∧ y < J * m + m / 2 ↔ y / m = J ∧ y % m < m / 2) ∧
    (J * m + m / 2 ≤ y ∧ y < J * m + 2 * (m / 2) ↔ y / m = J ∧ m / 2 ≤ y % m) ∧
    (y / m < J ↔ y < J * m) := by
  have d := Nat.div_add_mod y m
  have r := Nat.mod_lt y (by omega : 0 < m)
  set q := y / m
  set s := y % m
  rcases lt_trichotomy q J with h | h | h
  · have : (q + 1) * m ≤ J * m := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    rw [mul_comm] at d
    refine ⟨⟨fun a => by omega, fun a => by omega⟩, ⟨fun a => by omega, fun a => by omega⟩, ⟨fun _ => by omega, fun _ => h⟩⟩
  · subst h
    rw [mul_comm] at d
    refine ⟨⟨fun a => ⟨rfl, by omega⟩, fun a => by omega⟩, ⟨fun a => ⟨rfl, by omega⟩, fun a => by omega⟩,
      ⟨fun a => by omega, fun a => by omega⟩⟩
  · have : (J + 1) * m ≤ q * m := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    rw [mul_comm] at d
    refine ⟨⟨fun a => by omega, fun a => by omega⟩, ⟨fun a => by omega, fun a => by omega⟩, ⟨fun a => by omega, fun a => by omega⟩⟩

theorem shifted (m y : ℕ) (hm : 2 ≤ m) (he : m / 2 * 2 = m) :
    (y % m < m / 2 → (y + m / 2) / m = y / m ∧ (y + m / 2) % m = y % m + m / 2) ∧
    (m / 2 ≤ y % m → (y - m / 2) / m = y / m ∧ (y - m / 2) % m = y % m - m / 2) := by
  have d := Nat.div_add_mod y m
  have r := Nat.mod_lt y (by omega : 0 < m)
  constructor
  · intro h
    have e : y + m / 2 = (y % m + m / 2) + m * (y / m) := by omega
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩
  · intro h
    have e : y - m / 2 = (y % m - m / 2) + m * (y / m) := by omega
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩

theorem split_level_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (a : Slice U32) (ha : a.val.length = 8192)
    (splits : Slice U32) (hs : splits.val.length = 8192) (level : Usize) (hl : level.val < 13) :
    code.split_level Q a splits level ⦃ r => r.val.length = 8192 ∧ ∀ y < 8192, r.val[y]!.val =
      levelOut Q.val (fun j => splits.val[2 ^ level.val + j]!.val) a.val (2 ^ (13 - level.val)) y ⦄ := by
  unfold code.split_level code.split_level_loop
  have hP : code.POINTS.val = 8192 := by simp [code.POINTS]
  have hb : level.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  step as ⟨size, es⟩
  have vs : size.val = 2 ^ (13 - level.val) := by
    rw [es, hP, Nat.shiftRight_eq_div_pow, show 8192 = 2 ^ 13 by rfl, Nat.pow_div (by omega) (by norm_num)]
  step as ⟨n, en⟩
  have vn : n.val = 2 ^ level.val := by rw [en, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by
    have : 2 ^ level.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    scalar_tac)
  have hnm : 2 ^ level.val * 2 ^ (13 - level.val) = 8192 := by
    rw [← pow_add, show level.val + (13 - level.val) = 13 by omega]; rfl
  have hm2 : 2 ≤ 2 ^ (13 - level.val) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 13 - level.val by omega))
  have hhalf : 2 ^ (13 - level.val) / 2 * 2 = 2 ^ (13 - level.val) := by
    rw [show 13 - level.val = 12 - level.val + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  refine index_loop _ (fun J (v : Slice U32) => v.val.length = 8192 ∧ ∀ y < 8192, v.val[y]!.val =
      if y / 2 ^ (13 - level.val) < J then levelOut Q.val (fun j => splits.val[2 ^ level.val + j]!.val) a.val
        (2 ^ (13 - level.val)) y else a.val[y]!.val) _ _ _ _ (by simp) ⟨ha, fun y hy => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro J it it' v hJ e ⟨h1, h2⟩
    rw [vn] at hJ
    unfold code.split_level_loop.body
    simp only [e, bind_tc_ok]
    have hJm : (J.val + 1) * 2 ^ (13 - level.val) ≤ 8192 := by rw [← hnm]; exact Nat.mul_le_mul_right _ hJ
    have hJs : J.val * size.val ≤ 8192 := by rw [vs]; nlinarith [hJm]
    step as ⟨fr, efr⟩
    step as ⟨h, eh⟩
    step as ⟨i2, ei2⟩
    have p12 : 2 ^ level.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have vi2 : i2.val = 2 ^ level.val := by rw [ei2, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hi3' : i2.val + J.val < 8192 := by rw [vi2]; omega
    step as ⟨i3, ei3⟩
    have hi3 : i3.val < 8192 := by rw [ei3]; exact hi3'
    step as ⟨c, ec⟩
    have vh : h.val = 2 ^ (13 - level.val) / 2 := by rw [eh, vs]
    have vfr : fr.val = J.val * 2 ^ (13 - level.val) := by rw [efr, vs]
    have hJm' : J.val * 2 ^ (13 - level.val) + 2 ^ (13 - level.val) ≤ 8192 := by rw [add_mul, one_mul] at hJm; exact hJm
    step with split_spec Q hQ hQ' v h1 fr h c (by rw [vh, vfr]; omega) as ⟨w, w1, w2⟩
    have hc : c.val = splits.val[2 ^ level.val + J.val]!.val := by
      rw [← vi2, ← ei3, getElem!_pos splits.val i3.val (by omega)]; exact congrArg _ ec
    have hmpos : 0 < 2 ^ (13 - level.val) := by positivity
    have hva : ∀ z < 8192, z / 2 ^ (13 - level.val) = J.val → v.val[z]!.val = a.val[z]!.val := fun z hz hzj => by
      rw [h2 z hz, if_neg (by omega)]
    refine ⟨_, rfl, w1, fun y hy => ?_⟩
    rw [w2 y hy, butterfly, vfr, vh]
    generalize hm : 2 ^ (13 - level.val) = m at *
    obtain ⟨b1, b2, b3⟩ := blocks m J.val y hm2 hhalf
    obtain ⟨s1, s2⟩ := shifted m y hm2 hhalf
    by_cases c1 : J.val * m ≤ y ∧ y < J.val * m + m / 2
    · obtain ⟨d1, d2⟩ := b1.1 c1
      obtain ⟨e1, -⟩ := s1 d2
      rw [if_pos c1, if_pos (by omega), levelOut, if_pos d2, d1, ← hc, hva y hy d1, hva _ (by omega) (e1.trans d1)]
    rw [if_neg c1]
    by_cases c2 : J.val * m + m / 2 ≤ y ∧ y < J.val * m + 2 * (m / 2)
    · obtain ⟨d1, d2⟩ := b2.1 c2
      obtain ⟨e1, -⟩ := s2 d2
      rw [if_pos c2, if_pos (by omega), levelOut, if_neg (by omega), d1, ← hc, hva y hy d1, hva _ (by omega) (e1.trans d1)]
    rw [if_neg c2, h2 y hy]
    have c3 : y / m ≠ J.val := fun h => by
      by_cases h' : y % m < m / 2
      · exact c1 (b1.2 ⟨h, h'⟩)
      · exact c2 (b2.2 ⟨h, by omega⟩)
    by_cases c4 : y / m < J.val
    · rw [if_pos c4, if_pos (by omega)]
    · rw [if_neg c4, if_neg (by omega)]
  · rintro it it' v e ⟨h1, h2⟩
    unfold code.split_level_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun y hy => ?_⟩
    rw [h2 y hy, if_pos (by rw [vn]; exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [hnm]; exact hy))]

/-- The sum over a block of m places of a, from place base, read as a polynomial at z. -/
def blockSum (Q : ℕ) (a : List U32) (base m : ℕ) (z : ZMod Q) : ZMod Q :=
  ∑ t ∈ Finset.range m, (a[base + t]!.val : ZMod Q) * z ^ t

/-- The sums over the blocks of the level hold the value f at each point. -/
def Holds (Q : ℕ) (a : List U32) (m : ℕ) (z : ℕ → ZMod Q) (f : ℕ → ZMod Q) : Prop :=
  ∀ y < 8192, blockSum Q a (y / m * m) m (z y) = f y

theorem cast_plus (Q : ℕ) [NeZero Q] (x w c : ℕ) : (((x + w * c % Q) % Q : ℕ) : ZMod Q) = x + w * c := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]

theorem cast_minus (Q : ℕ) [NeZero Q] (x w c : ℕ) : (((x + Q - w * c % Q) % Q : ℕ) : ZMod Q) = x - w * c := by
  have : w * c % Q < Q := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne Q))
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul]

theorem cast_plus2 (Q : ℕ) [NeZero Q] (x f c : ℕ) : (((x * f % Q + c) % Q : ℕ) : ZMod Q) = x * f + c := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]

theorem holds_step (Q : ℕ) [NeZero Q] (a : List U32) (c : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m) (he : m / 2 * 2 = m)
    (hdiv : ∀ y < 8192, y / m * m + m ≤ 8192) (z : ℕ → ZMod Q) (f : ℕ → ZMod Q) (h : Holds Q a m z f)
    (hz : ∀ y < 8192, z y ^ (m / 2) = (if y % m < m / 2 then 1 else -1) * (c (y / m) : ZMod Q))
    (a' : List U32) (ha' : ∀ y < 8192, a'[y]!.val = levelOut Q c a m y) :
    Holds Q a' (m / 2) z f := by
  intro y hy
  have H := h y hy
  unfold blockSum at H ⊢
  set B := y / m * m
  have hB := hdiv y hy
  have split : ∀ g : ℕ → ZMod Q, ∑ t ∈ Finset.range m, g t =
      ∑ t ∈ Finset.range (m / 2), g t + ∑ t ∈ Finset.range (m / 2), g (m / 2 + t) := fun g => by
    rw [← Finset.sum_range_add, show m / 2 + m / 2 = m by omega]
  rw [split] at H
  have hyB : y = B + y % m := by have := Nat.div_add_mod y m; rw [mul_comm] at this; omega
  have hq : ∀ t < m, (B + t) / m = y / m ∧ (B + t) % m = t := fun t ht => by
    have : B + t = t + m * (y / m) := by simp only [B]; ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    simp
  have hr := Nat.mod_lt y (show 0 < m by omega)
  by_cases c1 : y % m < m / 2
  · have hb : y / (m / 2) * (m / 2) = B := by
      have hm' : m / 2 * (2 * (y / m)) = B := by simp only [B]; rw [show m / 2 * (2 * (y / m)) = y / m * (m / 2 * 2) by ring, he]
      have : y = y % m + (m / 2) * (2 * (y / m)) := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt c1, zero_add, mul_comm, hm']
    rw [hb]
    have e1 : ∀ t < m / 2, (a'[B + t]!.val : ZMod Q) = a[B + t]!.val + a[B + t + m / 2]!.val * c (y / m) := fun t ht => by
      obtain ⟨d1, d2⟩ := hq t (by omega)
      rw [ha' _ (by omega), levelOut, if_pos (by omega), d1, cast_plus]
    rw [Finset.sum_congr rfl fun t ht => by rw [e1 t (Finset.mem_range.1 ht)]]
    rw [← H]
    simp only [add_mul, Finset.sum_add_distrib, pow_add, hz y hy, if_pos c1, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show B + t + m / 2 = B + (m / 2 + t) by omega]; ring
  · have hb : y / (m / 2) * (m / 2) = B + m / 2 := by
      have hm' : m / 2 * (2 * (y / m) + 1) = B + m / 2 := by
        simp only [B]; rw [show m / 2 * (2 * (y / m) + 1) = y / m * (m / 2 * 2) + m / 2 by ring, he]
      have : y = (y % m - m / 2) + (m / 2) * (2 * (y / m) + 1) := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add, mul_comm, hm']
    rw [hb]
    have e1 : ∀ t < m / 2, (a'[B + m / 2 + t]!.val : ZMod Q) = a[B + t]!.val - a[B + m / 2 + t]!.val * c (y / m) :=
      fun t ht => by
      obtain ⟨d1, d2⟩ := hq (m / 2 + t) (by omega)
      rw [show B + m / 2 + t = B + (m / 2 + t) by omega, ha' _ (by omega), levelOut, if_neg (by omega), d1,
        show B + (m / 2 + t) - m / 2 = B + t by omega, cast_minus]
    rw [Finset.sum_congr rfl fun t ht => by rw [e1 t (Finset.mem_range.1 ht)]]
    rw [← H]
    simp only [sub_mul, Finset.sum_sub_distrib, pow_add, hz y hy, if_neg c1, neg_one_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show B + m / 2 + t = B + (m / 2 + t) by omega]; ring

@[step] theorem deref_mut_spec' {α : Type} (v : alloc.vec.Vec α) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ s', (back s').val = s'.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩

/-- Sums over blocks of 8192 coefficients are one sum. -/
theorem sum_blocks {R : Type} [CommRing R] (g : ℕ → R) (z : R) (B : ℕ) :
    ∑ j ∈ range 8192, (∑ i ∈ range B, g (8192 * i + j) * (z ^ 8192) ^ i) * z ^ j =
      ∑ pos ∈ range (8192 * B), g pos * z ^ pos := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show 8192 * (B + 1) = 8192 * B + 8192 by ring, Finset.sum_range_add, ← ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, add_mul, ← pow_mul, mul_assoc, ← pow_add]

/-- After t of B folds, place j holds the sum over the last t blocks, the oldest at the highest power. -/
def folded (Q : ℕ) (coef : ℕ → ℕ) (F : ZMod Q) (B t j : ℕ) : ZMod Q :=
  ∑ i ∈ range t, (coef (8192 * (B - t + i) + j) : ZMod Q) * F ^ i

theorem splitsOf_succ (Q : ℕ) (P : ℕ → ℕ) (L : ℕ) :
    splitsOf Q P (L + 1) = splitsOf Q P L ++ (List.range (2 ^ L)).map fun j => P (j * 2 ^ (13 - L)) ^ 2 ^ (12 - L) % Q := by
  simp only [splitsOf, List.range_succ, List.flatMap_append, List.cons_append]
  simp

theorem splitsOf_get (Q : ℕ) (P : ℕ → ℕ) : ∀ L, ∀ s < L, ∀ j < 2 ^ s,
    (splitsOf Q P L)[2 ^ s + j]! = P (j * 2 ^ (13 - s)) ^ 2 ^ (12 - s) % Q
  | 0, s, hs, _, _ => by omega
  | L + 1, s, hs, j, hj => by
    rw [splitsOf_succ]
    by_cases h : s < L
    · have hl : 2 ^ s + j < (splitsOf Q P L).length := by
        rw [splitsOf_length]
        have : 2 ^ s + 2 ^ s ≤ 2 ^ L := by rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
        omega
      rw [getElem!_pos _ _ (by simp only [List.length_append, List.length_map, List.length_range]; exact Nat.lt_add_right _ hl),
        List.getElem_append_left hl, ← getElem!_pos (splitsOf Q P L) (2 ^ s + j) hl]
      exact splitsOf_get Q P L s h j hj
    · obtain rfl : s = L := by omega
      rw [getElem!_pos _ _ (by simp [splitsOf_length]; omega), List.getElem_append_right (by simp [splitsOf_length])]
      simp [splitsOf_length]

theorem levelOut_lt (Q : ℕ) (hQ : 0 < Q) (c : ℕ → ℕ) (a : List U32) (m y : ℕ) : levelOut Q c a m y < Q := by
  unfold levelOut; split_ifs <;> exact Nat.mod_lt _ hQ

theorem column_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (coset : code.Coset) (P : ℕ → ℕ)
    (hP : coset.points.val.map (·.val) = (List.range 8192).map P) (hSl : coset.splits.val.length = 8192)
    (hSg : ∀ s < 13, ∀ j < 2 ^ s, coset.splits.val[2 ^ s + j]!.val = P (j * 2 ^ (13 - s)) ^ 2 ^ (12 - s) % Q.val)
    (hz : ∀ y < 8192, (P y : ZMod Q.val) ^ 8192 = (P 0 : ZMod Q.val) ^ 8192)
    (hc : ∀ s < 13, ∀ y < 8192, (P y : ZMod Q.val) ^ 2 ^ (12 - s) = (if y % 2 ^ (13 - s) < 2 ^ (12 - s) then 1 else -1) *
      (P (y / 2 ^ (13 - s) * 2 ^ (13 - s)) : ZMod Q.val) ^ 2 ^ (12 - s))
    (rows : Slice (Array U32 256#usize)) (stride row part blocks : Usize) (hp : part.val < 4) (hblk : 1 ≤ blocks.val)
    (hb : 8192 * blocks.val ≤ 2 ^ 32) (hr : (8192 * blocks.val - 1) / 64 * stride.val + row.val < rows.val.length) :
    code.column Q coset rows (stride, row, part) blocks ⦃ r => r.val.length = 8192 ∧ ∀ y < 8192, r.val[y]!.val < Q.val ∧
      (r.val[y]!.val : ZMod Q.val) = ∑ pos ∈ range (8192 * blocks.val),
        (coefAt rows.val stride.val row.val part.val pos : ZMod Q.val) * (P y : ZMod Q.val) ^ pos ⦄ := by
  have : NeZero Q.val := ⟨by omega⟩
  have plen : coset.points.val.length = 8192 := by have := congrArg List.length hP; simpa using this
  have pget : ∀ y < 8192, coset.points.val[y]!.val = P y := fun y hy => by
    have := congrArg (·[y]!) hP
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)] at this
    simpa [getElem!_pos coset.points.val y (by omega)] using this
  unfold code.column
  step as ⟨p0, ep0⟩
  have vp0 : p0.val = P 0 := by rw [← pget 0 (by norm_num), getElem!_pos _ _ (by omega)]; exact congrArg _ ep0
  step as ⟨factor, ef⟩
  step as ⟨a, ea⟩
  have hP' : code.POINTS.val = 8192 := by simp [code.POINTS]
  have vF : (factor.val : ZMod Q.val) = (P 0 : ZMod Q.val) ^ 8192 := by rw [ef, ZMod.natCast_mod, Nat.cast_pow, vp0]
  generalize hF : (P 0 : ZMod Q.val) ^ 8192 = F at vF hz
  generalize hcoef : coefAt rows.val stride.val row.val part.val = coef
  have L0 : code.column_loop0 Q ⟨0#usize, blocks⟩ rows (stride, row, part) blocks factor a ⦃ v => v.val.length = 8192 ∧
      ∀ j < 8192, v.val[j]!.val < Q.val ∧ (v.val[j]!.val : ZMod Q.val) = folded Q.val coef F blocks.val blocks.val j ⦄ := by
    unfold code.column_loop0
    refine index_loop _ (fun t (v : alloc.vec.Vec U32) => v.val.length = 8192 ∧ ∀ j < 8192, v.val[j]!.val < Q.val ∧
        (v.val[j]!.val : ZMod Q.val) = folded Q.val coef F blocks.val t j) _ _ _ _ (Nat.zero_le _)
      ⟨by rw [ea, List.length_replicate, hP'], fun j hj => ?_⟩ ?_ ?_
    · rw [ea, getElem!_pos _ _ (by rw [List.length_replicate, hP']; omega), List.getElem_replicate]
      exact ⟨by show 0 < Q.val; omega, by rw [folded, show ((0#usize : Usize).val) = 0 from rfl, Finset.sum_range_zero,
        show (0#u32 : U32).val = 0 from rfl, Nat.cast_zero]⟩
    · rintro b it it' v hbk e ⟨h1, h2⟩
      unfold code.column_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨s, back, es, eback⟩
      step as ⟨i, ei⟩
      step as ⟨i1, ei1⟩
      have hi1 : i1.val = blocks.val - 1 - b.val := by rw [ei1, ei]
      step with fold_spec Q hQ hQ' s (by rw [es, h1]) factor rows stride row part i1 hp (by
          rw [hi1]; refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_)) _) hr
          have : 8192 * (blocks.val - 1 - b.val) ≤ 8192 * (blocks.val - 1) := Nat.mul_le_mul_left _ (by omega)
          have : 8192 * (blocks.val - 1) + 8192 = 8192 * blocks.val := by rw [Nat.mul_sub_one]; omega
          omega) (by rw [hi1]; have := Nat.mul_le_mul_left 8192 (show blocks.val - 1 - b.val + 1 ≤ blocks.val by omega)
                     rw [Nat.mul_add, mul_one] at this; omega) as ⟨s1, w1, w2⟩
      refine ⟨_, rfl, by rw [eback, w1], fun j hj => ?_⟩
      rw [eback, w2 j hj, es]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [cast_plus2, (h2 j hj).2, vF, folded, folded, Finset.sum_range_succ', hi1]
      rw [hcoef, Finset.sum_mul, show blocks.val - (b.val + 1) + 0 = blocks.val - 1 - b.val by omega, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show blocks.val - (b.val + 1) + (k + 1) = blocks.val - b.val + k by omega, pow_succ, mul_assoc]
    · rintro it it' v e h
      unfold code.column_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with L0 as ⟨a1, l1, l2⟩
  have slen := hSl
  have sget : ∀ s < 13, ∀ j < 2 ^ s, (coset.splits.val[2 ^ s + j]!.val : ZMod Q.val) =
      (P (j * 2 ^ (13 - s)) : ZMod Q.val) ^ 2 ^ (12 - s) := fun s hs j hj => by
    rw [hSg s hs j hj, ZMod.natCast_mod, Nat.cast_pow]
  let z : ℕ → ZMod Q.val := fun y => (P y : ZMod Q.val)
  let fv : ℕ → ZMod Q.val := fun y => blockSum Q.val a1.val 0 8192 (z y)
  have L1 : code.column_loop1 Q ⟨0#usize, 13#usize⟩ coset.splits a1 ⦃ v => v.val.length = 8192 ∧
      (∀ i < 8192, v.val[i]!.val < Q.val) ∧ Holds Q.val v.val 1 z fv ⦄ := by
    unfold code.column_loop1
    refine index_loop _ (fun s (v : alloc.vec.Vec U32) => v.val.length = 8192 ∧ (∀ i < 8192, v.val[i]!.val < Q.val) ∧
        Holds Q.val v.val (2 ^ (13 - s)) z fv) _ _ _ _ (Nat.zero_le _) ⟨l1, fun i hi => (l2 i hi).1, fun y hy => ?_⟩ ?_ ?_
    · show blockSum _ _ (y / 2 ^ (13 - (0#usize : Usize).val) * 2 ^ (13 - (0#usize : Usize).val)) _ _ = _
      rw [show (0#usize : Usize).val = 0 from rfl, Nat.div_eq_of_lt (by norm_num; omega)]; rfl
    · rintro s it it' v hs e ⟨h1, h2, h3⟩
      have hs' : s.val < 13 := by simpa using hs
      unfold code.column_loop1.body
      simp only [e, bind_tc_ok]
      step as ⟨w, back, ew, eback⟩
      step with split_level_spec Q hQ hQ' w (by rw [ew, h1]) (alloc.vec.Vec.deref coset.splits)
        (by simp [alloc.vec.Vec.deref, slen]) s hs' as ⟨w2, m1, m2⟩
      have hm2 : 2 ≤ 2 ^ (13 - s.val) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 13 - s.val by omega))
      have he : 2 ^ (13 - s.val) / 2 * 2 = 2 ^ (13 - s.val) := by
        rw [show 13 - s.val = 12 - s.val + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      have hmh : 2 ^ (13 - s.val) / 2 = 2 ^ (12 - s.val) := by
        rw [show 13 - s.val = 12 - s.val + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      have hnm : 2 ^ s.val * 2 ^ (13 - s.val) = 8192 := by
        rw [← pow_add, show s.val + (13 - s.val) = 13 by omega]; rfl
      refine ⟨_, rfl, by rw [eback, m1], fun i hi => by rw [eback, m2 i hi]; exact levelOut_lt _ (by omega) _ _ _ _, ?_⟩
      have hh := holds_step Q.val w.val (fun j => (alloc.vec.Vec.deref coset.splits).val[2 ^ s.val + j]!.val)
        (2 ^ (13 - s.val)) hm2 he (fun y hy => by
          have : y / 2 ^ (13 - s.val) < 2 ^ s.val := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [hnm]; exact hy)
          have := Nat.mul_le_mul_right (2 ^ (13 - s.val)) (show y / 2 ^ (13 - s.val) + 1 ≤ 2 ^ s.val by omega)
          rw [add_mul, one_mul, hnm] at this; exact this) z fv (by rw [ew]; exact h3)
        (fun y hy => by
          have hq : y / 2 ^ (13 - s.val) < 2 ^ s.val := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [hnm]; exact hy)
          show (P y : ZMod Q.val) ^ _ = _
          rw [hmh, hc s.val hs' y hy]
          congr 1
          simp only [alloc.vec.Vec.deref, Slice.from_val]
          rw [sget s.val hs' _ hq]) (back w2).val (fun y hy => by rw [eback, m2 y hy])
      rw [hmh] at hh
      rw [show 13 - (s.val + 1) = 12 - s.val by omega]
      exact hh
    · rintro it it' v e h
      unfold code.column_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  step with L1 as ⟨r, r1, r2, r3⟩
  refine ⟨r1, fun y hy => ⟨r2 y hy, ?_⟩⟩
  have := r3 y hy
  simp only [blockSum, Nat.div_one, mul_one, Finset.sum_range_one, add_zero, pow_zero] at this
  rw [this]
  show blockSum Q.val a1.val 0 8192 _ = _
  unfold blockSum
  rw [← hcoef, ← sum_blocks (fun pos => (coefAt rows.val stride.val row.val part.val pos : ZMod Q.val)) (P y : ZMod Q.val),
    hz y hy]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [zero_add, (l2 j (Finset.mem_range.1 hj)).2, folded, hcoef]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.sub_self, zero_add]

/-- What column_spec says of one column. -/
def ColumnOk (Q : ℕ) (P : ℕ → ℕ) (rows : List (Array U32 256#usize)) (stride row part blocks : ℕ) (v : alloc.vec.Vec U32) :
    Prop :=
  v.val.length = 8192 ∧ ∀ y < 8192, v.val[y]!.val < Q ∧
    (v.val[y]!.val : ZMod Q) = ∑ pos ∈ range (8192 * blocks), (coefAt rows stride row part pos : ZMod Q) * (P y : ZMod Q) ^ pos

theorem push_columns_gen (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (coset : code.Coset) (P : ℕ → ℕ)
    (hP : coset.points.val.map (·.val) = (List.range 8192).map P) (hSl : coset.splits.val.length = 8192)
    (hSg : ∀ s < 13, ∀ j < 2 ^ s, coset.splits.val[2 ^ s + j]!.val = P (j * 2 ^ (13 - s)) ^ 2 ^ (12 - s) % Q.val)
    (hz : ∀ y < 8192, (P y : ZMod Q.val) ^ 8192 = (P 0 : ZMod Q.val) ^ 8192)
    (hc : ∀ s < 13, ∀ y < 8192, (P y : ZMod Q.val) ^ 2 ^ (12 - s) = (if y % 2 ^ (13 - s) < 2 ^ (12 - s) then 1 else -1) *
      (P (y / 2 ^ (13 - s) * 2 ^ (13 - s)) : ZMod Q.val) ^ 2 ^ (12 - s))
    (out : alloc.vec.Vec (alloc.vec.Vec U32)) (ho : out.val.length ≤ 2 ^ 16) (rows : Slice (Array U32 256#usize))
    (stride blocks : Usize) (n : ℕ) (hn : n ≤ 12) (hb : 8192 * blocks.val = 64 * 2 ^ n) (hblk : 1 ≤ blocks.val)
    (hs : stride.val ≤ 64) (hr : rows.val.length = 2 ^ n * stride.val) :
    code.push_columns Q out coset rows stride blocks ⦃ r => ∃ new, r.val = out.val ++ new ∧ new.length = 4 * stride.val ∧
      ∀ i < 4 * stride.val, ColumnOk Q.val P rows.val stride.val (i / 4) (i % 4) blocks.val new[i]! ⦄ := by
  unfold code.push_columns code.push_columns_loop
  have hb32 : 8192 * blocks.val ≤ 2 ^ 32 := by
    rw [hb]; have : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
    omega
  step as ⟨e4, ee4⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U32)) => ∃ new, v.val = out.val ++ new ∧ new.length = k ∧
      ∀ i < k, ColumnOk Q.val P rows.val stride.val (i / 4) (i % 4) blocks.val new[i]!) _ _ _ _ (Nat.zero_le _)
    ⟨[], by simp, rfl, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro i it it' v hi e ⟨new, h1, h2, h3⟩
    rw [ee4] at hi
    unfold code.push_columns_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨q, eq⟩
    step as ⟨p, ep⟩
    have hq : q.val < stride.val := by rw [eq]; omega
    step with column_spec Q hQ hQ' coset P hP hSl hSg hz hc rows stride q p blocks (by rw [ep]; omega) hblk hb32 (by
      rw [hr, hb]
      have : (64 * 2 ^ n - 1) / 64 = 2 ^ n - 1 := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      rw [this, Nat.sub_one_mul]
      have : stride.val ≤ 2 ^ n * stride.val := Nat.le_mul_of_pos_left _ (by positivity)
      omega) as ⟨col, c1, c2⟩
    have hl : v.val.length ≤ 2 ^ 16 + 256 := by rw [h1, List.length_append, h2]; omega
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, new ++ [col], by rw [ev', h1, List.append_assoc], by simp [h2], fun k hk => ?_⟩
    by_cases c : k < i.val
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ _ (by omega)]
      exact h3 k c
    · obtain rfl : k = i.val := by omega
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp only [h2, Nat.sub_self, List.getElem_cons_zero]
      rw [← eq, ← ep]
      exact ⟨c1, c2⟩
  · rintro it it' v e h
    unfold code.push_columns_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨new, h1, h2, h3⟩ := h
    exact (spec_ok _).2 ⟨_, rfl, new, h1, by rw [h2, ee4], fun i hi => h3 i (by rw [ee4]; exact hi)⟩

end Refine.Registry.Code
