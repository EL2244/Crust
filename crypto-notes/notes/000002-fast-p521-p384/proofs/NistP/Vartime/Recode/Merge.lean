import NistP.Vartime.Recode.Rows
/-! # Two ordered lists merged from both ends at once -/
namespace NistP.Vartime.Recode
open Isa

variable {A B S : List PosStep} {room : ℕ} {m : ℕ → W}

theorem far_toNat : FAR.toNat = 2 ^ 63 - 1 := rfl

theorem keyed_bounds {s : PosStep} (h : Fits s) : 0 < (keyed s).toNat ∧ (keyed s).toNat < FAR.toNat := by
  have := Bool.toNat_le s.neg
  rw [keyed_toNat h, far_toNat]
  obtain ⟨_, _, _⟩ := h
  omega

theorem head_of_perm {l l' : List PosStep} (hl : l.Pairwise fun a b => (keyed a).toNat < (keyed b).toNat) (hp : l'.Perm l) {x : PosStep} (hx : x ∈ l')
    (hm : ∀ y ∈ l', (keyed x).toNat ≤ (keyed y).toNat) : l.head? = some x := by
  cases l with
  | nil => exact absurd (hp.subset hx) List.not_mem_nil
  | cons h r =>
    rcases List.mem_cons.1 (hp.subset hx) with rfl | hr
    · rfl
    · have a := List.rel_of_pairwise_cons hl hr
      have b := hm h (hp.symm.subset List.mem_cons_self)
      omega

theorem last_of_perm {l l' : List PosStep} (hl : l.Pairwise fun a b => (keyed a).toNat < (keyed b).toNat) (hp : l'.Perm l) {x : PosStep} (hx : x ∈ l')
    (hm : ∀ y ∈ l', (keyed y).toNat ≤ (keyed x).toNat) : l.getLast? = some x := by
  have hr : l.reverse.Pairwise fun a b => (keyed b).toNat < (keyed a).toNat := List.pairwise_reverse.2 hl
  rw [← List.head?_reverse]
  cases h : l.reverse with
  | nil => rw [List.reverse_eq_nil_iff] at h; subst h; exact absurd (hp.subset hx) List.not_mem_nil
  | cons a r =>
    rw [h] at hr
    have mem : x ∈ a :: r := by rw [← h, List.mem_reverse]; exact hp.subset hx
    rcases List.mem_cons.1 mem with rfl | hx'
    · rfl
    · have b := List.rel_of_pairwise_cons hr hx'
      have c := hm a (hp.symm.subset (by rw [← List.mem_reverse, h]; exact List.mem_cons_self))
      omega

theorem Ordered.drop {l : List PosStep} (h : Ordered l) (n : ℕ) : Ordered (l.drop n) :=
  ⟨fun s hs => h.1 s (List.mem_of_mem_drop hs), List.Pairwise.sublist (List.drop_sublist _ _) h.2⟩

theorem Ordered.take {l : List PosStep} (h : Ordered l) (n : ℕ) : Ordered (l.take n) :=
  ⟨fun s hs => h.1 s (List.mem_of_mem_take hs), List.Pairwise.sublist (List.take_sublist _ _) h.2⟩

theorem listed_get (h : Listed m o A) {a : ℕ} (ha : a ≤ A.length) : m (o + 1 + a) = if a < A.length then keyed (A.getD a default) else FAR := by
  split
  · exact h.1.2 a ‹_›
  · rw [show a = A.length by omega]; exact h.2

theorem listed_before (h : Listed m o A) {a : ℕ} (ha : a ≤ A.length) : m (o + a) = if 0 < a then keyed (A.getD (a - 1) default) else 0 := by
  split
  · rw [show o + a = o + 1 + (a - 1) by omega]; exact h.1.2 (a - 1) (by omega)
  · rw [show a = 0 by omega, Nat.add_zero]; exact h.1.1

theorem drop_cons {l : List PosStep} {a : ℕ} (h : a < l.length) : l.drop a = l.getD a default :: l.drop (a + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem take_last {l : List PosStep} {a : ℕ} (h0 : 0 < a) (h : a ≤ l.length) : l.take a = l.take (a - 1) ++ [l.getD (a - 1) default] := by
  rw [show a = a - 1 + 1 by omega, List.take_add_one, List.getElem?_eq_getElem (by omega : a - 1 < l.length), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp

theorem ult_iff (x y : W) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]

theorem mask_toNat_sub (i : W) (b : Bool) (hi : i.toNat + 1 < 2 ^ 64) : (i - mask b).toNat = i.toNat + b.toNat := by
  cases b
  · simp [mask]
  · rw [mask, ite_eq_left rfl, BitVec.toNat_sub, BitVec.toNat_allOnes]; simp; omega

theorem mask_toNat_add (i : W) (b : Bool) (hi : 1 ≤ i.toNat ∨ b = false) : (i + mask b).toNat = i.toNat - b.toNat := by
  cases b
  · simp [mask]
  · rw [mask, ite_eq_left rfl, BitVec.toNat_add, BitVec.toNat_allOnes]
    have := i.isLt; simp at hi ⊢; omega

theorem Ends.start {a b : W} (hp : (A ++ B).Perm S) (ha : a.toNat = A.length) (hb : b.toNat = B.length) (hr : room ≤ 256)
    (la : A.length + 2 ≤ room) (lb : B.length + 2 ≤ room) : Ends A B S room 0 1 (.ofNat 64 (room + 1)) a (.ofNat 64 room + b) := by
  refine ⟨⟨0, 0, rfl, Nat.zero_le _, Nat.zero_le _, rfl, by rw [BitVec.toNat_ofNat]; omega, by simpa using hp⟩,
    ⟨A.length, B.length, by rw [hp.length_eq.symm, List.length_append]; omega, le_rfl, le_rfl, ha, ?_, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  · rw [List.take_length, List.take_length, ← List.length_append, hp.length_eq, List.take_length]; exact hp

/-- One turn: the two words that are chosen, and the four places, which are below `2 room` before the turn. -/
theorem Ends.turn {n : ℕ} {i j k l : W} (oA : Ordered A) (oB : Ordered B) (oS : Ordered S) (hA : Listed m 0 A) (hB : Listed m room B)
    (hr : room ≤ 256) (la : A.length + 2 ≤ room) (lb : B.length + 2 ≤ room) (hn : 2 * n < S.length) (e : Ends A B S room n i j k l) :
    let first := (m i.toNat).ult (m j.toNat)
    let second := (m k.toNat).ult (m l.toNat)
    i.toNat < 2 * room ∧ j.toNat < 2 * room ∧ k.toNat < 2 * room ∧ l.toNat < 2 * room ∧
    (if first then m i.toNat else m j.toNat) = keyed (S.getD n default) ∧
    (if second then m l.toNat else m k.toNat) = keyed (S.getD (S.length - 1 - n) default) ∧
    Ends A B S room (n + 1) (i - mask first) (j + 1 + mask first) (k - 1 - mask second) (l + mask second) := by
  intro first second
  obtain ⟨a, b, nab, a1, b1, ei, ej, hf⟩ := e.front
  obtain ⟨a', b', nab', a1', b1', ek, el, hb⟩ := e.back
  have fA := oA.1
  have fB := oB.1
  have mi := listed_get hA a1
  have mj := listed_get hB b1
  rw [Nat.zero_add, ← ei] at mi
  rw [show room + 1 + b = j.toNat by omega] at mj
  have mk : m k.toNat = if 0 < a' then keyed (A.getD (a' - 1) default) else 0 := by rw [ek]; simpa using listed_before hA a1'
  have ml := listed_before hB b1'
  rw [← el] at ml
  have l1 := hf.length_eq
  simp only [List.length_append, List.length_drop] at l1
  have len : S.length = A.length + B.length := by omega
  have oSd' := oS.drop n
  have mem : ∀ {l : List PosStep} {a : ℕ}, a < l.length → l.getD a default ∈ l := fun h => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h
  have lt_drop : ∀ {l : List PosStep} {a : ℕ} (o : Ordered l) (h : a < l.length), ∀ z ∈ l.drop a,
      (keyed (l.getD a default)).toNat ≤ (keyed z).toNat := fun {l a} o h z hz => by
    rw [drop_cons h] at hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_rfl
    · have p := (o.drop a).2
      rw [drop_cons h] at p
      exact (List.rel_of_pairwise_cons p hz).le
  have le_take : ∀ {l : List PosStep} {a : ℕ} (o : Ordered l) (h0 : 0 < a) (h : a ≤ l.length), ∀ z ∈ l.take a,
      (keyed z).toNat ≤ (keyed (l.getD (a - 1) default)).toNat := fun {l a} o h0 h z hz => by
    rw [take_last h0 h] at hz
    rcases List.mem_append.1 hz with hz | hz
    · have p := (o.take a).2
      rw [take_last h0 h, List.pairwise_append] at p
      exact (p.2.2 z hz _ List.mem_cons_self).le
    · rw [List.mem_singleton.1 hz]
  -- the front
  obtain ⟨x, ex, hx, cx⟩ : ∃ x, (if first then m i.toNat else m j.toNat) = keyed x ∧ (S.drop n).head? = some x ∧
      (first = true ∧ a < A.length ∧ x = A.getD a default ∨ first = false ∧ b < B.length ∧ x = B.getD b default) := by
    by_cases ha : a < A.length <;> by_cases hb' : b < B.length
    · have fx := fA _ (mem ha)
      have fy := fB _ (mem hb')
      by_cases c : (keyed (A.getD a default)).toNat < (keyed (B.getD b default)).toNat
      · have : first = true := by rw [ult_iff, mi, mj, ite_eq_left ha, ite_eq_left hb']; exact c
        refine ⟨_, by rw [ite_eq_left this, mi, ite_eq_left ha], head_of_perm oSd'.2 hf (List.mem_append_left _ (by rw [drop_cons ha]; exact List.mem_cons_self)) ?_,
          .inl ⟨this, ha, rfl⟩⟩
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact lt_drop oA ha z hz
        · exact c.le.trans (lt_drop oB hb' z hz)
      · have : first = false := by rw [Bool.eq_false_iff, ne_eq, ult_iff, mi, mj, ite_eq_left ha, ite_eq_left hb']; exact c
        refine ⟨_, by rw [ite_eq_right (by simp [this]), mj, ite_eq_left hb'], head_of_perm oSd'.2 hf (List.mem_append_right _ (by rw [drop_cons hb']; exact List.mem_cons_self)) ?_,
          .inr ⟨this, hb', rfl⟩⟩
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact (Nat.le_of_not_lt c).trans (lt_drop oA ha z hz)
        · exact lt_drop oB hb' z hz
    · have fx := fA _ (mem ha)
      have : first = true := by rw [ult_iff, mi, mj, ite_eq_left ha, ite_eq_right hb']; exact (keyed_bounds fx).2
      refine ⟨_, by rw [ite_eq_left this, mi, ite_eq_left ha], head_of_perm oSd'.2 hf (List.mem_append_left _ (by rw [drop_cons ha]; exact List.mem_cons_self)) ?_,
        .inl ⟨this, ha, rfl⟩⟩
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact lt_drop oA ha z hz
      · rw [List.drop_eq_nil_of_le (by omega)] at hz; cases hz
    · have fy := fB _ (mem hb')
      have : first = false := by
        rw [Bool.eq_false_iff, ne_eq, ult_iff, mi, mj, ite_eq_right ha, ite_eq_left hb']; exact Nat.not_lt.2 (keyed_bounds fy).2.le
      refine ⟨_, by rw [ite_eq_right (by simp [this]), mj, ite_eq_left hb'], head_of_perm oSd'.2 hf (List.mem_append_right _ (by rw [drop_cons hb']; exact List.mem_cons_self)) ?_,
        .inr ⟨this, hb', rfl⟩⟩
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rw [List.drop_eq_nil_of_le (by omega)] at hz; cases hz
      · exact lt_drop oB hb' z hz
    · omega
  have sn : S.getD n default = x := by
    rw [List.head?_drop] at hx
    rw [List.getD_eq_getElem?_getD, hx]; rfl
  have sd : S.drop n = x :: S.drop (n + 1) := by rw [drop_cons (by omega), sn]
  -- the back
  obtain ⟨y, ey, hy, cy⟩ : ∃ y, (if second then m l.toNat else m k.toNat) = keyed y ∧ (S.take (a' + b')).getLast? = some y ∧
      (second = true ∧ 0 < b' ∧ y = B.getD (b' - 1) default ∨ second = false ∧ 0 < a' ∧ y = A.getD (a' - 1) default) := by
    by_cases ha : 0 < a' <;> by_cases hb' : 0 < b'
    · have fx := fA _ (mem (a := a' - 1) (by omega))
      have fy := fB _ (mem (a := b' - 1) (by omega))
      by_cases c : (keyed (A.getD (a' - 1) default)).toNat < (keyed (B.getD (b' - 1) default)).toNat
      · have : second = true := by rw [ult_iff, mk, ml, ite_eq_left ha, ite_eq_left hb']; exact c
        refine ⟨_, by rw [ite_eq_left this, ml, ite_eq_left hb'], last_of_perm (oS.take _).2 hb
          (List.mem_append_right _ (by rw [take_last hb' b1']; exact List.mem_append_right _ List.mem_cons_self)) ?_, .inl ⟨this, hb', rfl⟩⟩
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact (le_take oA ha a1' z hz).trans c.le
        · exact le_take oB hb' b1' z hz
      · have : second = false := by rw [Bool.eq_false_iff, ne_eq, ult_iff, mk, ml, ite_eq_left ha, ite_eq_left hb']; exact c
        refine ⟨_, by rw [ite_eq_right (by simp [this]), mk, ite_eq_left ha], last_of_perm (oS.take _).2 hb
          (List.mem_append_left _ (by rw [take_last ha a1']; exact List.mem_append_right _ List.mem_cons_self)) ?_, .inr ⟨this, ha, rfl⟩⟩
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact le_take oA ha a1' z hz
        · exact (le_take oB hb' b1' z hz).trans (Nat.le_of_not_lt c)
    · have fx := fA _ (mem (a := a' - 1) (by omega))
      have : second = false := by
        rw [Bool.eq_false_iff, ne_eq, ult_iff, mk, ml, ite_eq_left ha, ite_eq_right hb']; simp
      refine ⟨_, by rw [ite_eq_right (by simp [this]), mk, ite_eq_left ha], last_of_perm (oS.take _).2 hb
        (List.mem_append_left _ (by rw [take_last ha a1']; exact List.mem_append_right _ List.mem_cons_self)) ?_, .inr ⟨this, ha, rfl⟩⟩
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact le_take oA ha a1' z hz
      · rw [show b' = 0 by omega, List.take_zero] at hz; cases hz
    · have fy := fB _ (mem (a := b' - 1) (by omega))
      have : second = true := by rw [ult_iff, mk, ml, ite_eq_right ha, ite_eq_left hb']; exact (keyed_bounds fy).1
      refine ⟨_, by rw [ite_eq_left this, ml, ite_eq_left hb'], last_of_perm (oS.take _).2 hb
        (List.mem_append_right _ (by rw [take_last hb' b1']; exact List.mem_append_right _ List.mem_cons_self)) ?_, .inl ⟨this, hb', rfl⟩⟩
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rw [show a' = 0 by omega, List.take_zero] at hz; cases hz
      · exact le_take oB hb' b1' z hz
    · omega
  have sl : S.getD (S.length - 1 - n) default = y := by
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega), List.getElem?_take_of_lt (by omega)] at hy
    rw [show S.length - 1 - n = a' + b' - 1 by omega, List.getD_eq_getElem?_getD, hy]; rfl
  have st : S.take (a' + b') = S.take (a' + b' - 1) ++ [y] := by rw [take_last (by omega) (by omega), ← sl, show S.length - 1 - n = a' + b' - 1 by omega]
  refine ⟨by omega, by omega, by omega, by omega, ex.trans (congrArg keyed sn.symm), ey.trans (congrArg keyed sl.symm), ?_, ?_⟩
  · rcases cx with ⟨c, ha, rfl⟩ | ⟨c, hb', rfl⟩
    · refine ⟨a + 1, b, by omega, ha, b1, ?_, ?_, ?_⟩
      · rw [c, mask_toNat_sub _ _ (by omega), ei]; rfl
      · rw [c, mask_toNat_add _ _ (.inl (by rw [BitVec.toNat_add]; change 1 ≤ (_ + 1) % _; omega)), BitVec.toNat_add]
        change (_ + 1) % _ - 1 = _; omega
      · rw [drop_cons ha, sd, List.cons_append] at hf; exact hf.cons_inv
    · refine ⟨a, b + 1, by omega, a1, hb', ?_, ?_, ?_⟩
      · rw [c, mask_toNat_sub _ _ (by omega), ei]; rfl
      · rw [c, mask_toNat_add _ _ (.inr rfl), BitVec.toNat_add]; change (_ + 1) % _ - 0 = _; omega
      · rw [drop_cons hb', sd] at hf; exact (List.perm_middle.symm.trans hf).cons_inv
  · rcases cy with ⟨c, hb', rfl⟩ | ⟨c, ha, rfl⟩
    · refine ⟨a', b' - 1, by omega, a1', by omega, ?_, ?_, ?_⟩
      · rw [c, ← ek]; apply congrArg; apply BitVec.eq_of_toNat_eq; simp [mask, BitVec.toNat_sub]; omega
      · rw [c, mask_toNat_add _ _ (.inl (by omega)), el]; simp; omega
      · rw [take_last hb' b1', st, ← List.append_assoc] at hb
        rw [show a' + (b' - 1) = a' + b' - 1 by omega]
        exact List.perm_append_right_iff _ |>.1 hb
    · refine ⟨a' - 1, b', by omega, by omega, b1', ?_, ?_, ?_⟩
      · rw [c]; simp [mask, BitVec.toNat_sub]; omega
      · rw [c, mask_toNat_add _ _ (.inr rfl), el]; rfl
      · rw [take_last ha a1', st] at hb
        rw [show a' - 1 + b' = a' + b' - 1 by omega]
        have p : (A.take (a' - 1) ++ [A.getD (a' - 1) default] ++ B.take b').Perm (A.take (a' - 1) ++ B.take b' ++ [A.getD (a' - 1) default]) := by
          rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
        exact List.perm_append_right_iff _ |>.1 (p.symm.trans hb)

end NistP.Vartime.Recode
