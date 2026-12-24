import Proof.Keccak.Meaning
/-! # Soundness: names, sums, products, slices -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

variable {P : Trie Desc} {α : Nat → W} {ν : Nat → State} {e : Nat → W}

theorem sameW_eq {a b : W} (h : sameW a b = true) : a = b := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

theorem sameAtom_eq {a b : Atom} (h : sameAtom a b = true) : a = b := by
  cases a <;> cases b <;> simp only [sameAtom, Bool.false_eq_true] at h
  · rw [sameW_eq h]
  · rw [Nat.eq_of_beq_eq_true h]

theorem sameName_eq {a b : Name} (h : sameName a b = true) : a = b := by
  cases a <;> cases b <;> simp only [sameName, Bool.false_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  · rw [sameAtom_eq h]
  · rw [h.1, h.2]
  · rw [h.1, h.2]

theorem via_sound (C : Con P α ν) {n k inner} (hi : ∀ s, inner s = true → Name.val α ν n = (ν s).getD k 0) (s)
    (h : via P n k inner s = true) : n.val α ν = (ν s).getD k 0 := by
  rw [via, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [sameName_eq h]; rfl
  · split at h
    · rename_i l e
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      rw [sameName_eq h.2, C.2 _ _ e, Desc.eval, range_getD _ h.1]; rfl
    · rename_i s' l e
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      rw [hi _ h.2, C.2 _ _ e, Desc.eval, range_getD _ h.1.1, atomAt, List.getD_eq_getElem?_getD (l := l),
        List.getElem?_eq_none h.1.2]
      exact BitVec.xor_zero.symm
    · rename_i s' e
      rw [hi _ h, C.2 _ _ e]; rfl
    · cases h

theorem same_sound (C : Con P α ν) {n k s} (h : same P n k s = true) : n.val α ν = (ν s).getD k 0 :=
  via_sound C (via_sound C (via_sound (inner := fun _ => false) C fun _ h => nomatch h)) s h

theorem find_sound (C : Con P α ν) {n s k} (h : find P n s = some k) : k < 25 ∧ n.val α ν = (ν s).getD k 0 := by
  simp only [find] at h
  split at h <;> cases h
  rename_i e
  rw [Bool.and_eq_true, Nat.blt_eq] at e
  exact ⟨e.1, same_sound C e.2⟩

theorem resolve_sound (C : Con P α ν) {t n k} (h : resolve P t n = some k) : k < 64 ∧ n.val α ν = words P α ν t k := by
  unfold resolve at h
  unfold words
  generalize P.get t = o at h
  split at h
  · have := find_sound C h
    exact ⟨by omega, this.2⟩
  · have := find_sound C h
    exact ⟨by omega, this.2⟩
  · rename_i s rc
    split at h
    · rename_i e; cases h; rw [sameName_eq e]; exact ⟨by omega, rfl⟩
    · have := find_sound C h
      exact ⟨by omega, by rw [this.2]; simp [this.1]⟩
  · rename_i s l
    split at h
    · rename_i e; cases h
      have := find_sound C e
      exact ⟨by omega, by rw [this.2]; simp [this.1]⟩
    · rename_i a _
      dsimp only at h
      split at h
      case isFalse => cases h
      · rename_i e; cases h
        rw [Bool.and_eq_true, Nat.blt_eq] at e
        refine ⟨by omega, ?_⟩
        simp only [show ¬ 25 + indexOf a l 0 < 25 by omega, if_false, Nat.add_sub_cancel_left, atomAt, ← sameAtom_eq e.2]
        rfl
    · cases h
  · cases h

theorem plus_sound {F v a} (hv : v < 64) (h : ∀ i, a = .n i → e v = α i) :
    ev e (plus F v a).1 ^^^ (plus F v a).2 = ev e F ^^^ a.eval α := by
  cases a with
  | c w => rfl
  | n i => simp only [plus, ev_xor, ev_unit _ _ hv, rot_zero, BitVec.xor_zero, h i rfl, Atom.eval]

theorem words_round {t s rc} (h : P.get t = some (.round s rc)) :
    (∀ j, j < 25 → words P α ν t j = (ν s).getD j 0) ∧ words P α ν t 25 = rc.eval α ∧
    ∀ q, words P α ν t (26 + q) = mid (ν s) (along q 1) &&& mid (ν s) (along q 2) := by
  refine ⟨fun j hj => by simp [words, h, hj], by simp [words, h], fun q => ?_⟩
  simp only [words, h, show ¬ 26 + q < 25 by omega, show ¬ 26 + q = 25 by omega, if_false, Nat.add_sub_cancel_left]

theorem target_sound (C : Con P α ν) {t k T d n} (h : target P t k = some ((T, d), n)) :
    n.val α ν = ev (words P α ν t) T ^^^ d := by
  unfold target at h
  split at h
  case isFalse => cases h
  rename_i e
  rw [Nat.blt_eq] at e
  split at h
  · rename_i l g
    cases h
    rw [ev_unit _ _ (by omega), rot_zero, BitVec.xor_zero]
    simp only [words, g]
    rw [C.2 _ _ g, Desc.eval, range_getD _ e]; rfl
  · rename_i s l g
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have := plus_sound (e := words P α ν t) (α := α) (F := unit k 0) (v := 25 + k) (a := l.getD k (.c 0)) (by omega) fun i hi => by
      simp only [words, g, show ¬ 25 + k < 25 by omega, if_false, Nat.add_sub_cancel_left, atomAt, hi]; rfl
    rw [h.1] at this
    rw [this, ← h.2, Name.val, C.2 _ _ g, Desc.eval, range_getD _ e, ev_unit _ _ (by omega), rot_zero]
    simp only [words, g, e, if_true]; rfl
  · rename_i s rc g
    obtain ⟨w1, w2, w3⟩ := words_round (α := α) (ν := ν) g
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have := plus_sound (e := words P α ν t) (α := α) (F := Nat.xor (moved k) (Nat.xor (moved (along k 2)) (unit (26 + k) 0))) (v := 25)
      (a := if Nat.beq k 0 then rc else .c 0) (by omega) fun i hi => by
        split at hi
        · rw [w2, hi]; rfl
        · cases hi
    rw [h.1] at this
    rw [this, ← h.2, Name.val, C.2 _ _ g, Desc.eval, round_getD _ _ e, ev_xor, ev_xor, ev_moved w1 e, ev_moved w1 (along_lt _ e),
      ev_unit _ _ (by omega), rot_zero, w3]
    cases k <;> rfl
  · cases h

/-- Closes equations between sums of products of words, bit by bit. -/
macro "bitwise" : tactic => `(tactic|
  (refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
   simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
   grind))

theorem addMask_val (m F) : ∀ l : Sum, Sum.val e (addMask m F l) = (m &&& ev e F) ^^^ Sum.val e l
  | [] => rfl
  | (n, G) :: r => by
    rw [addMask]
    split
    · rename_i h; obtain rfl := sameW_eq h
      split
      · rename_i g; obtain rfl := Nat.eq_of_beq_eq_true g
        simp only [Sum.val]; bitwise
      · simp only [Sum.val, ev_xor]; bitwise
    · simp only [Sum.val, addMask_val m F r]; ac_rfl

theorem takeForm_val (F) : ∀ l : Sum, Sum.val e l = ((takeForm F l).1 &&& ev e F) ^^^ Sum.val e (takeForm F l).2
  | [] => by simp [takeForm, Sum.val]
  | (n, G) :: r => by
    rw [takeForm]
    split
    · rename_i g; obtain rfl := Nat.eq_of_beq_eq_true g; rfl
    · simp only [Sum.val]; rw [takeForm_val F r]; ac_rfl

theorem add_val (m F) (l : Sum) : Sum.val e (add m F l) = (m &&& ev e F) ^^^ Sum.val e l := by
  rw [takeForm_val F l, add]
  dsimp only
  split
  · rename_i h; rw [← sameW_eq h]; bitwise
  · rw [addMask_val]; bitwise

theorem sumXor_val : ∀ a b : Sum, Sum.val e (sumXor a b) = Sum.val e a ^^^ Sum.val e b
  | [], b => by simp [sumXor, Sum.val]
  | (m, F) :: r, b => by rw [sumXor, sumXor_val r, add_val, Sum.val]; ac_rfl

theorem sumRot_val (k) : ∀ a : Sum, Sum.val e (sumRot k a) = (Sum.val e a).rotateLeft k
  | [] => (rot_nil k).symm
  | (m, F) :: r => by rw [sumRot, Sum.val, Sum.val, sumRot_val k r, ev_rotF, rot_xor, rot_and]

theorem sumAnd_val (c) : ∀ a : Sum, Sum.val e (sumAnd c a) = Sum.val e a &&& c
  | [] => by simp [sumAnd, Sum.val]
  | (m, F) :: r => by rw [sumAnd, add_val, sumAnd_val c r, Sum.val]; bitwise

theorem Aff.xor_val (a b : Aff) : (a.xor b).val e = a.val e ^^^ b.val e := by
  simp only [Aff.xor, Aff.val, sumXor_val]; ac_rfl

theorem Aff.mask_val (a : Aff) (c) : (a.mask c).val e = a.val e &&& c := by
  simp only [Aff.mask, Aff.val, sumAnd_val]; bitwise

theorem Aff.rot_val (a : Aff) (k) : (a.rot k).val e = (a.val e).rotateLeft k := by
  simp only [Aff.rot, Aff.val, sumRot_val, rot_xor]

theorem ones_and (x : W) : ones &&& x = x := BitVec.allOnes_and

/-- If there is a sum, the word is its value. -/
def Gives (e : Nat → W) (a : Option Aff) (w : W) : Prop := ∀ x, a = some x → w = x.val e

theorem lanesBelow_bit {n j : Nat} (hn : n ≤ 25) (hj : j < size) : (lanesBelow n).testBit j = decide (j % 64 < n) := by
  have this_1 : ∀ n, n < 26 → ∀ r, r < 64 → ∀ v, v < 64 → (lanesBelow n).testBit (64 * r + v) = decide (v < n) := by decide +kernel
  have := size_eq
  rw [← this_1 n (by omega) (j / 64) (by omega) _ (by omega), Nat.div_add_mod]

theorem lanes_only {F j : Nat} (h : Nat.land F lanesOnly = F) (hj : j < size) (b : F.testBit j = true) : j % 64 < 25 := by
  rw [← h] at b
  have := (Bool.and_eq_true_iff.1 ((Nat.testBit_and ..).symm.trans b)).2
  rwa [lanesOnly, lanesBelow_bit (Nat.le_refl _) hj, decide_eq_true_eq] at this

theorem inStep_sound {t s F} (h : inStep P t s F = true) : ev (words P α ν t) F = ev ((ν s).getD · 0) F := by
  simp only [inStep, Bool.and_eq_true, Nat.beq_eq] at h
  have w : ∀ k, k < 25 → words P α ν t k = (ν s).getD k 0 := by
    intro k hk
    have h2 := h.2
    unfold base at h2
    unfold words
    generalize P.get t = o at h2
    rcases o with _ | _ | _ | _ | _ <;> simp only [Nat.beq_eq, Bool.false_eq_true] at h2 <;> simp [h2, hk]
  refine total_congr fun j hj => ?_
  unfold term
  split
  · rename_i b
    rw [w _ (lanes_only h.1 hj b)]
  · rfl

theorem ev_shift {G : Nat} (h : ∀ j, j < size → G.testBit j = true → j % 64 < 25) :
    ev e (Nat.shiftLeft G 25) = ev (fun v => e (25 + v)) G := by
  have := size_eq
  show total (term e (G <<< 25)) size = total _ size
  rw [show size = 25 + (size - 25) by omega, total_add, total_congr (u := fun _ => 0#64), total_zero, BitVec.zero_xor,
    Nat.add_comm 25 (size - 25), total_add, total_congr (n := 25) (u := fun _ => 0#64), total_zero, BitVec.xor_zero]
  · refine total_congr fun j hj => ?_
    simp only [term, Nat.testBit_shiftLeft, ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    split
    · have := h j (by omega) ‹_›
      rw [show (25 + j) % 64 = 25 + j % 64 by omega, show (25 + j) / 64 = j / 64 by omega]
    · rfl
  · intro j hj
    unfold term
    split
    · have := h (size - 25 + j) (by omega) ‹_›; omega
    · rfl
  · intro j hj
    have : ¬ 25 ≤ j := by omega
    simp [term, Nat.testBit_shiftLeft, this]

theorem formIn_sound (C : Con P α ν) {t s F G} (h : formIn P t s F = some G) : ev (words P α ν t) G = ev ((ν s).getD · 0) F := by
  unfold formIn at h
  split at h
  · cases h; exact inStep_sound ‹_›
  split at h
  case h_2 => cases h
  rename_i b l g
  split at h <;> cases h
  rename_i z
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at z
  obtain ⟨⟨rfl, z1⟩, z2⟩ := z
  rw [lift, ev_xor, ev_shift (G := Nat.land F (lanesBelow l.length)) fun j hj b => lanes_only z1 hj (Bool.and_eq_true_iff.1 ((Nat.testBit_and ..).symm.trans b)).1,
    ev, ev, ev, ← total_xor]
  refine total_congr fun j hj => ?_
  have e : (Nat.land F (lanesBelow l.length)).testBit j = (F.testBit j && decide (j % 64 < l.length)) := by
    rw [← lanesBelow_bit z2 hj]; exact Nat.testBit_and ..
  simp only [term, e]
  cases f : F.testBit j
  · simp
  · have k := lanes_only z1 hj f
    rw [C.2 _ _ g, Desc.eval, range_getD _ k, rot_xor]
    simp only [words, g, k, if_true, show ¬ 25 + j % 64 < 25 by omega, if_false, Nat.add_sub_cancel_left, Bool.true_and, decide_eq_true_eq]
    split
    · rfl
    · rw [atomAt, List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_none (by omega)]
      exact congrArg _ (rot_nil _).symm

theorem toAff_sound (C : Con P α ν) {t v w} (h : V.Is P α ν v w) : Gives (words P α ν t) (toAff P t v) w := by
  intro x hx
  cases v with
  | none => cases hx
  | c y => cases hx; exact h.trans BitVec.zero_xor.symm
  | nm n r c =>
    have gen : (resolve P t n).map (fun k => ([(ones, unit k r)], c)) = some x → w = x.val (words P α ν t) := fun hx => by
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := resolve_sound C hk
      rw [h, this.2]; simp only [Aff.val, Sum.val, ones_and, ev_unit _ _ this.1, BitVec.xor_zero]
    cases n with
    | form s F =>
      obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [h]; simp only [Aff.val, Sum.val, ones_and, ev_rotF, formIn_sound C hG, BitVec.xor_zero, Name.val]
    | _ => exact gen hx
  | lin s l c =>
    simp only [toAff] at hx
    split at hx <;> cases hx
    rename_i g
    obtain rfl := Nat.eq_of_beq_eq_true g; exact h

theorem factors_sound {t q r F G} (hr : isRound P t = true) (hq : q < 25) (h : factors q r F G = true) :
    ev (words P α ν t) F &&& ev (words P α ν t) G = ev (words P α ν t) (unit (26 + q) r) := by
  unfold isRound at hr
  split at hr
  · rename_i s rc g
    obtain ⟨w1, _, w3⟩ := words_round (α := α) (ν := ν) g
    simp only [factors, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2, ev_rotF, ev_rotF, ev_moved w1 (along_lt _ hq), ev_moved w1 (along_lt _ hq), ev_unit _ _ (by omega), w3, rot_and]
  · cases hr

theorem mul_sound {h : Hint} {a b x} (g : mul P h a b = some x) :
    x.val (words P α ν h.step) = a.val (words P α ν h.step) &&& b.val (words P α ν h.step) := by
  unfold mul at g
  split at g
  · cases g; rw [Aff.mask_val]; simp only [Aff.val, Sum.val]; bitwise
  · cases g; rw [Aff.mask_val]; simp only [Aff.val, Sum.val]; bitwise
  · rename_i m F c n G d
    split at g <;> cases g
    rename_i z
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at z
    have : ev (words P α ν h.step) (unit (26 + h.q) h.r) = ev (words P α ν h.step) F &&& ev (words P α ν h.step) G := by
      rcases z.2 with y | y
      · exact (factors_sound z.1.1 z.1.2 y).symm
      · rw [BitVec.and_comm]; exact (factors_sound z.1.1 z.1.2 y).symm
    simp only [Aff.val, add_val, Sum.val, this]; bitwise
  · cases g

theorem mulO_sound {h : Hint} {a b u v} (ha : Gives (words P α ν h.step) a u) (hb : Gives (words P α ν h.step) b v) :
    Gives (words P α ν h.step) (mulO P h a b) (u &&& v) := by
  intro x hx
  unfold mulO at hx
  split at hx
  · rw [mul_sound hx, ha _ rfl, hb _ rfl]
  · cases hx

theorem addIf_sound {b a acc u v} (ha : Gives e a u) (hb : Gives e acc v) :
    Gives e (addIf b a acc) ((if b then u else 0#64) ^^^ v) := by
  intro x hx
  cases b
  · rw [← hb x hx]; exact BitVec.zero_xor
  · simp only [addIf, if_true] at hx ⊢
    split at hx
    · cases hx; rw [Aff.xor_val, ha _ rfl, hb _ rfl]
    · cases hx

theorem bit_eq (i k : Nat) : bit i k = i.testBit k := by
  show Nat.beq ((i >>> k) &&& 1) 1 = _
  rw [Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (i >>> k) with h | h <;> rw [h] <;> rfl

theorem tern_sound {h : Hint} {i a b c u v w} (ha : Gives (words P α ν h.step) a u) (hb : Gives (words P α ν h.step) b v)
    (hc : Gives (words P α ν h.step) c w) : Gives (words P α ν h.step) (tern P h i a b c) ((Op.tern i).eval u v w) := by
  have := addIf_sound (b := bit i 0 ^^ bit i 1 ^^ bit i 2 ^^ bit i 3 ^^ bit i 4 ^^ bit i 5 ^^ bit i 6 ^^ bit i 7)
    (mulO_sound (mulO_sound ha hb) hc) <|
    addIf_sound (b := bit i 0 ^^ bit i 2 ^^ bit i 4 ^^ bit i 6) (mulO_sound ha hb) <|
    addIf_sound (b := bit i 0 ^^ bit i 1 ^^ bit i 4 ^^ bit i 5) (mulO_sound ha hc) <|
    addIf_sound (b := bit i 0 ^^ bit i 1 ^^ bit i 2 ^^ bit i 3) (mulO_sound hb hc) <|
    addIf_sound (b := bit i 0 ^^ bit i 4) ha <| addIf_sound (b := bit i 0 ^^ bit i 2) hb <| addIf_sound (b := bit i 0 ^^ bit i 1) hc <|
    (show Gives _ (some ([], if bit i 0 then ones else 0#64)) (if bit i 0 then ones else 0#64) from
      fun x hx => by cases hx; exact BitVec.zero_xor.symm)
  intro x hx
  rw [← this x hx]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have o : ones.getLsbD j = true := by rw [show ones = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simpa using hj
  have c1 : ∀ (p : Bool) (y z : W), (if p then y else z).getLsbD j = if p then y.getLsbD j else z.getLsbD j := by
    intro p; cases p <;> intros <;> rfl
  have c2 : ∀ k (y : W), (ternBit i k y).getLsbD j = (i.testBit k && y.getLsbD j) := by
    intro k y; unfold ternBit; cases i.testBit k <;> simp
  simp only [Op.eval, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, c1, c2, o, hj, bit_eq,
    BitVec.getLsbD_zero, decide_true, Bool.true_and]
  cases u.getLsbD j <;> cases v.getLsbD j <;> cases w.getLsbD j <;> simp <;> grind

end PQ.Keccak
