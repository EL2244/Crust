import Proof.Left.Flows
import Proof.Left.Rel
import Proof.Top.Hashing
import Proof.Dsa.Table
/-! # The flows are sound -/
namespace PQ.Left
open PQ.Keccak PQ.Top
open Isa (W bytesOf)
open Spec.Keccak (little)

/-! ## Masks -/

theorem bit_ones (n k : Nat) : (ones n).testBit k = decide (k < n) := Nat.testBit_two_pow_sub_one n k

theorem bit_without (a b k : Nat) : (without a b).testBit k = (a.testBit k && !b.testBit k) := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]; cases a.testBit k <;> cases b.testBit k <;> rfl

theorem bit_255 (k : Nat) : Nat.testBit 255 k = decide (k < 8) := bit_ones 8 k

theorem bit_places : ∀ (l : List Nat) (k : Nat), (placesMask l).testBit k = decide (k / 8 ∈ l)
  | [], k => by simp [placesMask]
  | p :: l, k => by
    have := bit_places l k
    simp only [placesMask, List.foldr, Nat.testBit_or, Nat.testBit_shiftLeft, bit_255, List.mem_cons] at this ⊢
    rw [this]
    by_cases e : k / 8 = p
    · simp [e]; omega
    · have : ¬(8 * p ≤ k ∧ k - 8 * p < 8) := by omega
      simp only [e, false_or]
      rw [← Bool.decide_and, decide_eq_false this, Bool.false_or]

theorem bit_words : ∀ (l : List Bool) (k : Nat), (wordsMask l).testBit k = l.getD (k / 8) false
  | [], k => by simp [wordsMask]
  | b :: l, k => by
    simp only [wordsMask, Nat.testBit_or, Nat.testBit_shiftLeft, bit_words l]
    by_cases e : k < 8
    · rw [Nat.div_eq_of_lt e, decide_eq_false (by omega)]; cases b <;> simp [bit_255, e]
    · rw [show k / 8 = (k - 8) / 8 + 1 by omega, decide_eq_true (by omega)]; cases b <;> simp [bit_255, e]

/-- No byte of word `p` may differ. -/
def Still (h p : Nat) : Prop := ∀ k < 8, h.testBit (8 * p + k) = false

theorem still_of {h s n} (e : loud h s n = false) {j} (hj : j < n) : Still h (s + j) := fun k hk => by
  have z : bits h (8 * s) (8 * n) = 0 := by simpa [loud] using e
  have := congrArg (·.testBit (8 * j + k)) z
  simp only [bits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit, decide_eq_true (show 8 * j + k < 8 * n by omega), Bool.true_and] at this
  rw [← this]; congr 1; omega

theorem join_agree : ∀ {l h : List Nat} {i i' : List Bytes}, h.length = l.length → i.map (·.length) = l → i'.map (·.length) = l → Agree h i i' →
    ∀ k, (joinMasks l h).testBit k = false → i.flatten[k]? = i'.flatten[k]?
  | [], _, [], [], _, _, _, _, _, _ => rfl
  | _ :: l, a :: h, b :: i, b' :: i', e, x, y, g, k, z => by
    simp only [List.map_cons, List.cons.injEq] at x y
    obtain ⟨rfl, x⟩ := x
    simp only [joinMasks, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at z
    rw [List.flatten_cons, List.flatten_cons]
    by_cases c : k < b.length
    · rw [List.getElem?_append_left c, List.getElem?_append_left (y.1 ▸ c)]
      exact g 0 k (by simpa [c] using z.1)
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), y.1]
      exact join_agree (by simpa using e) x y.2 (fun j => g (j + 1)) _ (by simpa [Nat.le_of_not_lt c] using z.2)

/-- The words that may not differ are equal. -/
def Words (h : Nat) (x x' : List W) : Prop := ∀ p, Still h p → x.getD p 0 = x'.getD p 0

theorem words_of {h} {a b : Bytes} (l : a.length = b.length) (e : ∀ k, h.testBit k = false → a[k]? = b[k]?) : Words h (toWords a) (toWords b) := fun p s => by
  simp only [toWords, getD_range, l]
  split
  · congr 2
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · exact e _ (s k ‹_›)
    · rfl
  · rfl

/-- The same for results, byte by byte. -/
def Made (h : Nat) (y y' : List W) : Prop := ∀ k, h.testBit k = false → y.getD (k / 8) 0 = y'.getD (k / 8) 0

theorem cut_agree : ∀ {l : List Nat} {h y y'}, Made h y y' → (cutMask l h).length = l.length ∧ Agree (cutMask l h) (cut l y) (cut l y')
  | [], _, _, _, _ => ⟨rfl, fun _ _ _ => rfl⟩
  | n :: l, h, y, y', e => by
    have r := cut_agree (l := l) (h := h >>> (8 * ((n + 7) / 8))) (y := y.drop ((n + 7) / 8)) (y' := y'.drop ((n + 7) / 8)) fun k z => by
      have := e (8 * ((n + 7) / 8) + k) (by simpa using z)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_add_div (by decide : 0 < 8)] using this
    refine ⟨by simp [cutMask, r.1], fun j k z => ?_⟩
    cases j with
    | succ j => exact r.2 j k z
    | zero =>
      simp only [cutMask, cut, List.getD_cons_zero, Nat.testBit_mod_two_pow, bytesOf, List.getElem?_map] at z ⊢
      by_cases c : k < n
      · simp only [List.getElem?_range c, Option.map_some, Isa.Core.byteOf, e k (by simpa [c] using z)]
      · simp [c]

theorem Made.append {a b : Nat} {u u' v v' : List W} (l : u'.length = u.length) (h : Made a u u') (k : Made b v v') :
    Made (a ||| b <<< (8 * u.length)) (u ++ v) (u' ++ v') := fun j z => by
  simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftLeft] at z
  simp only [List.getD_eq_getElem?_getD]
  by_cases c : j / 8 < u.length
  · rw [List.getElem?_append_left c, List.getElem?_append_left (l ▸ c)]
    simpa only [List.getD_eq_getElem?_getD] using h j z.1
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l, show j / 8 - u.length = (j - 8 * u.length) / 8 by omega]
    simpa only [List.getD_eq_getElem?_getD] using k _ (by simpa [show 8 * u.length ≤ j by omega] using z.2)

theorem Made.words {α : Type} {l : List α} {f : α → Bool} {g g' : α → W} (h : ∀ a ∈ l, f a = false → g a = g' a) :
    Made (wordsMask (l.map f)) (l.map g) (l.map g') := fun k z => by
  simp only [bit_words, List.getD_eq_getElem?_getD, List.getElem?_map] at z ⊢
  cases e : l[k / 8]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? e) (by simpa [e] using z)

theorem Made.slots {len : Nat} {g g' : Nat → Nat → W} : ∀ {l : List (Nat × Bool)}, (∀ x ∈ l, x.2 = false → ∀ w, g x.1 w = g' x.1 w) →
    Made (l.foldr (fun x a => (bif x.2 then ones (8 * len) else 0) ||| a <<< (8 * len)) 0)
      (l.flatMap fun x => (List.range len).map (g x.1)) (l.flatMap fun x => (List.range len).map (g' x.1))
  | [], _ => fun _ _ => rfl
  | x :: l, h => by
    have := Made.append (a := bif x.2 then ones (8 * len) else 0) (u := (List.range len).map (g x.1)) (u' := (List.range len).map (g' x.1)) (by simp)
      (fun k z => by
        simp only [getD_range]
        split
        · cases e : x.2
          · exact h x (List.mem_cons_self ..) e _
          · simp [e, bit_ones] at z; omega
        · rfl) (slots (len := len) fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [List.length_map, List.length_range, List.foldr, List.flatMap_cons] using this

/-! ## The pool -/

variable [π : Perm] {h : Nat} {x x' : List W}

theorem after_same (w : Words h x x') {q : Pool} {r count j} (e : slotLoud q r count h j = false) :
    ∀ b ≤ count, q.after r count x j b = q.after r count x' j b
  | 0, _ => by
    simp only [slotLoud, Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at e
    refine List.map_congr_left fun i hi => w _ fun k hk => ?_
    have := congrArg (·.testBit (8 * q.place i j + k)) e.1
    simp only [Nat.testBit_and, bit_places, Nat.zero_testBit, show (8 * q.place i j + k) / 8 = q.place i j by omega] at this
    rwa [decide_eq_true (show _ ∈ q.places j from List.mem_map_of_mem hi), Bool.and_true] at this
  | b + 1, le => by
    rw [Pool.after, Pool.after, after_same w e b (by omega)]
    congr 2
    split
    · refine List.map_congr_left fun t ht => w _ ?_
      simp only [slotLoud, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at e
      have z := e.2.resolve_left (by simpa [Nat.blt_eq] using ‹j < 2›)
      have : r * b + t < r * count := by
        have := List.mem_range.1 ht
        have := Nat.mul_le_mul_left r le
        rw [Nat.mul_succ] at this; omega
      simpa only [Nat.mul_add, Nat.add_assoc] using still_of z this
    · rfl

omit π in
theorem bit_cleared (q : Pool) (k : Nat) : ∀ l : List (Nat × Bool), (∀ y ∈ l, k / 8 ∉ q.places y.1) →
    (l.foldr (fun x a => without a (placesMask (q.places x.1))) h).testBit k = h.testBit k
  | [], _ => rfl
  | y :: l, e => by
    rw [List.foldr, bit_without, bit_places, decide_eq_false (e y (List.mem_cons_self ..)), bit_cleared q k l fun z hz => e z (List.mem_cons_of_mem _ hz)]
    simp

omit π in
theorem bit_set (q : Pool) (k a : Nat) : ∀ l : List (Nat × Bool),
    (l.foldr (fun x a => bif x.2 then placesMask (q.places x.1) ||| a else a) a).testBit k = false →
    a.testBit k = false ∧ ∀ y ∈ l, k / 8 ∈ q.places y.1 → y.2 = false
  | [], e => ⟨e, nofun⟩
  | (j, false) :: l, e => let r := bit_set q k a l e; ⟨r.1, fun y hy => (List.mem_cons.1 hy).elim (fun c _ => c ▸ rfl) (r.2 y)⟩
  | (j, true) :: l, e => by
    simp only [List.foldr, Bool.cond_true, Nat.testBit_or, Bool.or_eq_false_iff, bit_places, decide_eq_false_iff_not] at e
    have r := bit_set q k a l e.2
    exact ⟨r.1, fun y hy => (List.mem_cons.1 hy).elim (fun c m => (e.1 (c ▸ m :)).elim) (r.2 y)⟩

theorem pool_made (w : Words h x x') {q : Pool} {r n count places len} {b t : Nat → Nat} (hb : ∀ i, b i ≤ count) :
    Made (poolFlow q r n count places len h)
      (q.final r n count x places ++ (List.range n).flatMap fun j => (List.range len).map fun i => (q.after r count x j (b i)).getD (t i) 0)
      (q.final r n count x' places ++ (List.range n).flatMap fun j => (List.range len).map fun i => (q.after r count x' j (b i)).getD (t i) 0) := by
  have s := Made.slots (len := len) (g := fun j i => (q.after r count x j (b i)).getD (t i) 0) (g' := fun j i => (q.after r count x' j (b i)).getD (t i) 0)
    (l := (List.range n).map fun j => (j, slotLoud q r count h j)) fun y hy e i => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp only [after_same w e _ (hb i)]
  simp only [List.flatMap_map] at s
  have l : (q.final r n count x places).length = places.length := by simp [Pool.final]
  rw [poolFlow, ← l]
  refine Made.append (by simp [Pool.final]) (Made.words fun p _ e => ?_) s
  have z := fun k hk => bit_set q _ _ _ (still_of e (by decide : 0 < 1) k hk)
  simp only [Nat.add_zero] at z
  split
  · rename_i j i f
    have m := List.mem_of_find?_eq_some f
    have v := List.find?_some f
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at m
    obtain ⟨_, hj, _, hi, rfl, rfl⟩ := m
    rw [after_same w ((z 0 (by decide)).2 _ (List.mem_map_of_mem hj) ?_) _ (Nat.le_refl _)]
    rw [show (8 * p + 0) / 8 = p by omega, ← eq_of_beq v]; exact List.mem_map_of_mem hi
  · rename_i f
    refine w p fun k hk => ?_
    rw [← bit_cleared q, (z k hk).1]
    intro y hy m
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, c⟩ := List.mem_map.1 m
    exact List.find?_eq_none.1 f (j, i) (List.mem_flatMap.2 ⟨j, hj, List.mem_map_of_mem hi⟩) (by simp [c]; omega)

omit π in
theorem seed_made (w : Words h x x') {u a rate mask} : Made (seedFlow u a mask h) (seedResult u a rate mask x) (seedResult u a rate mask x') :=
  Made.words fun p _ e => by
    have one {s} (z : loud h s 1 = false) : x.getD s 0 = x'.getD s 0 := w s (still_of z (by decide : 0 < 1))
    cases c : mask.testBit (p % u) <;> simp only [c, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ite_true, ite_false] at e ⊢
    · exact one e
    simp only [seeded]
    congr 1
    split
    · exact one (by simpa [*] using e)
    · split
      · exact one (by simpa [*] using e)
      · rfl

theorem common_ok (c : Common) (s : Nat) {g : Sig} (hg : (c.meaning s).sig = g) : (commonFlow c g).Ok (c.meaning s) := by
  subst hg
  intro h known o i i' u u' e0 lh li li' ag kn p p' lu lu'
  obtain ⟨M, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  clear e0
  have w := words_of (by simp only [List.length_flatten, li, li']) (join_agree lh li li' ag)
  cases c with
  | memcmp | spoil => cases e
  | run q n lost count step | skip q n _ _ count step =>
    obtain ⟨_, rfl, rfl⟩ := p
    obtain ⟨_, rfl, rfl⟩ := p'
    cases z : Nat.blt 0 count <;> simp only [z, Bool.cond_true, Bool.cond_false, reduceCtorEq] at e
    cases e
    have : 0 < count := by simpa using z
    exact cut_agree (pool_made w (b := fun w => min (8 * w / step) (count - 1) + 1) fun _ => by omega)
  | chain q n lost count =>
    obtain ⟨_, rfl, rfl⟩ := p
    obtain ⟨_, rfl, rfl⟩ := p'
    cases e
    exact cut_agree (pool_made w (b := fun _ => count) (t := id) fun _ => Nat.le_refl _)
  | one a64 r count =>
    obtain ⟨_, rfl, rfl⟩ := p
    obtain ⟨_, rfl, rfl⟩ := p'
    cases e
    exact cut_agree (by simpa [oneResult] using pool_made w (q := lone a64) (r := r) (n := 1) (places := List.range 25) (len := 0) (b := fun _ => count) (t := id) fun _ => Nat.le_refl _)
  | seed a b =>
    obtain ⟨y, p, rfl⟩ := p
    obtain ⟨y', p', rfl⟩ := p'
    obtain ⟨v, kv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rate, f, e⟩ := Option.bind_eq_some_iff.1 e
    cases z : Nat.blt (v % 256) (2 ^ a) && Nat.beq (h.getD 1 0) 0 <;> simp only [z, Bool.cond_true, Bool.cond_false, reduceCtorEq] at e
    cases e
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at z
    have val := (kn 1 v (by
      rw [List.getD_eq_getElem?_getD] at kv
      cases c : known[1]? <;> simp_all)).2
    have same : i'.getD 1 [] = i.getD 1 [] := List.ext_getElem? fun k => (ag 1 k (by rw [z.2]; exact Nat.zero_testBit k)).symm
    have at' (i : List Bytes) (l : i.map (·.length) = (seedSig a b).inSizes) (val : little (i.getD 1 []) = v) :
        (toWords i.flatten).getD (25 * a) 0 = maskWord rate (v % 256) := by
      simp only [seedSig, Sig.inSizes, Param.both, Param.input, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at l
      obtain ⟨s, _, rfl, ls, l⟩ := List.map_eq_cons_iff.1 l
      obtain ⟨t, r, rfl, lt, l⟩ := List.map_eq_cons_iff.1 l
      simp only [toWords, getD_range, List.flatten_cons, List.length_append]
      rw [ite_eq_left (by omega), List.drop_left' (by omega), List.take_left' lt, show little t = v from val]
      have q : (maskWord rate (v % 256)).toNat = v := Nat.eq_of_beq_eq_true (List.find?_some (p := fun rate => Nat.beq (maskWord rate (v % 256)).toNat v) f)
      exact (congrArg (BitVec.ofNat 64) q.symm).trans (BitVec.ofNat_toNat ..)
    rw [p rate (List.mem_of_find?_eq_some f) _ z.1 (at' i li val), p' rate (List.mem_of_find?_eq_some f) _ z.1 (at' i' li' (same ▸ val))]
    exact cut_agree (seed_made w)
  | wipe a n =>
    cases e
    cases (p : u = _)
    cases (p' : u' = _)
    exact ⟨(cut_agree (y := []) (y' := []) fun _ _ => rfl).1, fun _ _ _ => rfl⟩

/-! ## Results that follow those of another contract -/

omit π in
theorem tail_ok {g : Sig} {μ : Meaning} {more} (so : μ.sig.outSizes = g.outSizes ++ more)
    (k : ∀ i i' o o', i.drop g.inSizes.length = i'.drop g.inSizes.length → μ.post i o → μ.post i' o' →
      o.drop g.outSizes.length = o'.drop g.outSizes.length) : (tailFlow g more).Ok μ := by
  intro h known o i i' u u' e lh li li' ag _ p p' lu lu'
  cases e
  refine ⟨by simp [so], fun j t z => ?_⟩
  have len (u : List Bytes) (l : u.map (·.length) = μ.sig.outSizes) : (u.getD j []).length = μ.sig.outSizes.getD j 0 := by
    rw [← l]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases u[j]? <;> rfl
  by_cases c : μ.sig.outSizes.getD j 0 ≤ t
  · rw [List.getElem?_eq_none (len u lu ▸ c), List.getElem?_eq_none (len u' lu' ▸ c)]
  rw [so] at c
  simp only [List.getD_eq_getElem?_getD] at z c ⊢
  by_cases d : j < g.outSizes.length
  · rw [List.getElem?_append_left (by simpa using d)] at z c
    simp [d, bit_ones] at z c; omega
  rw [List.getElem?_append_right (by simpa using d)] at z c
  cases q : (h.drop g.inSizes.length).all (Nat.beq · 0)
  · simp only [q, List.length_map, List.getElem?_map, Bool.cond_false] at z
    cases r : more[j - g.outSizes.length]? <;> simp [r, bit_ones] at z c; omega
  have : i.drop g.inSizes.length = i'.drop g.inSizes.length := List.ext_getElem? fun n => by
    have l : i.length = i'.length := by simpa using congrArg List.length (li.trans li'.symm)
    have b : i.getD (g.inSizes.length + n) [] = i'.getD (g.inSizes.length + n) [] := List.ext_getElem? fun t => ag _ t (by
      rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop]
      cases r : (h.drop g.inSizes.length)[n]? with
      | none => simp
      | some v => simp [Nat.eq_of_beq_eq_true (List.all_eq_true.1 q v (List.mem_of_getElem? r))])
    simp only [List.getElem?_drop]
    by_cases c : g.inSizes.length + n < i.length
    · simpa [c, l ▸ c] using b
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have := congrArg (·[j - g.outSizes.length]?) (k _ _ _ _ this p p')
  simp only [List.getElem?_drop, show g.outSizes.length + (j - g.outSizes.length) = j by omega] at this
  rw [this]

theorem riding_ok (μ : Meaning) (st : μ.sig.status = false) (r r' : Nat) : (tailFlow μ.sig [200]).Ok (Meaning.riding μ r r') :=
  tail_ok (by simp only [Meaning.riding, Sig.outSizes, st]; split <;> simp [Param.input]) fun i i' _ _ e p p' => by
      have a := congrArg (·[0]?) e
      have b := congrArg (·[1]?) e
      simp only [List.getElem?_drop, Nat.add_zero] at a b
      rw [p.2, p'.2]; simp only [List.getD_eq_getElem?_getD, a, b]

theorem carrying_ok (μ : Meaning) (st : μ.sig.status = false) : (tailFlow μ.sig [200, 168]).Ok (Dsa.carrying μ) :=
  tail_ok (by simp [Dsa.carrying, Sig.outSizes, st, Param.both, Param.input, Param.output]) fun i i' _ _ e p p' => by
      have a := congrArg (·[0]?) e
      have b := congrArg (·[1]?) e
      simp only [List.getElem?_drop, Nat.add_zero] at a b
      rw [p.2, p'.2]; simp only [List.getElem!_eq_getElem?_getD, a, b]

omit π in
theorem noFlow_ok (μ : Meaning) : noFlow.Ok μ := fun _ _ _ _ _ _ _ e => nomatch e

end PQ.Left
