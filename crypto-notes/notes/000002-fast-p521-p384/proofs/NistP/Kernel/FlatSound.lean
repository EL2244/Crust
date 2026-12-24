import NistP.Kernel.Flat
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import Isa.Kernel.Meanings
/-! # The checker on tables follows the checker of `Strict` -/
namespace NistP.Kernel.Flat
open Isa.Kernel
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

section
variable {α : Type} {f : Nat → α} {n : Nat}

def arr (f : Nat → α) (n : Nat) : Array α := Array.ofFn (n := n) fun i => f i

@[simp] theorem size_arr : (arr f n).size = n := Array.size_ofFn

theorem getElem_arr {i : Nat} (h : i < (arr f n).size) : (arr f n)[i] = f i := Array.getElem_ofFn ..

theorem getD_arr (i : Nat) (e : α) : (arr f n).getD i e = bif Nat.blt i n then f i else e := by
  unfold Array.getD
  by_cases h : i < n
  · rw [dif_pos (by simpa using h), show Nat.blt i n = true from Nat.blt_eq.mpr h]; exact getElem_arr _
  · rw [dif_neg (by simpa using h), show Nat.blt i n = false from Bool.eq_false_iff.2 fun c => h (Nat.blt_eq.mp c)]; rfl

theorem set_arr (i : Nat) (v : α) : (arr f n).set! i v = arr (fun j => if j = i then v else f j) n := by
  refine Array.ext (by simp) fun j h1 h2 => ?_
  have hj : j < (arr f n).size := by simpa using h2
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hj, getElem_arr]
  by_cases c : i = j <;> simp [c, eq_comm]

theorem modify_arr (i : Nat) (k : α → α) : (arr f n).modify i k = arr (fun j => if j = i then k (f j) else f j) n := by
  refine Array.ext (by simp) fun j h1 h2 => ?_
  simp only [Array.getElem_modify, getElem_arr]
  by_cases c : i = j <;> simp [c, eq_comm]

/-- A change of each entry in a range. -/
theorem range_arr {step : Array α → Nat → Array α} {k : Nat → α → α} {o : Nat}
    (h : ∀ f j, step (arr f n) j = arr (fun x => if x = o + j then k j (f x) else f x) n) :
    ∀ size, (List.range size).foldl step (arr f n) = arr (fun x => if o ≤ x ∧ x < o + size then k (x - o) (f x) else f x) n
  | 0 => by simp only [List.range_zero, List.foldl_nil]; congr 1; funext x; rw [if_neg (by omega)]
  | s + 1 => by
    rw [List.range_succ, List.foldl_append, range_arr h s, List.foldl_cons, List.foldl_nil, h]
    congr 1; funext x
    by_cases c : x = o + s
    · subst c; rw [if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg c]; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem all_arr {P : α → Bool} (h : ∀ i < n, P (f i) = true) : (arr f n).all P = true := by
  rw [Array.all_eq_true]
  intro i hi
  rw [getElem_arr]; exact h i (by simpa using hi)
end

attribute [irreducible] arr

theorem force_eq {α : Type} (a : Nat) (k : Nat → α) : force a k = k a := by
  rw [force, show Nat.add 1 a = Nat.succ a from Nat.add_comm 1 a]

theorem bit_eq (m l : Nat) : bit m l = m.testBit l := by
  rw [bit, Nat.testBit, Nat.and_comm 1, Bool.eq_iff_iff, Nat.beq_eq, bne_iff_ne]
  change (m >>> l) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod]; omega

theorem bit_one (l j : Nat) : (one l).testBit j = decide (j = l) := by
  change (1 <<< l).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]

theorem bit_span (o n j : Nat) : (span o n).testBit j = decide (o ≤ j ∧ j < o + n) := by
  change ((1 <<< n - 1) <<< o).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]; simp; omega

theorem bit_or (a b j : Nat) : (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) := Nat.testBit_or ..

theorem bit_clear (a b j : Nat) : (clear a b).testBit j = (a.testBit j && !b.testBit j) := by
  change (a ^^^ (a &&& b)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit j <;> cases b.testBit j <;> rfl

theorem above {m o : Nat} (h : Nat.beq (Nat.shiftRight m o) 0 = true) (n : Nat) : Nat.land m (span o n) = 0 := Nat.eq_of_testBit_eq fun j => by
  rw [show Nat.land m (span o n) = m &&& span o n from rfl, Nat.testBit_and, bit_span, Nat.zero_testBit]
  by_cases c : o ≤ j
  · have := congrArg (·.testBit (j - o)) (Nat.eq_of_beq_eq_true h)
    simp only [show Nat.shiftRight m o = m >>> o from rfl, Nat.testBit_shiftRight, Nat.add_sub_cancel' c, Nat.zero_testBit] at this
    simp [this]
  · simp [c]
theorem free_eq (m o n : Nat) : free m o n = Nat.beq (Nat.land m (span o n)) 0 := by
  unfold free; cases h : Nat.beq (Nat.shiftRight m o) 0; rfl; rw [above h]; rfl
theorem wipe_eq (m o n : Nat) : wipe m o n = clear m (span o n) := by
  unfold wipe clear; cases h : Nat.beq (Nat.shiftRight m o) 0; rfl; rw [above h]; exact (Nat.xor_zero m).symm

theorem apart {a b : Nat} (h : Nat.beq (Nat.land a b) 0 = true) (j : Nat) : (a.testBit j && b.testBit j) = false := by
  rw [← Nat.testBit_and, show a &&& b = 0 from Nat.eq_of_beq_eq_true h, Nat.zero_testBit]

theorem Regs.get_set (R : Regs) (l : Nat) (v : V) : (R.set l v).get = fun j => if j = l then v else R.get j := by
  funext j
  have z : isZero v = true → V.c 0 = v := by
    cases v with
    | c w => exact fun h => congrArg V.c (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h).symm)
    | _ => nofun
  have k : v ≠ .same → R.set l v = bif isZero v then ⟨Nat.lor R.busy (one l), Nat.lor R.zero (one l), R.t⟩
      else ⟨Nat.lor R.busy (one l), clear R.zero (one l), R.t.set l v⟩ := by
    cases v <;> intro h <;> first | exact absurd rfl h | simp only [Regs.set, force_eq]
  by_cases s : v = .same
  · subst s; by_cases h : j = l <;> simp only [Regs.set, Regs.get, force_eq, bit_eq, bit_clear, bit_one] <;> simp [h]
  · rw [k s]
    cases e : isZero v <;> by_cases h : j = l <;> simp only [Regs.get, cond_true, cond_false, bit_eq, bit_or, bit_clear, bit_one] <;> simp [h]
    exact z e

theorem Stack.get_set (K : Stack) (o : Nat) (c : Strict.Cell) : (K.set o c).get = fun j => if j = o then c else K.get j := by
  funext j
  by_cases h : j = o <;> cases c <;> simp only [Stack.set, Stack.get, force_eq, bit_eq, bit_or, bit_clear, bit_one] <;> simp [h, stored]

theorem stored_ne (c : Option Strict.Cell) : stored c ≠ .junk := by
  rcases c with _ | c
  · nofun
  · cases c <;> nofun

abbrev regsOf (R : Regs) : Array V := arr R.get Loc.count

theorem set_regs (R : Regs) (l : Nat) (v : V) : (regsOf R).set! l v = regsOf (R.set l v) := by rw [regsOf, set_arr, regsOf, Regs.get_set]

def marksOf (l : List Mark) : Array (Array Nat) := (l.map fun k => arr k.get k.size).toArray

theorem zero_eq (l : List Mark) (i o size : Nat) : allZero (marksOf l) i o size = zeroT l i o size := by
  rw [Bool.eq_iff_iff]
  simp only [allZero, zeroT, marksOf, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true, Nat.beq_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases l[i]? with
  | none => exact ⟨fun h => .inl (Nat.eq_zero_of_not_pos fun c => by simpa using h 0 c), fun h j hj => by simp at h; omega⟩
  | some k =>
    have e (j) : ((arr k.get k.size)[j]?).getD 1 = 0 ↔ j < k.size ∧ k.set.testBit j = false := by
      rw [← Array.getD_eq_getD_getElem?, getD_arr, Mark.get, bit_eq]
      by_cases c : j < k.size
      · rw [show Nat.blt j k.size = true from Nat.blt_eq.mpr c]; cases k.set.testBit j <;> simp [c]
      · rw [show Nat.blt j k.size = false from Bool.eq_false_iff.2 fun d => c (Nat.blt_eq.mp d)]; simp [c]
    simp only [Option.map_some, Option.getD_some, e, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨fun h => (Nat.eq_zero_or_pos size).imp_right fun c => ⟨by have := (h (size - 1) (by omega)).1; omega, Nat.beq_eq ▸ Nat.eq_of_testBit_eq fun j => ?_⟩, fun h j hj => ?_⟩
    · rw [show Nat.land k.set (span o size) = k.set &&& span o size from rfl, Nat.testBit_and, bit_span, Nat.zero_testBit]
      by_cases d : o ≤ j ∧ j < o + size
      · have := (h (j - o) (by omega)).2
        rw [Nat.add_sub_cancel' d.1] at this; simp [this]
      · simp [d]
    · obtain h | h := h
      · omega
      · have := apart h.2 (o + j)
        rw [bit_span, decide_eq_true (by omega), Bool.and_true] at this
        exact ⟨by omega, this⟩

theorem mark_eq (l : List Mark) (i o size w : Nat) : markAll (marksOf l) i o size (w + 1) = marksOf (markT l i o size w) := by
  refine Array.ext_getElem? fun j => ?_
  simp only [markAll, marksOf, markT, Array.getElem?_modify, List.getElem?_toArray, List.getElem?_map, List.getElem?_modify, force_eq]
  cases l[j]? with
  | none => simp
  | some k =>
    by_cases c : i = j <;> simp only [c, if_true, if_false, Option.map_some, Option.map_eq_map]
    rw [range_arr (k := fun _ _ => w + 1) fun _ _ => set_arr ..]
    congr 2; funext x
    simp only [Mark.get, bit_eq, bit_or, bit_span, List.find?_cons]
    by_cases d : o ≤ x ∧ x < o + size <;> simp [d]

def T.st (S : T) (n : Nat) : Strict.St :=
  { S with regs := regsOf S.regs, stk := arr S.stk.get n, marks := marksOf S.marks }

variable {p : Program} {g : Sig} {m r : Nat}

theorem reg_eq (t : Regs) (l : Loc) : Strict.getReg (regsOf t) l = reg t l := getD_arr l V.same

theorem src_eq (t : Regs) (ld : Array V) (s : Src) : srcV (regsOf t) ld s = srcT t ld s := by
  cases s <;> simp only [srcV, srcT, reg_eq]

theorem opV_light : opV (Cfg.of p g m r) = opV (light p.data g m r) := rfl

theorem andExtF_eq : andExtF = Sym.andExt := by
  funext o a b
  unfold andExtF
  split
  · split
    · rfl
    · rename_i h; unfold Sym.andExt; split
      · exact absurd rfl (h _ _ _ _)
      · rfl
  · rename_i h; unfold Sym.andExt; split
    · exact absurd rfl (h _)
    · rfl

theorem muxF_eq : muxF = muxConst := by
  funext o v; cases v <;> simp [muxF, muxConst, V.const?]

theorem killed_eq (o : Op) (w : W) (c : V) :
    killed o w c = if (o = .and ∨ o = .mul) ∧ w = 0 then .c 0 else if c.isJunk then .junk else .same := by
  have z : Nat.beq w.toNat 0 = decide (w = 0) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]; exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => h ▸ rfl⟩
  rw [killed, z, Bool.cond_eq_ite, Bool.cond_eq_ite]
  exact ite_congr (propext (by rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, and_comm])) (fun _ => rfl) fun _ => rfl

theorem opV_same (C : Strict.Cfg) (o : Op) (b c : V) : opV C o .same b c = if (o = .and ∨ o = .mul) ∧ (V.same = .c 0 ∨ b = .c 0) then .c 0
    else if V.same.isJunk || b.isJunk || c.isJunk then .junk else .same := by
  have n : Strict.ptrOp C o .same b c = none := by unfold Strict.ptrOp; split <;> first | rfl | contradiction
  simp only [opV, n]

theorem opV_const (C : Strict.Cfg) (o : Op) (w : W) (c : V) : opV C o (.c w) .same c = if (o = .and ∨ o = .mul) ∧ (V.c w = .c 0 ∨ V.same = .c 0) then .c 0
    else if (V.c w).isJunk || V.same.isJunk || c.isJunk then .junk else .same := by
  have n : Strict.ptrOp C o (.c w) .same c = none := by unfold Strict.ptrOp; split <;> first | rfl | contradiction
  simp only [opV, n]

attribute [local irreducible] opV killed in
theorem opF_at (C : Strict.Cfg) (o : Op) (z : V) : ∀ a b, opF C o a b z = opV C o a b z
  | .same, .c w => (killed_eq o w z).trans (by rw [opV_same]; cases z <;> simp [V.isJunk])
  | .same, .junk => by rw [opV_same]; simp [V.isJunk]; rfl
  | .same, .same => (Bool.cond_eq_ite ..).trans (by rw [opV_same]; cases z <;> simp [V.isJunk])
  | .same, .p _ _ => (Bool.cond_eq_ite ..).trans (by rw [opV_same]; cases z <;> simp [V.isJunk])
  | .c w, .same => (killed_eq o w z).trans (by rw [opV_const]; cases z <;> simp [V.isJunk])
  | .c _, .c _ | .c _, .p _ _ | .c _, .junk | .p _ _, _ | .junk, _ => rfl

theorem opF_eq : opF = opV := by funext C o a b z; exact opF_at C o z a b

theorem eval_eq (i : Nat) (t : Regs) (ld : Array V) :
    ∀ e, evalV (Cfg.of p g m r) i (regsOf t) ld e = evalT (light p.data g m r) i t ld e
  | .src s => src_eq ..
  | .sym _ => rfl
  | .next => rfl
  | .op o a b c => by simp only [evalV, evalT, andExtF_eq, muxF_eq, opF_eq, Bool.and_comm (Sym.sameE a b), src_eq, opV_light, eval_eq i t ld a, eval_eq i t ld b, eval_eq i t ld c]; rfl
  | .sel x alts => by simp only [evalV, evalT, src_eq, eval_eq i t ld x]; rfl

theorem eval_fun (i : Nat) (t : Regs) (ld : Array V) : evalV (Cfg.of p g m r) i (regsOf t) ld = evalT (light p.data g m r) i t ld :=
  funext (eval_eq i t ld)

theorem cells_eq (t : Stack) (n : Nat) : ∀ k o, cellsAt (arr t.get n) o k = cellsT t n o k
  | 0, _ => rfl
  | k + 1, o => by simp only [cellsAt, cellsT, getD_arr, cells_eq t n k]

theorem cells_same {t : Stack} {n : Nat} : ∀ k o, (∀ j, o ≤ j → j < o + k → j < n ∧ t.busy.testBit j = false) →
    cellsT t n o k = List.replicate k .same
  | 0, _, _ => rfl
  | k + 1, o, h => by
    have ⟨a, b⟩ := h o (Nat.le_refl _) (by omega)
    rw [cellsT, cells_same k (o + 1) fun j c d => h j (by omega) (by omega), show Nat.blt o n = true from Nat.blt_eq.mpr a]
    simp only [Stack.get, bit_eq, b, cond_true, cond_false, List.replicate_succ]

theorem word_same : ∀ k, wordOf (List.replicate (k + 1) .same) = .same := fun k => by
  simp [List.replicate_succ, wordOf, wordBytes, bytesNat, Strict.Cell.firm]

theorem word_cells (v : V) : wordOf ([0, 1, 2, 3, 4, 5, 6, 7].map fun j => stored (some (cellOf v j))) = solid v := by
  cases v with
  | c w =>
    have := w.isLt
    simp only [List.map, cellOf, stored, wordOf, wordBytes, bytesNat, Option.map_some, solid, byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, List.getD_cons_zero, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow]
    omega
  | p b o => simp [cellOf, stored, wordOf, isWord, solid, List.range_succ]
  | same => rfl
  | junk => rfl

theorem cells_whole {t : Stack} {n o : Nat} (a : o % 8 = 0) (b : o + 8 ≤ n)
    (c : (Nat.shiftRight (clear (Nat.land t.busy t.whole) (Nat.lor t.junk t.stale)) o) % 256 = 255) :
    cellsT t n o 8 = [0, 1, 2, 3, 4, 5, 6, 7].map fun j => stored (some (cellOf ((t.w.get (o / 8)).getD .same) j)) := by
  have k : ∀ j < 8, (bif Nat.blt (o + j) n then t.get (o + j) else .junk) = stored (some (cellOf ((t.w.get (o / 8)).getD .same) j)) := fun j hj => by
    have e := congrArg (·.testBit j) c
    have f : Nat.testBit 255 j = true := (Nat.testBit_two_pow_sub_one 8 j).trans (decide_eq_true hj)
    have q : ∀ x : Nat, (Nat.shiftRight x o % 256).testBit j = x.testBit (o + j) := fun x =>
      (Nat.testBit_mod_two_pow _ 8 j).trans (by rw [decide_eq_true hj, Bool.true_and]; exact Nat.testBit_shiftRight ..)
    simp only [q, f, bit_clear, bit_or] at e
    rw [show (Nat.land t.busy t.whole).testBit (o + j) = (t.busy.testBit (o + j) && t.whole.testBit (o + j)) from Nat.testBit_and ..] at e
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at e
    rw [show Nat.blt (o + j) n = true from Nat.blt_eq.mpr (by omega)]
    simp only [Stack.get, bit_eq, e.1.1, e.1.2, e.2.1, e.2.2, cond_true, cond_false, show (o + j) / 8 = o / 8 by omega, show (o + j) % 8 = j by omega]
  simp only [cellsT, Nat.add_assoc, Nat.reduceAdd, List.map]
  rw [← k 0 (by omega), ← k 1 (by omega), ← k 2 (by omega), ← k 3 (by omega), ← k 4 (by omega), ← k 5 (by omega), ← k 6 (by omega), ← k 7 (by omega)]
  rfl

theorem load_eq (t : Stack) (n o size : Nat) : loadStk (arr t.get n) o size = loadT t n o size := by
  simp only [loadStk, loadT, cells_eq, free_eq]
  cases h : Nat.beq (Nat.land t.busy (span o size)) 0 && Nat.ble (o + size) n
  · rw [cond_false]
    generalize q : (_ && _ : Bool) = c
    cases c
    · rfl
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at q
      obtain ⟨⟨⟨rfl, a⟩, b⟩, c⟩ := q
      exact congrArg (fun x => #[x]) ((congrArg wordOf (cells_whole a b c)).trans (word_cells _))
  · rw [Bool.and_eq_true, Nat.ble_eq] at h
    rw [cond_true, sames, ← List.toArray_replicate]
    congr 1
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < (size + 7) / 8 := by simpa using h1
    obtain ⟨q, e⟩ : ∃ q, min 8 (size - 8 * k) = q + 1 := ⟨min 8 (size - 8 * k) - 1, by omega⟩
    rw [List.getElem_map, List.getElem_range, List.getElem_replicate, cells_same _ _ fun j a b => ?_, e, word_same]
    have := apart h.1 j
    rw [bit_span, decide_eq_true (show o ≤ j ∧ j < o + size by omega), Bool.and_true] at this
    exact ⟨by omega, this⟩

theorem foldl_arr {α β σ : Type} {n : Nat} {get : σ → Nat → α} {f : Array α → β → Array α} {f' : σ → β → σ}
    (h : ∀ t b, f (arr (get t) n) b = arr (get (f' t b)) n) : ∀ (l : List β) t, l.foldl f (arr (get t) n) = arr (get (l.foldl f' t)) n
  | [], _ => rfl
  | b :: l, t => by rw [List.foldl_cons, List.foldl_cons, h, foldl_arr h l]

theorem store_eq (t : Stack) (n o size : Nat) (ws : List V) :
    storeStk (arr t.get n) o size ws = arr (storeT t o size ws).get n := by
  unfold storeT
  rw [wipe_eq]
  cases h : ws.all isSame && Nat.ble size (8 * ws.length)
  · rw [cond_false]
    generalize q : (_ && _ : Bool) = c
    cases c
    · exact foldl_arr (get := Stack.get) (fun _ _ => by rw [set_arr, Stack.get_set]) ..
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at q
    obtain ⟨⟨rfl, a⟩, b⟩ := q
    rw [storeStk, range_arr (k := fun j _ => cellOf (ws.getD (j / 8) (.c 0)) (j % 8)) fun _ _ => set_arr ..]
    congr 1; funext x
    simp only [cond_true, force_eq, Stack.get, bit_eq, bit_clear, bit_or, bit_span, Trie.get_setList]
    by_cases c : o ≤ x ∧ x < o + 8 * ws.length
    · have l : (x - o) / 8 < ws.length := by omega
      have := b _ (List.getElem_mem l)
      rw [if_pos c, if_pos (show o / 8 ≤ x / 8 ∧ x / 8 < o / 8 + ws.length by omega), show x / 8 - o / 8 = (x - o) / 8 by omega,
        show x % 8 = (x - o) % 8 by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]
      simp only [c, and_self, decide_true, Bool.or_true, Bool.not_true, Bool.and_false, cond_true, cond_false, Option.getD_some]
      revert this; cases ws[(x - o) / 8] <;> simp [V.isJunk, cellOf, stored]
    · rw [if_neg c, if_neg (show ¬ (o / 8 ≤ x / 8 ∧ x / 8 < o / 8 + ws.length) by omega)]; simp [c]
  · rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
    rw [storeStk, range_arr (k := fun j _ => cellOf (ws.getD (j / 8) (.c 0)) (j % 8)) fun _ _ => set_arr ..]
    congr 1; funext x
    simp only [cond_true, force_eq, Stack.get, bit_eq, bit_clear, bit_span]
    by_cases c : o ≤ x ∧ x < o + size
    · have l : (x - o) / 8 < ws.length := by omega
      have := h.1 _ (List.getElem_mem l)
      rw [if_pos c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some]
      revert this; cases ws[(x - o) / 8] <;> simp [isSame, cellOf, c]
    · simp [c]

theorem stale_eq (t : Stack) (n lo hi : Nat) : staleFrom (arr t.get n) lo hi = arr (staleT t lo hi).get n := by
  rw [staleFrom, range_arr (k := fun _ c => if c = .junk then .junk else .stale) fun _ _ => modify_arr .., staleT]
  congr 1; funext x
  cases h : Nat.ble hi lo
  · simp only [cond_false, force_eq, Stack.get, bit_eq, bit_clear, bit_or, bit_span]
    by_cases c : lo ≤ x ∧ x < lo + (hi - lo)
    · cases t.busy.testBit x <;> cases t.junk.testBit x <;> cases t.stale.testBit x <;> simp [c, stored_ne]
    · simp [c]
  · rw [if_neg (by have := Nat.le_of_ble_eq_true h; omega)]; rfl

theorem word_eq (l : List W) (k : Nat) : ((Trie.ofList l).get k).getD 0 = l.getD k 0 := by simp

theorem bytes_eq (d : Data) : ∀ n o, dataBytes d o n = bytesT (Trie.ofList d.words) o n
  | 0, _ => rfl
  | n + 1, o => by simp only [dataBytes, bytesT, byteOf, word_eq, bytes_eq d n]

theorem data_eq (d : Data) (o size : Nat) : loadData d o size = dataT (Trie.ofList d.words) o size := by
  simp only [loadData, dataT, word_eq, bytes_eq]

def accOf (n : Nat) (a : Acc) : AccRes := (a.1, arr a.2.1.get n, marksOf a.2.2.1, a.2.2.2)

theorem access_eq (S : T) (sp : Nat) (i : Instr) (x : Option Access) :
    access (Cfg.of p g m r) (S.st (g.stack + 8)) sp i x =
      (accessT (light p.data g m r) (wordsOf p.data) S sp i x).map (accOf (g.stack + 8)) := by
  cases x with
  | none => rfl
  | some x =>
    have st : ∀ ld, storesV (Cfg.of p g m r) (S.st (g.stack + 8)) x ld = storesT (light p.data g m r) S x ld := fun ld =>
      congrArg (x.store.map ·) (eval_fun ..)
    have e : evalV (Cfg.of p g m r) (S.st (g.stack + 8)).pc (S.st (g.stack + 8)).regs #[] x.addr = _ := eval_eq S.pc S.regs #[] x.addr
    simp only [access, accessT, e]
    generalize evalT _ _ _ _ x.addr = v
    match v with
    | .p .stk o =>
      simp only [accStk, stkT, st]
      rw [apply_ite (Option.map (accOf (g.stack + 8)))]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      simp only [T.st, load_eq, store_eq, Option.map_some, accOf, apply_ite (fun k : Stack => arr k.get (g.stack + 8))]; rfl
    | .p (.dat j) o =>
      simp only [accDat, datT]
      change (match p.data.toArray[j]? with | some d => _ | none => _) = Option.map _ (match p.data.toArray[j]? with | some d => _ | none => _)
      cases hd : p.data.toArray[j]? with
      | none => rfl
      | some d =>
        have : (wordsOf p.data).get j = some (Trie.ofList d.words) := by
          simp only [List.getElem?_toArray] at hd; simp [wordsOf, hd]
        simp only [this, Option.getD_some, data_eq]
        split <;> rfl
    | .p (.arg a) o =>
      simp only [accArg, argT, st]
      change (match g.args[a]? with | some d => _ | none => _) = Option.map _ (match g.args[a]? with | some d => _ | none => _)
      cases g.args[a]? with
      | none => rfl
      | some d => simp only [apply_ite (Option.map (accOf (g.stack + 8))), T.st, zero_eq, mark_eq, show ∀ l i o s, markAll (marksOf l) i o s 1 = _ from fun l i o s => mark_eq l i o s 0]; rfl
    | .p (.code _) _ | .p .ret _ | .c _ | .same | .junk => rfl

theorem sets_eq (i : Nat) (t : Regs) (ld : Array V) : ∀ l out,
    setsV (Cfg.of p g m r) i (regsOf t) ld l (regsOf out) = (setsT (light p.data g m r) i t ld l out).map regsOf
  | [], _ => rfl
  | (l, e) :: rest, out => by
    simp only [setsV, setsT, size_arr, eval_eq, set_regs]
    split
    · exact sets_eq i t ld rest _
    · rfl

theorem undef_eq : ∀ l out, undefV l (regsOf out) = (undefT l out).map regsOf
  | [], _ => rfl
  | l :: rest, out => by
    simp only [undefV, undefT, size_arr, set_regs]
    split
    · exact undef_eq rest _
    · rfl

theorem next_eq (S : T) (n : Nat) (ld : Array V) (i : Instr) (x : Next) :
    nextV (Cfg.of p g m r) (S.st n) ld i x = nextT (light p.data g m r) S ld i x := by
  have e : ∀ y, evalV (Cfg.of p g m r) (S.st n).pc (S.st n).regs ld y = _ := eval_eq S.pc S.regs ld
  cases x <;> simp only [nextV, nextT, e] <;> rfl

def outOf (n : Nat) (o : OutT) : Out := (regsOf o.1, arr o.2.1.get n, marksOf o.2.2.1, o.2.2.2)

theorem core_eq (S : T) (i : Instr) (μ : Micro) (sp : Nat) :
    stepCore (Cfg.of p g m r) (S.st (g.stack + 8)) i μ sp =
      (coreT (light p.data g m r) (wordsOf p.data) S i μ sp).map (outOf (g.stack + 8)) := by
  simp only [stepCore, coreT, access_eq]
  cases accessT (light p.data g m r) (wordsOf p.data) S sp i μ.acc with
  | none => rfl
  | some a =>
    obtain ⟨ld, stk, marks, wrote, low⟩ := a
    have e : ∀ y, evalV (Cfg.of p g m r) (S.st (g.stack + 8)).pc (S.st (g.stack + 8)).regs ld y = _ := eval_eq S.pc S.regs ld
    have s : setsV (Cfg.of p g m r) (S.st (g.stack + 8)).pc (S.st (g.stack + 8)).regs ld μ.sets (S.st (g.stack + 8)).regs = _ :=
      sets_eq S.pc S.regs ld μ.sets S.regs
    simp only [Option.map_some, accOf, e, s, next_eq]
    split
    · rfl
    · cases setsT (light p.data g m r) S.pc S.regs ld μ.sets S.regs with
      | none => rfl
      | some regs =>
        cases nextT (light p.data g m r) S ld i μ.next with
        | none => rfl
        | some x => simp only [Option.map_some, undef_eq, Option.map_map]; rfl

theorem sp_eq (S : T) (n : Nat) : (S.st n).sp = S.sp := by simp only [Strict.St.sp, T.sp, T.st, reg_eq]; rfl

theorem after_eq (S : T) (i : Instr) (μ : Micro) (sp : Nat) (o : OutT) :
    after (Cfg.of p g m r) (S.st (g.stack + 8)) i μ sp (outOf (g.stack + 8) o) =
      (afterT (light p.data g m r) S i μ sp o).map (·.st (g.stack + 8)) := by
  have e : stOf (S.st (g.stack + 8)) i μ (outOf (g.stack + 8) o) = (ofOut S i μ o).st (g.stack + 8) := rfl
  simp only [after, afterT, e, sp_eq]
  cases (ofOut S i μ o).sp with
  | none => rfl
  | some sp' =>
    simp only [apply_ite (Option.map fun x : T => x.st (g.stack + 8)), outOf, stale_eq]; rfl

theorem putAll_eq (m : Nat) : ∀ l a, putAll m l a = l.foldl (fun a e => putBit a e.1 (e.2.1 || e.2.2.any m.testBit)) a
  | [], _ => rfl
  | _ :: r, _ => by rw [putAll, force_eq]; exact putAll_eq m r _

theorem dropAll_eq : ∀ l a, dropAll l a = l.foldl (putBit · · false) a
  | [], _ => rfl
  | _ :: r, _ => by rw [dropAll, force_eq]; exact dropAll_eq r _

theorem byRowT_eq : byRowT = byLoadRow := by
  funext m r; simp only [byRowT, byLoadRow, force_eq, putAll_eq, dropAll_eq]

theorem stepX_sound {isF loads x y} (h : stepX (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF loads x = some y) :
    x.1.done = false ∧ Strict.step (Cfg.of p g m r) (x.1.st (g.stack + 8)) = some (y.1.st (g.stack + 8)) ∧ ∃ i, p.code.toArray[x.1.pc]? = some i ∧
      fenceStep isF x.2.1 i = some y.2.1 ∧ (loads = true → byLoadRow x.2.2 (loadRow isF i) = some y.2.2) := by
  unfold stepX at h
  simp only [force_eq, byRowT_eq] at h
  split at h <;> try cases h
  rename_i i mn μ sp hi hm hs
  rw [Trie.get_meanings, hi] at hm
  have hμ : sem i = some μ := by
    simp only [Option.bind_some, meaning, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨_, e, -, rfl⟩ := hm; exact e
  have hc : p.code.toArray[x.1.pc]? = some i := by simpa using hi
  split at h <;> try cases h
  rename_i hd
  split at h <;> cases h
  rename_i S f k h1 h2 h3
  refine ⟨by simpa using (not_or.1 hd).1, ?_, i, hc, ?_, fun hl => ?_⟩
  · have a : (Cfg.of p g m r).code[(x.1.st (g.stack + 8)).pc]? = some i := hc
    have b : (Cfg.of p g m r).sems[(x.1.st (g.stack + 8)).pc]? = some (some μ) := by
      change (p.code.toArray.map sem)[x.1.pc]? = _
      rw [Array.getElem?_map, hc, Option.map_some, hμ]
    simp only [Strict.step, a, b, sp_eq, hs]
    rw [if_neg (by exact hd), core_eq]
    obtain ⟨o, e1, e2⟩ := Option.bind_eq_some_iff.1 h1
    rw [e1, Option.map_some, Option.bind_some, after_eq, e2]; rfl
  · simp only [fenceStep, hμ, Option.any_some]; exact h2
  · subst hl; simp only [loadRow, hμ]; exact h3

/-! ## Steps from the table -/

def Agree (k : Nat) (R R' : Regs) : Prop := ∀ l, k.testBit l = true → reg R l = reg R' l

theorem Agree.left {a b R R'} (h : Agree (Nat.lor a b) R R') : Agree a R R' := fun l e => h l (by rw [bit_or, e]; rfl)
theorem Agree.right {a b R R'} (h : Agree (Nat.lor a b) R R') : Agree b R R' := fun l e => h l (by rw [bit_or, e, Bool.or_true])

theorem src_agree {R R' ld} : ∀ {s}, Agree (srcMask s) R R' → srcT R ld s = srcT R' ld s
  | .loc l, h => h l (by rw [srcMask, bit_one]; simp)
  | .m _, _ => rfl
  | .c _, _ => rfl

theorem srcs_agree {R R' ld} : ∀ {l}, Agree (srcMasks l) R R' → ∀ s ∈ l, srcT R ld s = srcT R' ld s
  | _ :: _, h, _, .head _ => src_agree h.left
  | _ :: _, h, s, .tail _ m => srcs_agree h.right s m

theorem eval_agree {C i R R' ld} : ∀ {e}, Agree (maskE e) R R' → evalT C i R ld e = evalT C i R' ld e
  | .src _, h => src_agree h
  | .sym _, _ => rfl
  | .next, _ => rfl
  | .op o a b c, h => by
    rw [maskE] at h
    split at h
    · rename_i q
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at q
      simp only [evalT, q.1, q.2.1, q.2.2, Bool.and_self, if_true, eval_agree (C := C) (i := i) (ld := ld) h]
    have ha := eval_agree (C := C) (i := i) (ld := ld) h.left
    have hb := eval_agree (C := C) (i := i) (ld := ld) h.right.left
    have hc := eval_agree (C := C) (i := i) (ld := ld) h.right.right
    simp only [evalT, andExtF_eq, ha, hb, hc]
    cases e : Sym.andExt o a b with
    | none => rfl
    | some x =>
      have : srcT R ld x.1 = srcT R' ld x.1 := by
        unfold Sym.andExt at e
        split at e
        · split at e <;> cases e
          rename_i w s y z v _
          have k := h.left
          rw [maskE, if_neg (by simp [Sym.cancels])] at k
          exact src_agree k.left
        · cases e
      simp only [this]
  | .sel x alts, h => by
    have hx := eval_agree (C := C) (i := i) (ld := ld) h.left
    have ha := srcs_agree (ld := ld) h.right
    have : alts.any (fun s => (srcT R ld s).isJunk) = alts.any fun s => (srcT R' ld s).isJunk := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨s, m, e⟩ => ⟨s, m, ha s m ▸ e⟩, fun ⟨s, m, e⟩ => ⟨s, m, (ha s m).symm ▸ e⟩⟩
    simp only [evalT, hx, this]
    split
    · rename_i v _
      rw [List.getD_eq_getElem?_getD]
      cases e : alts[v.toNat]? with
      | none => rfl
      | some s => exact ha s (List.mem_of_getElem? e)
    · rfl

theorem evals_agree {C i R R' ld} : ∀ {l}, Agree (masks l) R R' → ∀ e ∈ l, evalT C i R ld e = evalT C i R' ld e
  | _ :: _, h, _, .head _ => eval_agree h.left
  | _ :: _, h, e, .tail _ m => evals_agree h.right e m

/-- `o` is `o'` at the places `k` and `R` elsewhere. -/
def Over (k : Nat) (o o' R : Regs) : Prop := ∀ x, o.get x = if k.testBit x then o'.get x else R.get x

theorem Over.set {k o o' R} (h : Over k o o' R) (l : Nat) (v : V) : Over (Nat.lor k (one l)) (o.set l v) (o'.set l v) R := fun x => by
  simp only [Regs.get_set, bit_or, bit_one, h x]
  by_cases e : x = l <;> simp [e]

theorem sets_over {C i R R' ld B} : ∀ {l : List (Loc × E)} {k o o' q'}, (∀ e ∈ l, evalT C i R ld e.2 = evalT C i R' ld e.2) → Over k o o' B →
    setsT C i R' ld l o' = some q' → ∃ q, setsT C i R ld l o = some q ∧ Over (maskOf (l.map (·.1)) k) q q' B
  | [], _, o, _, _, _, h, e => by cases e; exact ⟨o, rfl, h⟩
  | (a, x) :: l, _, _, _, _, v, h, e => by
    rw [setsT] at e ⊢
    split at e
    · rename_i c
      rw [if_pos c, v (a, x) (.head _)]
      exact sets_over (fun e m => v e (.tail _ m)) (h.set _ _) e
    · cases e

theorem undef_over {B} : ∀ {l : List Loc} {k o o' q'}, Over k o o' B → undefT l o' = some q' →
    ∃ q, undefT l o = some q ∧ Over (maskOf l k) q q' B
  | [], _, o, _, _, h, e => by cases e; exact ⟨o, rfl, h⟩
  | a :: l, _, _, _, _, h, e => by
    rw [undefT] at e ⊢
    split at e
    · rename_i c; rw [if_pos c]; exact undef_over (h.set _ _) e
    · cases e

theorem bit_maskOf (j : Nat) : ∀ l k, (maskOf l k).testBit j = (k.testBit j || l.contains j)
  | [], _ => by simp [maskOf]
  | a :: l, k => by rw [maskOf, bit_maskOf j l, bit_or, bit_one, List.contains_cons, Bool.or_assoc]; rfl

theorem any_mask (m : Nat) (l : List Loc) : l.any m.testBit = !Nat.beq (Nat.land m (maskOf l 0)) 0 := by
  cases h : Nat.beq (Nat.land m (maskOf l 0)) 0
  · refine Bool.of_not_eq_false fun c => Nat.ne_of_beq_eq_false h (Nat.eq_of_testBit_eq fun j => ?_)
    change (m &&& maskOf l 0).testBit j = _
    rw [Nat.testBit_and, bit_maskOf, Nat.zero_testBit, Bool.false_or]
    cases e : l.contains j
    · exact Bool.and_false _
    · rw [Bool.and_true]; exact Bool.eq_false_iff.2 (List.any_eq_false.1 c j (List.contains_iff_mem.1 e))
  · refine List.any_eq_false.2 fun j hj e => ?_
    have := apart h j
    rw [e, bit_maskOf, List.contains_iff_mem.2 hj] at this; simp at this

theorem put_one (a l : Nat) (v : Bool) : putBit a l v = bif v then Nat.lor a (one l) else clear a (one l) :=
  Nat.eq_of_testBit_eq fun j => by
    rw [testBit_putBit]; cases v <;> by_cases e : j = l <;> simp only [cond_true, cond_false, bit_or, bit_clear, bit_one] <;> simp [e]

theorem groups_eq (m : Nat) : ∀ l a, putGroups m (groups l) a = putAll m l a
  | [], _ => rfl
  | e :: l, a => by
    rw [putAll, force_eq, ← groups_eq m l, put_one, any_mask, groups]
    split
    · rename_i w b k t q
      rw [q]
      split
      · rename_i c
        obtain ⟨rfl, rfl⟩ := c
        simp only [putGroups, force_eq]
        congr 1
        cases e.2.1 || !Nat.beq (Nat.land m (maskOf e.2.2 0)) 0 <;>
          exact Nat.eq_of_testBit_eq fun j => by
            simp only [cond_true, cond_false, bit_or, bit_clear]; cases a.testBit j <;> cases (one e.1).testBit j <;> cases w.testBit j <;> rfl
      · simp only [putGroups, force_eq]
    · rename_i q; rw [q]; simp only [putGroups, force_eq]

theorem drop_eq : ∀ l a k, clear (dropAll l a) k = clear a (maskOf l k)
  | [], _, _ => rfl
  | x :: l, a, k => by
    rw [dropAll, force_eq, drop_eq l, put_one, maskOf]
    exact Nat.eq_of_testBit_eq fun j => by
      simp only [cond_false, bit_or, bit_clear, bit_maskOf]
      cases a.testBit j <;> cases (one x).testBit j <;> cases k.testBit j <;> cases l.contains j <;> rfl

theorem clear_zero (a : Nat) : clear a 0 = a := Nat.eq_of_testBit_eq fun j => by simp [bit_clear]

theorem simple_eq {C i R ld a w e} (h : simple e = some a) (v : place R a = some w) : evalT C i R ld e = .p .stk w := by
  have op (o a b z) (n : o = .add ∨ o = .mul) : evalT C i R ld (.op o a b z) = opV C o (evalT C i R ld a) (evalT C i R ld b) (evalT C i R ld z) := by
    rw [evalT, andExtF_eq, muxF_eq, opF_eq]; rcases n with rfl | rfl <;> simp [Sym.andExt, Sym.cancels, muxConst]
  have loc (l) : evalT C i R ld (.src (.loc l)) = reg R l := rfl
  have con (l) : evalT C i R ld (.src (.c l)) = .c l := rfl
  have pc (u o z) : opV C .add (.p .stk u) (.c o) z = .p .stk (u + o) := by cases z <;> rfl
  have cp (u o z) : opV C .add (.c o) (.p .stk u) z = .p .stk (o + u) := by cases z <;> rfl
  have cc (u o z) : opV C .mul (.c u) (.c o) (.c z) = .c (u * o) := rfl
  unfold simple at h
  unfold place at v
  split at h <;> cases h <;> dsimp only at v <;> split at v <;> try cases v
  all_goals rename_i k
  · simp [loc, k]
  · rw [op _ _ _ _ (.inl rfl), loc, con, k, pc]
  · split at v <;> cases v
    rename_i l
    rw [op _ _ _ _ (.inl rfl), op _ _ _ _ (.inl rfl), loc, loc, con, k, l, pc, cp]; simp
  · split at v <;> cases v
    rename_i l
    rw [op _ _ _ _ (.inl rfl), op _ _ _ _ (.inr rfl), op _ _ _ _ (.inl rfl), loc, loc, con, con, con, k, l, pc, cc, cp]

theorem forceB_eq {α : Type} (b : Bool) (k : Bool → α) : forceB b k = k b := by cases b <;> rfl

theorem mem_sound {C : Strict.Cfg} {D} {S : T} {R sp i mem ld stk low} : ∀ {x : Option Access}, memOf C D S.pc R i x = some (mem, ld) →
    (∀ e ∈ (x.map (·.store)).getD [], evalT C S.pc S.regs ld e = evalT C S.pc R ld e) →
    memL C.g.stack S sp mem = some (stk, low) → accessT C D S sp i x = some (ld, stk, S.marks, S.wrote, low)
  | none, h, _, e => by cases h; cases e; rfl
  | some x, h, v, e => by
    simp only [memOf] at h
    split at h
    case h_2 =>
      split at h <;> try cases h
      rename_i j o a b
      have a : evalT C S.pc S.regs #[] x.addr = evalT C S.pc R #[] x.addr :=
        eval_agree fun l e => by rw [Nat.eq_of_beq_eq_true a, Nat.zero_testBit] at e; cases e
      simp only [accessT, a, b, datT]
      split at h <;> try cases h
      split at h <;> cases h
      rename_i c
      cases e
      rw [if_pos c]
    rename_i ad hs
    cases c : x.store.isEmpty || ((x.store.map (evalT C S.pc R (loadedOf (some x)))).all isSame && Nat.ble x.size (8 * x.store.length)) <;>
      rw [c] at h <;> cases h
    simp only [memL, free_eq, wipe_eq] at e
    split at e <;> try cases e
    rename_i u hu
    rw [force_eq] at e
    generalize q : (_ && _ : Bool) = t at e
    cases t <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true'] at q
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := q
    have b1 : u.toNat + x.size ≤ C.g.stack + 8 := by revert q1; cases x.store.isEmpty <;> simp <;> omega
    have ld : (if x.load then loadT S.stk (C.g.stack + 8) u.toNat x.size else #[]) = loadedOf (some x) := by
      simp only [loadedOf]
      split
      · rename_i hl
        rw [loadT, free_eq, q5.resolve_left (by simp [hl]), Nat.ble_eq_true_of_le b1]; rfl
      · rfl
    simp only [accessT, simple_eq hs hu, stkT, ld]
    rw [if_pos ⟨by revert q1; cases x.store.isEmpty <;> exact id, q2, by unfold redLine; exact q3, fun _ _ => Nat.add_comm 4096 _ ▸ q4⟩]
    congr 3
    · cases hz : x.store.isEmpty
      · have : storesT C S x (loadedOf (some x)) = x.store.map (evalT C S.pc R (loadedOf (some x))) := List.map_congr_left v
        rw [hz, Bool.false_or] at c
        simp only [Bool.false_eq_true, if_false, Bool.not_false, cond_true, storeT, wipe_eq, this, List.length_map, c]
      · rfl
    · congr 2
      by_cases a : 0 < x.size ∧ i.mask = 0
      · by_cases b : u.toNat < C.g.stack
        · rw [if_pos ⟨a.1, a.2, b⟩, decide_eq_true a, Nat.blt_eq.mpr b]; rfl
        · rw [if_neg fun c => b c.2.2, show Nat.blt u.toNat C.g.stack = false from Bool.eq_false_iff.2 fun c => b (Nat.blt_eq.mp c), Bool.and_false]; rfl
      · rw [if_neg fun c => a ⟨c.1, c.2.1⟩, decide_eq_false a]; rfl

theorem get_setAll {f : Nat → V} (j : Nat) : ∀ (l : List Loc) (R : Regs),
    (setAll (l.map fun x => (x, f x)) R).get j = if j ∈ l then f j else R.get j
  | [], _ => by simp [setAll]
  | a :: l, R => by
    rw [List.map_cons, setAll, get_setAll j l, Regs.get_set]
    by_cases e : j = a <;> by_cases m : j ∈ l <;> simp [e, m]

theorem undef_keeps {j} : ∀ {l : List Loc} {o q}, undefT l o = some q → o.busy.testBit j = false → q.busy.testBit j = false
  | [], _, _, e, h => by cases e; exact h
  | a :: l, o, _, e, h => by
    rw [undefT] at e
    split at e
    · exact undef_keeps e (by simp only [Regs.set, force_eq, bit_clear, h, Bool.false_and])
    · cases e

theorem undef_same {j} : ∀ {l : List Loc} {o q}, undefT l o = some q → j ∈ l → q.busy.testBit j = false
  | a :: l, o, _, e, m => by
    rw [undefT] at e
    split at e
    · cases m with
      | head => exact undef_keeps e (by simp only [Regs.set, force_eq, bit_clear, bit_one]; simp)
      | tail _ m => exact undef_same e m
    · cases e

/-- What a step from the table does not test. -/
def Ready (stack sp : Nat) (S : T) : Prop := S.sp = some sp ∧ S.done = false ∧ sp ≤ stack ∧ S.low ≤ sp + 4096

theorem memL_low {stack S sp stk low} : ∀ {mem}, memL stack S sp mem = some (stk, low) → low ≤ S.low
  | none, e => by cases e; exact Nat.le_refl _
  | some a, e => by
    simp only [memL, force_eq] at e
    split at e <;> try cases e
    generalize (_ && _ : Bool) = t at e
    cases t <;> cases e
    generalize (_ && _ : Bool) = t
    cases t
    · exact Nat.le_refl _
    · exact Nat.min_le_left ..

theorem stepL_sound {code : Trie Instr} {ms D C isF loads sp x y i mn μ k l} (hi : code.get x.1.pc = some i) (hm : ms.get x.1.pc = some (mn, μ))
    (hl : lineOf C D (isF i) x.1.pc k i μ = some l) (h : stepL C.g.stack loads sp l x = some y) (rd : Ready C.g.stack sp x.1) :
    (∃ y', stepX code ms D C isF loads x = some y' ∧ y'.1.st (C.g.stack + 8) = y.1.st (C.g.stack + 8) ∧ y'.2 = y.2 ∧ y'.1.sp = some sp) ∧
      y.1.pc = x.1.pc + 1 ∧ y.1.done = false ∧ y.1.low ≤ x.1.low := by
  obtain ⟨S, st, mk⟩ := x
  obtain ⟨hsp, r3, q⟩ : S.sp = some sp ∧ S.done = false ∧ sp ≤ C.g.stack ∧ S.low ≤ sp + 4096 := rd
  simp only [lineOf] at hl
  split at hl <;> try cases hl
  rename_i mem ld h1
  split at hl <;> try cases hl
  rename_i R' h2
  generalize q : (_ && _ : Bool) = t at hl
  cases t <;> cases hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at q
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q
  simp only [stepL] at h
  generalize q' : (_ && _ : Bool) = t at h
  cases t <;> try cases h
  simp only [Bool.and_eq_true, Nat.beq_eq] at q'
  obtain ⟨r1, r2⟩ := q'
  simp only [cond_true] at h
  split at h <;> try cases h
  rename_i stk low f m s1 s2 s3
  simp only [force_eq, forceB_eq] at h
  cases h
  have ag : Agree (readsOf μ) S.regs ⟨k, k, .nil⟩ := fun l e => by
    have a : (S.regs.busy.testBit l && (readsOf μ).testBit l) = k.testBit l := by rw [← Nat.testBit_and]; exact congrArg (·.testBit l) r1
    have b : (S.regs.zero.testBit l && k.testBit l) = k.testBit l := by rw [← Nat.testBit_and]; exact congrArg (·.testBit l) r2
    rw [e, Bool.and_true] at a
    simp only [reg, Regs.get, bit_eq, a]
    revert b
    cases k.testBit l <;> cases S.regs.zero.testBit l <;> simp
  have ev := evals_agree (C := C) (i := S.pc) (ld := ld) ag
  have ac := mem_sound h1 (fun e m => ev e (List.mem_append_right _ (List.mem_append_right _ m))) s1
  obtain ⟨R1, t1, t2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨Q1, u1, o1⟩ := sets_over (R := S.regs) (B := S.regs) (k := 0) (o := S.regs)
    (fun e m => ev e.2 (List.mem_append_left _ (List.mem_map_of_mem m))) (fun x => by simp) t1
  obtain ⟨Q, u2, o2⟩ := undef_over o1 t2
  have lk : (μ.leaks ++ μ.require).any (fun e => (evalT C S.pc S.regs ld e).isJunk) = false := by
    rw [List.any_eq_false] at q4 ⊢
    exact fun e m => ev e (List.mem_append_right _ (List.mem_append_left _ m)) ▸ q4 e m
  have nx : nextT C S ld i μ.next = some (some (S.pc + 1), S.calls) := by
    revert q1; cases μ.next <;> simp only [falls, nextT, if_neg q2] <;> simp
  have sq : ∀ (U : T), U.regs = Q → U.sp = some sp := fun U e => by
    rw [← hsp]; simp only [T.sp, reg, e, o2 _, ← bit_eq, q3]; rfl
  have mark : (bif loads then byRowT mk (rowT (isF i) i μ) else some 0) = some m := by
    rw [← s3]; congr 1
    simp only [byRowT, marksL, any_mask, force_eq, groups_eq]
    rw [← clear_zero (dropAll ..), drop_eq]
    change (if isF i = true then _ else _) = _
    cases isF i <;> cases Nat.beq _ 0 <;> rfl
  refine ⟨⟨({ ofOut S i μ (Q, stk, S.marks, S.wrote, low, some (S.pc + 1), S.calls) with
    stk := staleT stk (redLine sp) (max (redLine sp) (redLine sp)) }, f, m), ?_, ?_, rfl, sq _ rfl⟩, rfl, rfl, memL_low s1⟩
  · simp only [stepX, hi, hm, hsp, coreT, ac, lk, u1, nx, u2, force_eq, mark]
    rw [if_neg (by rw [r3]; simp [pageSize]; omega)]
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.bind_some, afterT]
    rw [sq _ rfl]
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, if_pos q.1, show fenceT (isF i) μ st = some f from s2]
  · have k1 := bit_maskOf
    generalize hw : maskOf μ.undef (maskOf (μ.sets.map (·.1)) 0) = w at o2 ⊢
    have : Q.get = (setAll (((μ.sets.map (·.1)).filter fun l => bit w l && (bit R'.busy l && !bit R'.zero l)).map fun l => (l, R'.get l))
        ⟨Nat.lor (clear S.regs.busy w) (Nat.land (Nat.land R'.busy R'.zero) w), Nat.lor S.regs.zero (Nat.land (Nat.land R'.busy R'.zero) w), S.regs.t⟩).get := by
      funext j
      have n : ∀ a b : Nat, (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := fun _ _ => Nat.testBit_and ..
      rw [o2 j, get_setAll]
      by_cases c : j ∈ (μ.sets.map (·.1)).filter fun l => bit w l && (bit R'.busy l && !bit R'.zero l)
      · have := (List.mem_filter.1 c).2
        rw [Bool.and_eq_true, bit_eq] at this
        rw [if_pos this.1, if_pos c]
      · rw [if_neg c]
        have u : μ.undef.contains j = true → R'.busy.testBit j = false := fun e => undef_same t2 (List.contains_iff_mem.1 e)
        have d : w.testBit j = ((μ.sets.map (·.1)).contains j || μ.undef.contains j) := by rw [← hw, k1, k1, Nat.zero_testBit, Bool.false_or]
        rw [List.mem_filter, ← List.contains_iff_mem] at c
        simp only [bit_eq] at c
        simp only [Regs.get, bit_eq, bit_or, bit_clear, n]
        revert c u d
        cases w.testBit j <;> cases R'.busy.testBit j <;> cases R'.zero.testBit j <;> cases (μ.sets.map (·.1)).contains j <;> cases μ.undef.contains j <;> simp
    simp only [T.st, ofOut, regsOf, this, staleT, Nat.max_self, Nat.ble_eq_true_of_le (Nat.le_refl _), cond_true]
    simp [Bool.and_assoc]

/-- The rows are those of the instructions from `pc` on. -/
def Rows (code : Trie Instr) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) : Nat → List Line → Prop
  | _, [] => True
  | pc, l :: r => (∃ i mn μ k, code.get pc = some i ∧ code.meanings.get pc = some (mn, μ) ∧ lineOf C D (isF i) pc k i μ = some l) ∧
      Rows code D C isF (pc + 1) r

def Good (code : Trie Instr) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (L : Trie (List Line)) : Prop :=
  ∀ pc, Rows code D C isF pc ((L.get pc).getD [])

theorem good_lines {code D C isF} : ∀ (ps : List (Nat × Nat)) (L : Trie (List Line)), Good code D C isF L →
    Good code D C isF (ps.foldl (addLine code code.meanings D C isF) L)
  | [], _, h => h
  | e :: ps, L, h => good_lines ps _ fun pc => by
    unfold addLine
    split
    · rename_i i mn μ a b
      split
      · rename_i k c
        rw [Trie.get_set]
        split
        · rename_i q; subst q; exact ⟨⟨i, mn, μ, e.2, a, b, c⟩, h _⟩
        · exact h pc
      · exact h pc
    · exact h pc

def Fit (code : Trie Instr) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (z : Y) : Prop :=
  Rows code D C isF z.1.1.pc z.2.2 ∧ (z.2.2 ≠ [] → Ready C.g.stack z.2.1 z.1.1)

theorem enter_fit {code D C isF L} (h : Good code D C isF L) (x : X) : (enter L C.g.stack x).1 = x ∧ Fit code D C isF (enter L C.g.stack x) := by
  unfold enter
  split
  · rename_i sp e
    cases c : !x.1.done && Nat.ble sp C.g.stack && Nat.ble x.1.low (sp + 4096)
    · exact ⟨rfl, trivial, fun n => absurd rfl n⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at c
      rw [cond_true, force_eq]
      exact ⟨rfl, h _, fun _ => ⟨e, c.1.1, c.1.2, c.2⟩⟩
  · exact ⟨rfl, trivial, fun n => absurd rfl n⟩

theorem stepF_sound {isF loads L z w} (hL : Good (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF L)
    (hz : Fit (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF z)
    (h : stepF L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF loads z = some w) :
    Fit (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF w ∧ z.1.1.done = false ∧
      Strict.step (Cfg.of p g m r) (z.1.1.st (g.stack + 8)) = some (w.1.1.st (g.stack + 8)) ∧ ∃ i, p.code.toArray[z.1.1.pc]? = some i ∧
      fenceStep isF z.1.2.1 i = some w.1.2.1 ∧ (loads = true → byLoadRow z.1.2.2 (loadRow isF i) = some w.1.2.2) := by
  have slow : (stepX (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF loads z.1).map
      (enter L (light p.data g m r).g.stack) = some w →
      Fit (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF w ∧ z.1.1.done = false ∧
      Strict.step (Cfg.of p g m r) (z.1.1.st (g.stack + 8)) = some (w.1.1.st (g.stack + 8)) ∧ ∃ i, p.code.toArray[z.1.1.pc]? = some i ∧
      fenceStep isF z.1.2.1 i = some w.1.2.1 ∧ (loads = true → byLoadRow z.1.2.2 (loadRow isF i) = some w.1.2.2) := fun h => by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
    have := enter_fit hL y
    refine ⟨this.2, ?_⟩
    rw [this.1]; exact stepX_sound e
  obtain ⟨x, sp, ls⟩ := z
  unfold stepF at h
  split at h
  · rename_i l rest q
    cases q
    split at h
    · rename_i y hs
      cases h
      obtain ⟨⟨i, mn, μ, k, a, b, c⟩, d⟩ := hz.1
      have rd := hz.2 nofun
      obtain ⟨⟨y', e, e1, e2, e3⟩, f1, f2, f3⟩ := stepL_sound a b c hs rd
      have e1 : y'.1.st (g.stack + 8) = y.1.st (g.stack + 8) := e1
      refine ⟨⟨f1 ▸ d, fun _ => ⟨?_, f2, rd.2.2.1, Nat.le_trans f3 rd.2.2.2⟩⟩, ?_⟩
      · rw [← sp_eq _ (g.stack + 8), ← e1, sp_eq]; exact e3
      · rw [← e1, ← e2]; exact stepX_sound e
    · exact slow h
  · exact slow h

theorem iter_sound {isF loads L} (hL : Good (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF L) : ∀ {n fuel x y},
    Fit (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF x →
    iter (stepF L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF loads) n x = some y →
    y.1.1.done = true → n ≤ fuel → ∃ ps, runPcs (Cfg.of p g m r) fuel (x.1.1.st (g.stack + 8)) = some (y.1.1.st (g.stack + 8), ps) ∧
      (ps.filterMap (p.code.toArray[·]?)).foldlM (fenceStep isF) x.1.2.1 = some y.1.2.1 ∧
      (loads = true → ((ps.filterMap (p.code.toArray[·]?)).map (loadRow isF)).foldlM byLoadRow x.1.2.2 = some y.1.2.2) := by
  intro n
  induction n with
  | zero =>
    intro fuel x y _ h hd _
    cases h
    refine ⟨[], ?_, rfl, fun _ => rfl⟩
    cases fuel with
    | zero => rfl
    | succ k => exact if_pos hd
  | succ n ih =>
    intro fuel x y hx h hd hn
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [iter] at h
    cases hz : stepF L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF loads x with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h
      obtain ⟨k, a, b, i, hi, c, d⟩ := stepF_sound hL hx hz
      obtain ⟨ps, e1, e2, e3⟩ := ih k h hd (Nat.le_of_succ_le_succ hn)
      refine ⟨x.1.1.pc :: ps, ?_, ?_, fun hl => ?_⟩
      · rw [runPcs, if_neg (by change ¬ x.1.1.done = true; simp [a]), b]; simp only [e1]; rfl
      · simp only [List.filterMap_cons, hi, List.foldlM_cons, c]; exact e2
      · simp only [List.filterMap_cons, hi, List.map_cons, List.foldlM_cons, d hl]; exact e3 hl

theorem start_eq : (startT g).st (g.stack + 8) = (Cfg.of p g m r).start g.entry := by
  have e : Array.replicate Loc.count V.same = regsOf ⟨0, 0, .nil⟩ :=
    Array.ext (by simp) fun j h1 h2 => by simp [getElem_arr, Regs.get, bit_eq]
  have k : ((List.range g.stack).map (fun o => if o + redZone < g.stack then Strict.Cell.stale else .same)).toArray ++
      ((List.range 8).map (Strict.Cell.part .ret 0)).toArray = arr (startT g).stk.get (g.stack + 8) := by
    simp only [startT]
    rw [← store_eq, ← stale_eq, staleFrom, range_arr (k := fun _ c => if c = .junk then .junk else .stale) fun _ _ => modify_arr .., storeStk,
      range_arr (k := fun j _ => cellOf ([V.p .ret 0].getD (j / 8) (.c 0)) (j % 8)) fun _ _ => set_arr ..]
    refine Array.ext (by simp) fun j h1 h2 => ?_
    have hj : j < g.stack + 8 := by simpa using h2
    rw [getElem_arr, Array.getElem_append]
    simp only [List.size_toArray, List.length_map, List.length_range, List.getElem_toArray, List.getElem_map, List.getElem_range, Stack.get, bit_eq,
      Nat.zero_testBit, cond_false]
    split
    · rw [if_neg (show ¬ (g.stack ≤ j ∧ j < g.stack + 8) by omega)]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · rw [if_pos (by omega), show (j - g.stack) / 8 = 0 by omega, show (j - g.stack) % 8 = j - g.stack by omega]; rfl
  have q : g.args.toArray.map (fun a => Array.replicate a.size 0) = marksOf (startT g).marks := by
    simp only [startT, marksOf, List.map_map, List.map_toArray]
    congr 2; funext a
    exact Array.ext (by simp) fun j h1 h2 => by simp [getElem_arr, Mark.get, bit_eq]
  simp only [T.st, Cfg.start, Cfg.of, e, set_regs, q]
  rw [← k, foldl_arr (get := Regs.get) (f' := fun a i => a.set (argReg i) (.p (.arg i) 0)) fun _ _ => set_regs ..]
  cases h : g.mx <;> simp only [startT, h, set_regs] <;> rfl

@[kernel_rule] theorem order_rule {isF p g m r fuel loads n code ms D S ps L y} (_ : Hint (stepsOf p g m r fuel) n) (hn : Nat.ble n fuel = true)
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : wordsOf p.data = D) (hs : startT g = S)
    (_ : Hint (visits code ms D (light p.data g m r) isF loads n (S, (true, false), 0) .nil []) ps)
    (hl : ps.foldl (addLine code ms D (light p.data g m r) isF) .nil = L)
    (h : iter (stepF L code ms D (light p.data g m r) isF loads) n ((S, (true, false), 0), 0, []) = some y) (hf : finalT g y.1.1 = true) :
    checkOrderAt isF p g m r fuel loads = true := by
  subst hc hm hw hs hl
  simp only [finalT, Bool.and_eq_true] at hf
  obtain ⟨ps, e1, e2, e3⟩ := iter_sound (good_lines ps .nil fun _ => trivial) (x := (_, 0, [])) ⟨trivial, fun n => absurd rfl n⟩ h hf.1.1.1.1 (Nat.le_of_ble_eq_true hn)
  rw [start_eq (p := p) (m := m) (r := r)] at e1
  simp only [checkOrderAt, e1, Bool.and_eq_true]
  refine ⟨⟨?_, Option.isSome_iff_exists.2 ⟨_, e2⟩⟩, ?_⟩
  · simp only [Strict.St.final, Bool.and_eq_true]
    refine ⟨⟨⟨hf.1.1.1, hf.1.1.2⟩, all_arr fun i hi => List.all_eq_true.1 hf.1.2 i (List.mem_range.2 hi)⟩, all_arr fun i _ => ?_⟩
    have a := apart hf.2 i
    simp only [Stack.get, bit_eq]
    revert a
    cases y.1.1.stk.busy.testBit i <;> cases y.1.1.stk.junk.testBit i <;> cases y.1.1.stk.stale.testBit i <;> simp [stored_ne]
  · cases loads with
    | false => rfl
    | true =>
      have := foldlM_loads isF (ps.filterMap (p.code.toArray[·]?)) 0
      rw [e3 rfl, show Nat.testBit 0 = fun _ => false from funext Nat.zero_testBit] at this
      exact this.symm

end NistP.Kernel.Flat
