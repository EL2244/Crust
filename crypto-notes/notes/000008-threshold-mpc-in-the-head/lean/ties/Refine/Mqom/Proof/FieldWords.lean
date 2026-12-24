import Refine.Mqom.Proof.Basic
/-! Lists of field elements that a loop writes from the left. -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}
variable {l s : List U16} {n a k : Nat} {new old g : Nat → L P}

/-- The places below `k` hold their new values. -/
def upto (k : Nat) (new old : Nat → L P) (i : Nat) : L P := if i < k then new i else old i

theorem u16_ext {x y : U16} (h : x.bv = y.bv) : x = y := U16.bv_eq_imp_eq _ _ h
theorem word_bv (x : L P) : (word x).bv = x.val.setWidth 16 := rfl
theorem upto_lt {i : Nat} (h : i < k) : upto k new old i = new i := ite_eq_left h
theorem upto_ge {i : Nat} (h : k ≤ i) : upto k new old i = old i := ite_eq_right (by omega)

theorem Words.start (h : Words l n old) : Words l n (upto 0 new old) := h
theorem Words.finish (h : Words l n (upto k new old)) (hk : n ≤ k) : Words l n new :=
  h.congr fun _ hi => upto_lt (by omega)
theorem Words.zeros (h : l = List.replicate n 0#u16) : Words (P := P) l n fun _ => 0 :=
  .intro (by simp [h]) fun i hi => by simp [h, hi, word_zero]
theorem Words.getElem (h : Words l n g) {i : Nat} (hi : i < l.length) : l[i] = word (g i) := by
  rw [← h.get (h.length ▸ hi), getElem!_pos]

theorem Words.set (h : Words l n (upto k new old)) {x : U16} (hx : x = word (new k)) :
    Words (l.set k x) n (upto (k + 1) new old) := by
  refine .intro (by simp [h.length]) fun i hi => ?_
  have := h.get hi
  have := h.length
  grind [upto]

theorem Words.append (h : Words l a g) (hs : Words s k fun i => g (a + i)) : Words (l ++ s) (a + k) g := by
  rw [Words, h, hs]; simp [tab, List.range_add]

theorem Words.range (h : Words l n g) {b : Nat} (hb : b = a + k) (hk : b ≤ n) :
    Words (l.slice a b) k fun i => g (a + i) := by
  have := h.slice (a := a) (k := k) (by omega)
  simpa [List.slice, hb] using this

theorem Words.block (h : Words l n (upto a new old)) (hs : Words s k fun i => new (a + i)) (hk : a + k ≤ n) :
    Words (l.setSlice! a s) n (upto (a + k) new old) := by
  have := h.length
  have := hs.length
  refine .intro (by simp [*]) fun i hi => ?_
  by_cases c : i < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, h.get hi, upto_lt c, upto_lt (by omega)]
  by_cases c' : i < a + k
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hs.get (by omega), upto_lt c']; congr 2; omega
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), h.get hi, upto_ge (by omega), upto_ge (by omega)]

/-- A loop that has written the places below `pos i` before turn `i`. -/
theorem words_loop {σ : Type} (val : σ → List U16) (pos : Nat → Nat) (old : Nat → L P)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (b : Usize) (s : σ)
    (h0 : Words (val s) n (upto (pos 0) new old)) (hn : n ≤ pos b.val)
    (hs : ∀ (i : Usize) it it' r, i.val < b.val → nextOf it = ok (some i, it') → Words (val r) n (upto (pos i.val) new old) →
      body (it, r) ⦃ x => ∃ r', x = .cont (it', r') ∧ Words (val r') n (upto (pos (i.val + 1)) new old) ⦄)
    (hd : ∀ it it' r, nextOf it = ok (none, it') → body (it, r) = ok (.done r)) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => Words (val r) n new ⦄ :=
  index_loop body (fun i r => Words (val r) n (upto (pos i) new old)) _ _ b s (by simp) h0 hs fun it it' r e hr =>
    hd it it' r e ▸ (spec_ok _).2 ⟨_, rfl, hr.finish hn⟩

/-- The sum of the first `k` terms. -/
def total (k : Nat) (f : Nat → L P) : L P := ((List.range k).map f).sum
theorem total_zero (f : Nat → L P) : total 0 f = 0 := rfl
theorem total_succ (k : Nat) (f : Nat → L P) : total (k + 1) f = total k f + f k := by
  rw [total, total, List.range_succ, List.map_append]
  induction (List.range k).map f with
  | nil => exact L.add_comm ..
  | cons a l ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, L.add_assoc]
theorem total_congr {f f' : Nat → L P} (h : ∀ i < k, f i = f' i) : total k f = total k f' :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.1 hi))
theorem dot_total (x y : Vector (L P) n) : Selection.Mqom.dot x y = total n fun i => x.getD i 0 * y.getD i 0 := by
  rw [Selection.Mqom.dot, total, ← List.map_coe_finRange_eq_range, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => by simp [Vector.getD])

end Refine.Mqom
