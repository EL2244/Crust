import Refine.Yedoma.Statement.Lines
import Refine.Yedoma.Proof.Basics
/-! # The calls of lines.rs that make no gate -/
namespace Refine.Yedoma.Proof.Follow
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {W : Type} (K : core.marker.Copy W)

def wordOf (w : lines.Word W) : Word W := ⟨w.digits.val, w.top.val⟩
def wordsOf (l : List (lines.Word W)) : List (Word W) := l.map wordOf

@[step] theorem length_spec (x : U64) : lines.length x ⦃ r => r.val = x.val.size ⦄ := by
  have hs : Nat.size x.val ≤ 64 := Nat.size_le.2 x.bv.isLt
  have e : (core.num.U64.leading_zeros x).val = 64 - Nat.size x.val := by
    show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
    split
    · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
    · next h =>
      have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
        (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
      show (64 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
      omega
  unfold lines.length
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have : j.val = 64 - Nat.size x.val := by rw [hj, ← e, hi]; scalar_tac
  step as ⟨r, hr⟩
  omega

/-- A loop that pushes g i at each turn. -/
theorem push_loop {α β : Type} (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (abs : α → β) (g : ℕ → β) (a b : Usize) (v : alloc.vec.Vec α) (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec α), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = v.val.length + (i.val - a.val) → body (it, x) ⦃ r => ∃ x' y, r = cont (it', x') ∧ x'.val = x.val ++ [y] ∧ abs y = g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨a, b⟩, v) ⦃ r => r.val.map abs = v.val.map abs ++ (List.range' a.val (b.val - a.val)).map g ⦄ := by
  refine span_loop stepsSize body (fun k x => x.val.map abs = v.val.map abs ++ (List.range' a.val (k - a.val)).map g) _ a b v (by simp) ?_ ?_
  · intro i it it' x h1 h2 e hI
    refine spec_mono (hs i it it' x h1 h2 e (by simpa using congrArg List.length hI)) ?_
    rintro _ ⟨x', y, rfl, hx, hy⟩
    refine .inl ⟨x', rfl, ?_⟩
    rw [hx, List.map_append, hI, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]
    simp [hy, show a.val + (i.val - a.val) = i.val by omega]
  · intro it it' x e hI
    rw [hd it it' x e]
    simpa [max_eq_right hab] using hI

/-- The same over the items of a list. -/
theorem push_map {α β γ : Type} (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (abs : α → β) (l : List γ) (f : γ → β) (b : Usize) (v : alloc.vec.Vec α) (hb : b.val = l.length)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec α) (h : i.val < l.length), nextOf it = ok (some i, it') →
      x.val.length = v.val.length + i.val → body (it, x) ⦃ r => ∃ x' y, r = cont (it', x') ∧ x'.val = x.val ++ [y] ∧ abs y = f l[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => r.val.map abs = v.val.map abs ++ l.map f ⦄ := by
  refine index_loop body (fun k x => x.val.map abs = v.val.map abs ++ (l.take k).map f) _ 0#usize b v (by simp) (by simp) ?_ ?_
  · intro i it it' x h2 e hI
    have h : i.val < l.length := by omega
    refine spec_mono (hs i it it' x h e (by simpa [min_eq_left h.le] using congrArg List.length hI)) ?_
    rintro _ ⟨x', y, rfl, hx, hy⟩
    exact ⟨x', rfl, by rw [hx, List.map_append, hI, List.take_succ_eq_append_getElem h, List.map_append, List.append_assoc]; simp only [hy, List.map_cons, List.map_nil]⟩
  · intro it it' x e hI
    rw [hd it it' x e]
    simpa [hb] using hI

@[step] theorem word_spec (x : Slice W) (top : U64) : lines.word K x top ⦃ r => wordOf r = ⟨x.val.map .Is, top.val⟩ ⦄ := by
  unfold lines.word lines.word_loop
  have := push_map (fun p => lines.word_loop.body x p.1 p.2) id x.val gates.Bit.Is x.len
    (alloc.vec.Vec.with_capacity _ x.len) (by simp) (by
      intro i it it' v hi e hl
      simp only [lines.word_loop.body, e, bind_tc_ok]
      simp at hl
      step as ⟨t, ht⟩
      step as ⟨o, ho⟩
      exact ⟨o, _, rfl, ho, by simp [ht]⟩) (by intro it it' v e; simp [lines.word_loop.body, e])
  step with this as ⟨o, ho⟩
  simpa [wordOf] using ho

@[step] theorem digit_or_zero_spec (x : Slice (gates.Bit W)) (i : Usize) :
    lines.digit_or_zero K x i ⦃ r => r = x.val.getD i.val .Zero ⦄ := by
  unfold lines.digit_or_zero
  simp only
  split
  · step as ⟨r, hr⟩
    have : i.val < x.val.length := by scalar_tac
    simp [hr, this]
  · have : x.val.length ≤ i.val := by scalar_tac
    simp [this]

@[step] theorem column_spec (x : Slice (lines.Word W)) (i : Usize) :
    lines.column K x i ⦃ r => r.val = (wordsOf x.val).filterMap (·.digits[i.val]?) ⦄ := by
  unfold lines.column lines.column_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec _) => v.val = (wordsOf (x.val.take k)).filterMap (·.digits[i.val]?)) _ _ _ _ (by simp)
    (by simp [wordsOf]) ?_ ?_
  · intro k it it' v hk e hv
    simp only [lines.column_loop.body, e, bind_tc_ok]
    have hk : k.val < x.val.length := by simpa using hk
    have hl : v.val.length ≤ k.val := by rw [hv]; exact (List.length_filterMap_le ..).trans (by simp [wordsOf])
    step as ⟨w, hw⟩
    split
    · step as ⟨w', hw'⟩
      have : i.val < w'.digits.val.length := by rw [hw', ← hw]; scalar_tac
      step as ⟨b, hb⟩
      step as ⟨o, ho⟩
      refine ⟨o, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk]
      simp [ho, hv, wordsOf, wordOf, hb, ← hw', this]
    · have : w.digits.val.length ≤ i.val := by scalar_tac
      refine (spec_ok _).2 ⟨v, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk]
      simp [hv, wordsOf, wordOf, ← hw, this]
  · intro it it' v e hv
    simp only [lines.column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using hv⟩

@[step] theorem columns_spec (x : Slice (lines.Word W)) (a b : Usize) (h : a.val ≤ b.val) :
    lines.columns K x a b ⦃ r => columnsOf r.val = columns (wordsOf x.val) a.val b.val ⦄ := by
  unfold lines.columns lines.columns_loop
  step as ⟨n, hn⟩
  refine spec_mono (push_loop _ (·.val) (fun i => (wordsOf x.val).filterMap (·.digits[i]?)) a b _ h ?_ ?_) ?_
  · intro i it it' v _ hi e hl
    simp only [lines.columns_loop.body, e, bind_tc_ok]
    simp at hl
    step as ⟨t, ht⟩
    step as ⟨o, ho⟩
    exact ⟨o, _, rfl, ho, ht⟩
  · intro it it' v e; simp [lines.columns_loop.body, e]
  · intro r hr; simpa [columnsOf, columns] using hr

theorem pow_less_one (n : Usize) (h : n.val < 64) {β : Type} (f : U64 → Result β) (post : β → Prop)
    (hf : ∀ y : U64, y.val = 2 ^ n.val - 1 → f y ⦃ post ⦄) : (do let a ← 1#u64 <<< n; let b ← a - 1#u64; f b) ⦃ post ⦄ := by
  have : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) h
  have p : 0 < 2 ^ n.val := by positivity
  step as ⟨a, ha⟩
  have ha' : a.val = 2 ^ n.val := by rw [ha]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]; omega
  step as ⟨b, hb⟩
  exact hf b (by omega)

@[step] theorem numbers_spec (x : Slice (alloc.vec.Vec W)) (h : 0 < x.val.length) (h' : ∀ v ∈ x.val, v.val.length ≤ 32) :
    lines.numbers K x ⦃ r => wordsOf r.val = (columnsOf x.val).map fun v => ⟨v.map .Is, 2 ^ (columnsOf x.val).headI.length - 1⟩ ⦄ := by
  unfold lines.numbers lines.numbers_loop
  step as ⟨v, hv⟩
  have hv' : v.val.length ≤ 32 := h' v (by simp [hv])
  have e : (columnsOf x.val).headI = v.val := by
    have : ∀ (l : List (alloc.vec.Vec W)) (h : 0 < l.length), (columnsOf l).headI = l[0].val := by
      rintro (_ | _) h
      · cases h
      · rfl
    rw [hv, this]
  refine pow_less_one _ (by simp; omega) _ _ fun top ht => ?_
  refine spec_mono (push_map _ wordOf x.val (fun v => ⟨v.val.map .Is, top.val⟩) x.len _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi e hl
    simp only [lines.numbers_loop.body, e, bind_tc_ok]
    simp at hl
    step as ⟨t, ht⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho⟩
    exact ⟨o', _, rfl, ho, by simp [hw, ht]⟩
  · intro it it' v e; simp [lines.numbers_loop.body, e]
  · intro r hr
    rw [wordsOf, hr, e, columnsOf, List.map_map]
    simp [ht]

@[step] theorem extend_spec (all : alloc.vec.Vec (lines.Word W)) (x : Slice (alloc.vec.Vec W × U32)) (h : all.val.length + x.val.length < 2 ^ 16) :
    lines.extend K all x ⦃ r => wordsOf r.val = wordsOf all.val ++ x.val.map fun v => ⟨v.1.val.map .Is, v.2.val⟩ ⦄ := by
  unfold lines.extend lines.extend_loop
  refine push_map _ wordOf x.val (fun v => (⟨v.1.val.map .Is, v.2.val⟩ : Word W)) x.len _ (by simp) ?_ ?_
  · intro i it it' o hi e hl
    simp only [lines.extend_loop.body, e, bind_tc_ok]
    step as ⟨t, u, ht⟩
    step as ⟨t', u', ht'⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho⟩
    refine ⟨o', _, rfl, ho, ?_⟩
    have : z.val = u'.val := by rw [hz]; scalar_tac
    cases ht.trans ht'.symm
    simp [hw, ← ht, this]
  · intro it it' v e; simp [lines.extend_loop.body, e]

theorem into_vec_val {α : Type} (s : Slice α) : (alloc.slice.Slice.into_vec s).val = s.val := rfl
/-- Column i of the fold modulo p. -/
def shortColumn (d : List (Member W)) (i : ℕ) : List (Member W) := [d[i]!, (d.drop 10).getD i .Zero] ++
  (if 0 < i then [(d.drop 10).getD (i - 1) .Zero] else []) ++ if i < 2 then [.One] else []
@[step] theorem short_column_spec (x : Slice (gates.Bit W)) (i : Usize) (h : 10 ≤ x.val.length) (hi : i.val < 10) :
    lines.short_column K x i ⦃ r => r.val = shortColumn x.val i.val ⦄ := by
  unfold lines.short_column
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨y, hy⟩
  step as ⟨b1, hb1⟩
  have := usize_big
  have ly : (alloc.slice.Slice.into_vec y).val.length = 1 := by simp [into_vec_val, hy]
  step as ⟨r1, hr1⟩
  have e1 : r1.val = [x.val[i.val]!, (x.val.drop 10).getD i.val .Zero] := by
    rw [hr1, into_vec_val, hb1, ha, hy, hb, getElem!_pos _ _ (by omega)]; simp
  have e2 : (if i > 0#usize then do
        let i1 ← i - 1#usize
        let b2 ← lines.digit_or_zero K a i1
        r1.push b2
      else ok r1) ⦃ o => o.val = r1.val ++ if 0 < i.val then [(x.val.drop 10).getD (i.val - 1) .Zero] else [] ⦄ := by
    split
    · step as ⟨j, hj⟩
      step as ⟨b2, hb2⟩
      step as ⟨o, ho⟩
      rw [ho, hb2, ha, hj, if_pos (by scalar_tac)]
    · rw [if_neg (by scalar_tac)]; simp
  step with e2 as ⟨o, ho⟩
  have lo : o.val.length ≤ 3 := by rw [ho, e1]; split <;> simp
  split
  · step as ⟨o', ho'⟩
    · rw [ho', ho, e1, shortColumn, if_pos (show i.val < 2 by scalar_tac)]
  · rw [spec_ok, ho, e1, shortColumn, if_neg (show ¬ i.val < 2 by scalar_tac), List.append_nil]
@[step] theorem short_columns_spec (x : Slice (gates.Bit W)) (h : 10 ≤ x.val.length) :
    lines.short_columns K x ⦃ r => columnsOf r.val = (List.range 10).map (shortColumn x.val) ⦄ := by
  unfold lines.short_columns lines.short_columns_loop
  refine spec_mono (push_loop _ (·.val) (shortColumn x.val) 0#usize 10#usize _ (by simp) ?_ ?_) ?_
  · intro i it it' v _ hi e hl
    simp only [lines.short_columns_loop.body, e, bind_tc_ok]
    simp at hi hl
    step as ⟨t, ht⟩
    step as ⟨o, ho⟩
    exact ⟨o, _, rfl, ho, ht⟩
  · intro it it' v e; simp [lines.short_columns_loop.body, e]
  · intro r hr; simpa [columnsOf, List.range_eq_range'] using hr

@[step] theorem upper_columns_spec (l a : Slice (gates.Bit W)) (k : Usize) (h : 13 + k.val ≤ l.val.length) :
    lines.upper_columns K l a k ⦃ r => columnsOf r.val = (List.range k.val).map fun i => [l.val[13 + i]!, a.val.getD i .Zero] ⦄ := by
  unfold lines.upper_columns lines.upper_columns_loop
  refine spec_mono (push_loop _ (·.val) (fun i => [l.val[13 + i]!, a.val.getD i .Zero]) 0#usize k _ (by simp) ?_ ?_) ?_
  · intro i it it' v _ hi e hl
    simp only [lines.upper_columns_loop.body, e, bind_tc_ok]
    simp at hi hl
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step as ⟨b1, hb1⟩
    step as ⟨y, hy⟩
    step as ⟨o, ho⟩
    refine ⟨o, _, rfl, ho, ?_⟩
    rw [into_vec_val, hy, hb1, hb, getElem!_pos _ _ (by omega)]; simp [hj]
  · intro it it' v e; simp [lines.upper_columns_loop.body, e]
  · intro r hr; simpa [columnsOf, List.range_eq_range'] using hr

end Refine.Yedoma.Proof.Follow
