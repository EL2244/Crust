import CallerProg.NamingSpecA
/-! The lines of a naming pass the tests, lines that pass are those of a naming, and a text has one naming at most. -/
namespace Threshold.Caller
open Classical

def heads : List Bytes := [str "owner ", str "use ", str "family ", str "sizes ", str "number ", str "key "]
def opOf (ls : List Bytes) (i : Nat) : Bytes := (ls.getD (6 + i) []).drop ((dec i).length + 1)
def KeyForm (k : Bytes) : Prop := k = [45] ∨ k.length = 128 ∧ ∀ v ∈ k, HexDigit v
def Tops (ls : List Bytes) : Prop := ∀ i < 6, (ls.getD i []).length ≤ 400 ∧ heads.getD i [] <+: ls.getD i []
def Row (ls : List Bytes) (i : Nat) : Prop := (ls.getD (6 + i) []).length ≤ 100 ∧ dec i ++ [32] <+: ls.getD (6 + i) []
structure Passes (d : Nat) (ls : List Bytes) (cs : List Sizes) : Prop where
  six : 6 ≤ ls.length
  plain : ∀ l ∈ ls, Plain l
  tops : Tops ls
  sizes : (ls.getD 3 []).drop 6 = sizesText cs ∧ 1 ≤ cs.length ∧ cs.length ≤ 16 ∧ ∀ c ∈ cs, c.Fit
  number : (ls.getD 4 []).drop 7 = dec d
  key : KeyForm ((ls.getD 5 []).drop 4)
  count : ls.length - 6 = (cs.getD (d % cs.length) ⟨0, 0, 0, 0⟩).N
  rows : ∀ i < ls.length - 6, Row ls i
  apart : ∀ i < ls.length - 6, ∀ j < i, opOf ls i ≠ opOf ls j
def build (d : Nat) (ls : List Bytes) (cs : List Sizes) : Naming :=
  ⟨(ls.getD 0 []).drop 6, (ls.getD 1 []).drop 4, (ls.getD 2 []).drop 7, cs, d, (ls.getD 5 []).drop 4, (List.range (ls.length - 6)).map (opOf ls)⟩

theorem dash : str "-" = [45] := by decide
theorem space : str " " = [32] := by decide
theorem join_prefix {a l : Bytes} {n : Nat} (h : a <+: l) (e : a.length = n) : a ++ l.drop n = l := by
  obtain ⟨r, rfl⟩ := h; simp [← e]
theorem keyForm_iff {k : Bytes} : KeyForm k ↔ k = str "-" ∨ ∃ h : Bytes, h.length = 64 ∧ (∀ v ∈ h, v < 256) ∧ k = hex h := by
  rw [dash]
  refine or_congr_right ⟨fun h => unhex 64 k h.1 h.2, fun ⟨h, a, b, c⟩ => ?_⟩
  exact c ▸ ⟨by rw [length_hex', a], hex_digit h b⟩
theorem length_rows (n : Naming) : n.rows.length = n.operators.length := by simp [Naming.rows]
theorem getD_rows (n : Naming) {i : Nat} (h : i < n.operators.length) : (n.top ++ n.rows).getD (6 + i) [] = dec i ++ [32] ++ n.operators[i] := by
  have : n.top.length = 6 := rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), this, Nat.add_sub_cancel_left]
  simp [Naming.rows, h, space]
theorem Passes.lines {d : Nat} {ls : List Bytes} {cs : List Sizes} (h : Passes d ls cs) : (build d ls cs).top ++ (build d ls cs).rows = ls := by
  have t := h.tops
  have six := h.six
  have e : (build d ls cs).top = ls.take 6 := by
    match ls, six with
    | a :: b :: c :: e :: f :: g :: r, _ =>
      have t0 := join_prefix (t 0 (by omega)).2 (n := 6) rfl
      have t1 := join_prefix (t 1 (by omega)).2 (n := 4) rfl
      have t2 := join_prefix (t 2 (by omega)).2 (n := 7) rfl
      have t3 := join_prefix (t 3 (by omega)).2 (n := 6) rfl
      have t4 := join_prefix (t 4 (by omega)).2 (n := 7) rfl
      have t5 := join_prefix (t 5 (by omega)).2 (n := 4) rfl
      rw [h.sizes.1] at t3; rw [h.number] at t4
      show [_, _, _, _, _, _] = [a, b, c, e, f, g]
      exact congr (congrArg _ t0) (congr (congrArg _ t1) (congr (congrArg _ t2) (congr (congrArg _ t3) (congr (congrArg _ t4) (congrArg (· :: []) t5)))))
  rw [e]
  suffices (build d ls cs).rows = ls.drop 6 by rw [this, List.take_append_drop]
  apply List.ext_getElem (by simp [Naming.rows, build])
  intro i h1 h2
  have hi : i < ls.length - 6 := by simpa using h2
  have := join_prefix (h.rows i hi).2 (n := (dec i).length + 1) (by simp)
  simp only [Naming.rows, build, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, space, List.getElem_drop, opOf]
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
theorem Passes.ok {d : Nat} {ls : List Bytes} {cs : List Sizes} (h : Passes d ls cs) : (build d ls cs).Ok := by
  have e := h.lines
  have l6 : (build d ls cs).top.length = 6 := rfl
  have at_ : ∀ i (hi : i < ls.length), ls.getD i [] = ls[i] := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨fun l m => ⟨h.plain l (e ▸ List.mem_append_left _ m), ?_⟩, fun l m => ⟨h.plain l (e ▸ List.mem_append_right _ m), ?_⟩,
    h.sizes.2.1, h.sizes.2.2.1, h.sizes.2.2.2, keyForm_iff.1 h.key, ?_, by simpa [build, Naming.own] using h.count⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (h.tops i hi).1
    rw [← e, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
    exact this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (h.rows i (by simpa [Naming.rows, build] using hi)).1
    rw [← e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l6, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi] at this
    exact this
  · show List.Pairwise _ _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [build, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj ⊢
    exact (h.apart j hj i lt).symm
theorem Naming.Ok.passes {n : Naming} (h : n.Ok) : Passes n.number (n.top ++ n.rows) n.sizes ∧ build n.number (n.top ++ n.rows) n.sizes = n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have l : (n.top ++ n.rows).length - 6 = n.operators.length := by rw [List.length_append, length_rows]; show 6 + _ - 6 = _; omega
  have op : ∀ i (hi : i < n.operators.length), opOf (n.top ++ n.rows) i = n.operators[i] := fun i hi => by
    rw [opOf, getD_rows n hi, List.drop_left' (by simp)]
  refine ⟨⟨by rw [List.length_append]; exact Nat.le_add_right 6 _, fun l m => (List.mem_append.1 m).elim (h1 l ·|>.1) (h2 l ·|>.1), fun i hi => ?_,
    ⟨rfl, h3, h4, h5⟩, rfl, keyForm_iff.2 h6, l.trans h8, fun i hi => ?_, fun i hi j hj => ?_⟩, ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(h1 _ (by simp [Naming.top, Naming.fixed])).2, List.prefix_append ..⟩
  · rw [l] at hi
    unfold Row
    rw [getD_rows n hi]
    refine ⟨(h2 _ ?_).2, List.prefix_append ..⟩
    exact List.mem_map.2 ⟨(n.operators[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), by rw [space]⟩
  · rw [l] at hi
    rw [op i hi, op j (by omega)]
    exact (List.pairwise_iff_getElem.1 h7 j i (by omega) hi hj).symm
  · have : (List.range ((n.top ++ n.rows).length - 6)).map (opOf (n.top ++ n.rows)) = n.operators := by
      rw [l]; apply List.ext_getElem (by simp); intro i a b; simp [op i b]
    unfold build; rw [this]; rfl
/-- **A text has one naming at most.** -/
theorem Naming.unique {n n' : Naming} (h : n.Ok) (h' : n'.Ok) (e : n.text = n'.text) : n = n' := by
  obtain ⟨p, b⟩ := h.passes
  obtain ⟨p', b'⟩ := h'.passes
  have l := unlines_inj (fun l m => (p.plain l m).line) (fun l m => (p'.plain l m).line) e
  have s : n.sizes = n'.sizes := sizesText_inj p.sizes.2.2.2 p'.sizes.2.2.2 (by rw [← p.sizes.1, ← p'.sizes.1, l])
  have d : n.number = n'.number := dec_inj (by rw [← p.number, ← p'.number, l])
  rw [← b, ← b', l, s, d]
theorem named_iff {d : Nat} {t : Bytes} {n : Naming} : named d t = some n ↔ n.Ok ∧ n.number = d ∧ n.text = t := by
  unfold named
  split
  · rename_i h
    obtain ⟨a, b, c⟩ := h.choose_spec
    exact ⟨fun e => Option.some.inj e ▸ ⟨a, b, c⟩, fun ⟨a', _, c'⟩ => congrArg some (Naming.unique a a' (c.trans c'.symm))⟩
  · rename_i h; exact ⟨nofun, fun k => absurd ⟨n, k⟩ h⟩
theorem Passes.named {d : Nat} {ls : List Bytes} {cs : List Sizes} (h : Passes d ls cs) : named d (unlines ls) = some (build d ls cs) :=
  named_iff.2 ⟨h.ok, rfl, congrArg unlines h.lines⟩
theorem named_none {d : Nat} {t : Bytes} (h : ∀ ls cs, Passes d ls cs → unlines ls ≠ t) : named d t = none := by
  cases e : named d t with
  | none => rfl
  | some n => obtain ⟨a, rfl, c⟩ := named_iff.1 e; exact absurd c (h _ _ a.passes.1)
theorem Naming.Ok.fit {n : Naming} (h : n.Ok) : n.own.Fit := by
  have m : n.number % n.sizes.length < n.sizes.length := Nat.mod_lt _ h.2.2.1
  unfold Naming.own
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m]
  exact h.2.2.2.2.1 _ (List.getElem_mem m)

end Threshold.Caller
