import Sylvanite.Spec.Math.Tokens.Fields
import Sylvanite.Spec.Tokens.Base64
/-!
Header fields of auth.rs as the writers make them, and lemmas that `items` reads a field with one PrivateToken item
and quoted parameters back as those parameters.
-/
namespace Sylvanite.Tok.Auth

/-! ### Fields as the writers make them -/

/-- No comma, quote, backslash or blank. -/
def Plain (v : Bytes) : Prop := ∀ c ∈ v, c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8 ∧ c ≠ 32#8 ∧ c ≠ 9#8

theorem cut_plain (v : Bytes) (hv : ∀ c ∈ v, c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8) (o p q) :
    v.foldl Cut.step ⟨o, p, q, false⟩ = ⟨o, p ++ v, q, false⟩ := by
  induction v generalizing p with
  | nil => simp
  | cons c v ih =>
    obtain ⟨h1, h2, h3⟩ := hv c (by simp)
    rw [List.foldl_cons, show Cut.step ⟨o, p, q, false⟩ c = ⟨o, p ++ [c], q, false⟩ by simp [Cut.step, h1, h2, h3],
      ih fun c hc => hv c (by simp [hc])]
    simp

/-- `head="v"`. -/
def quoted (head v : Bytes) : Bytes := head ++ 61#8 :: 34#8 :: v ++ [34#8]

theorem cut_quoted (head v : Bytes) (hh : ∀ c ∈ head, c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8) (hv : Plain v) (o p) :
    (quoted head v).foldl Cut.step ⟨o, p, false, false⟩ = ⟨o, p ++ quoted head v, false, false⟩ := by
  simp only [quoted, List.foldl_append, List.foldl_cons, List.foldl_nil, cut_plain head hh]
  rw [show Cut.step ⟨o, p ++ head, false, false⟩ 61#8 = ⟨o, p ++ head ++ [61#8], false, false⟩ by simp [Cut.step],
    show Cut.step ⟨o, p ++ head ++ [61#8], false, false⟩ 34#8 = ⟨o, p ++ head ++ [61#8] ++ [34#8], true, false⟩ by
      simp [Cut.step], cut_plain v fun c hc => ⟨(hv c hc).1, (hv c hc).2.1, (hv c hc).2.2.1⟩]
  simp [Cut.step]

/-- The parameters after the first, each after a comma and a space. -/
def more (l : List (Bytes × Bytes)) : Bytes := l.flatMap fun x => 44#8 :: quoted (32#8 :: x.1) x.2

theorem cut_more (l : List (Bytes × Bytes)) (h : ∀ x ∈ l, Plain x.1 ∧ Plain x.2) (o p) :
    let x := (more l).foldl Cut.step ⟨o, p, false, false⟩
    x.out ++ [x.part] = o ++ p :: l.map fun x => quoted (32#8 :: x.1) x.2 := by
  induction l generalizing o p with
  | nil => simp [more]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx])) (o ++ [p]) (quoted (32#8 :: a.1) a.2)
    simp only [more, List.flatMap_cons, List.foldl_append, List.foldl_cons] at this ⊢
    rw [show Cut.step ⟨o, p, false, false⟩ 44#8 = ⟨o ++ [p], [], false, false⟩ by simp [Cut.step],
      cut_quoted _ _ _ h2, List.nil_append, this]
    · simp
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · exact ⟨(h1 c hc).1, (h1 c hc).2.1, (h1 c hc).2.2.1⟩

theorem span_append {s : Bytes} {a b : Byte} (h : ∀ c ∈ s, c ≠ a ∧ c ≠ b) (c : Byte) (hc : c = a ∨ c = b) (t : Bytes) :
    span (s ++ c :: t) a b = s.length := by
  unfold span
  rw [List.takeWhile_append_of_pos (by simpa using h), List.takeWhile_cons_of_neg (by rcases hc with rfl | rfl <;> simp)]
  simp

theorem span_all {s : Bytes} {a b : Byte} (h : ∀ c ∈ s, c ≠ a ∧ c ≠ b) : span s a b = s.length := by
  unfold span; rw [List.takeWhile_eq_self_iff.2 (by simpa using h)]

theorem trimEnd_concat (s : Bytes) (c : Byte) (h : blank c = false) : trimEnd (s ++ [c]) = s ++ [c] :=
  List.rdropWhile_concat_neg _ _ _ (by simp [h])

theorem trimEnd_of (s : Bytes) (h : ∀ c ∈ s, blank c = false) : trimEnd s = s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s c _ => exact trimEnd_concat s c (h c (by simp))

/-- A parameter name: plain, not empty, with no equals sign and no capitals. -/
def IsParam (n : Bytes) : Prop := Plain n ∧ n ≠ [] ∧ 61#8 ∉ n ∧ lower n = n

theorem param_quoted (p : Params) {n v : Bytes} (hn : IsParam n) : p.param (quoted n v) = p.set n v := by
  obtain ⟨h1, -, h3, h4⟩ := hn
  have e : span (quoted n v) 61#8 61#8 = n.length := by
    rw [quoted, List.append_assoc, List.cons_append]
    exact span_append (fun c hc => by constructor <;> (rintro rfl; exact h3 hc)) _ (.inl rfl) _
  have t : trimEnd n = n := trimEnd_of n fun c hc => by simp [blank, (h1 c hc).2.2.2]
  unfold Params.param
  simp only [e]
  rw [if_pos (by simp [quoted])]
  have a : (quoted n v).take n.length = n := by simp [quoted]
  have b : (quoted n v).drop (n.length + 1) = 34#8 :: (v ++ [34#8]) := by
    rw [quoted, List.append_assoc, ← List.drop_drop]; simp
  rw [a, b, t, h4, trimStart, List.dropWhile_cons_of_neg (by decide), unquote, if_pos]
  · simp
  · refine ⟨by simp, rfl, ?_⟩
    rw [← List.cons_append, List.getLast?_concat]

theorem quoted_eq (n v : Bytes) : quoted n v = (n ++ 61#8 :: 34#8 :: v) ++ [34#8] := rfl

theorem trimStart_quoted {n v : Bytes} (hn : IsParam n) : trimStart (quoted n v) = quoted n v := by
  obtain ⟨h1, h2, -⟩ := hn
  obtain ⟨c, n, rfl⟩ := List.exists_cons_of_ne_nil h2
  have := h1 c (by simp)
  exact List.dropWhile_cons_of_neg (by simp [blank, this.2.2.2])

theorem element_more (d : List Params) (p : Params) {n v : Bytes} (hn : IsParam n) (hv : Plain v) :
    element (d, some p) (quoted (32#8 :: n) v) = (d, some (p.set n v)) := by
  have e : trimEnd (trimStart (quoted (32#8 :: n) v)) = quoted n v := by
    rw [show trimStart (quoted (32#8 :: n) v) = trimStart (quoted n v) from List.dropWhile_cons_of_pos (by decide),
      trimStart_quoted hn, quoted_eq, trimEnd_concat _ _ (by decide)]
  have s : span (quoted n v) 32#8 9#8 = (quoted n v).length := span_all fun c hc => by
    simp only [quoted, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | rfl | rfl | hc) | rfl
    · exact (hn.1 c hc).2.2.2
    · decide
    · decide
    · exact (hv c hc).2.2.2
    · decide
  have s' : span (quoted n v) 61#8 61#8 = n.length := by
    rw [quoted, List.append_assoc, List.cons_append]
    exact span_append (fun c hc => by constructor <;> (rintro rfl; exact hn.2.2.1 hc)) _ (.inl rfl) _
  unfold element
  simp only [e, s, List.take_length, s']
  rw [if_neg (by simp [quoted]), if_neg (by simp [quoted])]
  simp [param_quoted p hn]

theorem element_first {n v : Bytes} (hn : IsParam n) :
    element ([], none) (quoted (ascii "PrivateToken " ++ n) v) = ([], some (noParams.set n v)) := by
  have q : quoted (ascii "PrivateToken " ++ n) v = ascii "PrivateToken" ++ 32#8 :: quoted n v := by
    rw [show ascii "PrivateToken " = ascii "PrivateToken" ++ [32#8] by decide]; simp [quoted]
  have e : trimEnd (trimStart (quoted (ascii "PrivateToken " ++ n) v)) = ascii "PrivateToken" ++ 32#8 :: quoted n v := by
    rw [show trimStart (quoted (ascii "PrivateToken " ++ n) v) = quoted (ascii "PrivateToken " ++ n) v from
      List.dropWhile_cons_of_neg (by decide), quoted_eq, trimEnd_concat _ _ (by decide), ← quoted_eq, q]
  have s : span (ascii "PrivateToken" ++ 32#8 :: quoted n v) 32#8 9#8 = (ascii "PrivateToken").length :=
    span_append (by decide) _ (.inl rfl) _
  have r : trimStart (32#8 :: quoted n v) = quoted n v := by
    rw [show trimStart (32#8 :: quoted n v) = trimStart (quoted n v) from List.dropWhile_cons_of_pos (by decide),
      trimStart_quoted hn]
  unfold element
  simp only [e, s, List.take_left, List.drop_left, r]
  rw [if_neg (by simp), if_pos, if_pos (by decide), param_quoted _ hn]
  · rfl
  · refine ⟨by decide, ?_⟩
    obtain ⟨-, h2, h3, -⟩ := hn
    obtain ⟨c, n, rfl⟩ := List.exists_cons_of_ne_nil h2
    simp only [quoted, List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
    rintro rfl; simp at h3

/-- A field written as one PrivateToken item with quoted parameters reads back as that one item with those parameters set. -/
theorem items_written {n v : Bytes} (hn : IsParam n) (hv : Plain v) (l : List (Bytes × Bytes))
    (h : ∀ x ∈ l, IsParam x.1 ∧ Plain x.2) :
    items (quoted (ascii "PrivateToken " ++ n) v ++ more l) =
      [l.foldl (fun p x => p.set x.1 x.2) (noParams.set n v)] := by
  have c := cut_more l (fun x hx => ⟨(h x hx).1.1, (h x hx).2⟩) [] (quoted (ascii "PrivateToken " ++ n) v)
  have k : ∀ c ∈ ascii "PrivateToken " ++ n, c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8 := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact (by decide : ∀ c ∈ ascii "PrivateToken ", c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8) c hc
    · exact ⟨(hn.1 c hc).1, (hn.1 c hc).2.1, (hn.1 c hc).2.2.1⟩
  have f : ∀ p, (l.map fun x => quoted (32#8 :: x.1) x.2).foldl element ([], some p) =
      ([], some (l.foldl (fun p x => p.set x.1 x.2) p)) := by
    clear c
    induction l with
    | nil => intro p; rfl
    | cons a l ih =>
      intro p
      rw [List.map_cons, List.foldl_cons, element_more _ _ (h a (by simp)).1 (h a (by simp)).2,
        ih fun x hx => h x (by simp [hx])]
      rfl
  unfold items elements
  simp only [List.foldl_append, cut_quoted _ _ k hv, List.nil_append] at c ⊢
  rw [← List.foldl_append, c, List.foldl_cons, element_first hn, f]
  rfl

end Sylvanite.Tok.Auth
