import Sylvanite.Proof.Math.Tokens.JsonModel
import Sylvanite.Proof.Math.Tokens.Chars
/-! What the JSON reader returns is well formed, and it reads back what the writer writes. -/
namespace Sylvanite.Tok
namespace Json

/-! ### Well-formedness -/

def Good (p : Parser) : Prop := p.keys.length ≤ 1024 ∧ ∀ e ∈ p.keys, e.WF

theorem value_keys (p f m) : (value p f m).2.keys = p.keys := by
  unfold value outerValue entryValue; split_ifs <;> rfl

theorem entry_wf {k a b c e} (h : entry k a b c = some e) : e.WF := by
  unfold entry at h
  split at h
  · obtain ⟨key, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with w
    exact Option.some.inj h ▸ w
  · cases h

theorem good_endEntry {p} (h : Good p) : Good (endEntry p).2 := by
  unfold endEntry
  split
  · exact h
  · split
    · rename_i e he
      split_ifs with l
      · refine ⟨by simpa using l, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact h.2 x hx
        · exact List.mem_singleton.1 hx ▸ entry_wf he
      · exact h
    · exact h

theorem good_step {p} (h : Good p) (t : Piece) : Good (parseStep p t) := by
  have v : ∀ f m, (value p f m).2.keys.length ≤ 1024 ∧ ∀ e ∈ (value p f m).2.keys, e.WF := fun f m => by
    rw [value_keys]; exact h
  cases t <;> simp only [parseStep, onMark, onText, onScalar, scalar, enter, close, leave] <;> split_ifs <;>
    first | exact h | exact v _ _ | exact good_endEntry h

theorem parse_wf {ps d} (h : parse ps = some d) : d.WF := by
  have g : Good (ps.foldl parseStep start) :=
    List.foldlRecOn ps parseStep (motive := Good) ⟨by decide, nofun⟩ fun _ h t _ => good_step h t
  unfold parse finish at h
  split at h
  · split_ifs at h with c
    exact Option.some.inj h ▸ ⟨c.2.2, g⟩
  · cases h

/-! ### The lexer on written text -/

def str (s : Bytes) : Bytes := 34#8 :: escape s ++ [34#8]

theorem lex_body (s : Bytes) (hs : ∀ c ∈ s, 32 ≤ c.toNat) (k t o) :
    (escape s).foldl lexStep ⟨2, k, t, o⟩ = ⟨2, k, t ++ s, o⟩ := by
  induction s generalizing t with
  | nil => simp [escape]
  | cons c s ih =>
    have := ih (fun c hc => hs c (by simp [hc])) (t ++ [c])
    have h := hs c (by simp)
    simp only [escape, List.flatMap_cons, List.foldl_append, List.append_assoc, List.singleton_append] at this ⊢
    rw [← this]; congr 1
    split_ifs with e
    · rcases e with rfl | rfl <;> rfl
    · have a : c.toNat ≠ 34 := fun x => e (.inl (BitVec.eq_of_toNat_eq x))
      have b : c.toNat ≠ 92 := fun x => e (.inr (BitVec.eq_of_toNat_eq x))
      simp [lexStep, inString, a, b, h]

theorem lex_str (s : Bytes) (hs : ∀ c ∈ s, 32 ≤ c.toNat) (k o r) :
    (str s ++ r).foldl lexStep ⟨0, k, [], o⟩ = r.foldl lexStep ⟨0, k, [], o ++ [.text s]⟩ := by
  rw [List.foldl_append, str, List.foldl_append, List.foldl_cons, List.foldl_cons,
    show lexStep ⟨0, k, [], o⟩ 34#8 = ⟨2, k, [], o⟩ from rfl, lex_body s hs]
  rfl

def IsMark (c : Byte) : Prop := c ∈ [123#8, 125#8, 91#8, 93#8, 58#8, 44#8]
instance (c) : Decidable (IsMark c) := by unfold IsMark; infer_instance

theorem lex_mark (c : Byte) (hc : IsMark c) (k o r) :
    (c :: r).foldl lexStep ⟨0, k, [], o⟩ = r.foldl lexStep ⟨0, k, [], o ++ [.mark c.toNat]⟩ := by
  simp only [IsMark, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lex_digits (s : Bytes) (hs : ∀ c ∈ s, 48 ≤ c.toNat ∧ c.toNat ≤ 57) (k t o) :
    s.foldl lexStep ⟨1, k, t, o⟩ = ⟨1, k, t ++ s, o⟩ := by
  induction s generalizing t with
  | nil => simp
  | cons c s ih =>
    rw [List.foldl_cons, show lexStep ⟨1, k, t, o⟩ c = ⟨1, k, t ++ [c], o⟩ by
      simp [lexStep, inWord, isWord, hs c (by simp)], ih fun c hc => hs c (by simp [hc])]
    simp

theorem isNumber_decimal (n : ℕ) : isNumber (decimal n) = true := by
  have d := digit_decimal n
  rcases decimal_head n with h | ⟨c, r, h, hc⟩
  · rw [h]; rfl
  · rw [h] at d ⊢
    have : ∀ r : Bytes, (∀ c ∈ r, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → r.foldl numberStep 3 = 3 := by
      intro r hr
      induction r with
      | nil => rfl
      | cons c r ih =>
        rw [List.foldl_cons, show numberStep 3 c = 3 by simp [numberStep, hr c (by simp)],
          ih fun c hc => hr c (by simp [hc])]
    rw [isNumber, List.foldl_cons, show numberStep 0 c = 3 by simp [numberStep, d c (by simp), hc],
      this r fun c hc => d c (by simp [hc])]
    rfl

theorem lex_num {n : ℕ} (hn : n < 2 ^ 64) (c : Byte) (hc : IsMark c) (k o r) :
    (decimal n ++ c :: r).foldl lexStep ⟨0, k, [], o⟩ =
      r.foldl lexStep ⟨0, k, [], o ++ [.num n, .mark c.toNat]⟩ := by
  have d := digit_decimal n
  have e : (decimal n).foldl lexStep ⟨0, k, [], o⟩ = ⟨1, k, decimal n, o⟩ := by
    obtain ⟨a, s, h⟩ : ∃ a s, decimal n = a :: s := by
      rcases decimal_head n with h | ⟨_, _, h, _⟩ <;> exact ⟨_, _, h⟩
    rw [h] at d ⊢
    have := d a (by simp)
    rw [List.foldl_cons, show lexStep ⟨0, k, [], o⟩ a = ⟨1, k, [a], o⟩ by
      simp only [lexStep, between, if_true]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by simp [isWord, this])]; rfl,
      lex_digits s fun c hc => d c (by simp [hc])]
    rfl
  have w : endWord ⟨1, k, decimal n, o⟩ = ⟨0, k, [], o ++ [.num n]⟩ := by
    simp [endWord, isNumber_decimal, parseDecimal_decimal hn]
  rw [List.foldl_append, e, List.foldl_cons]
  congr 1
  simp only [IsMark, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lexStep, inWord, w, isWord, between]

theorem escape_safe {s : Bytes} (h : ∀ c ∈ s, Safe c) : escape s = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have := ih fun c hc => h c (by simp [hc])
    obtain ⟨-, -, -, a, b⟩ := h c (by simp)
    simp only [escape, List.flatMap_cons] at this ⊢
    rw [this, if_neg (by simp [a, b])]; rfl

def entryPieces (e : Entry) : List Piece :=
  [.mark 123, .text (ascii "not-after"), .mark 58, .num e.na, .mark 44, .text (ascii "not-before"), .mark 58,
   .num e.nb, .mark 44, .text (ascii "token-key"), .mark 58, .text (b64 e.key), .mark 44,
   .text (ascii "token-type"), .mark 58, .num e.kind, .mark 125]

theorem kind_lt {v k} (h : kind v = some k) : v < 2 ^ 16 := by
  have := List.find?_some h
  have m := List.mem_of_find?_eq_some h
  obtain rfl : k.value = v := by simpa using this
  revert k; decide

theorem lex_entry {e : Entry} (he : e.WF) (k o r) :
    (e.json ++ r).foldl lexStep ⟨0, k, [], o⟩ = r.foldl lexStep ⟨0, k, [], o ++ entryPieces e⟩ := by
  obtain ⟨⟨_, hk, -⟩, -, h1, h2⟩ := he
  have := kind_lt hk
  have j : e.json ++ r = 123#8 :: (str (ascii "not-after") ++ 58#8 :: (decimal e.na ++ 44#8 ::
      (str (ascii "not-before") ++ 58#8 :: (decimal e.nb ++ 44#8 :: (str (ascii "token-key") ++ 58#8 ::
      (str (b64 e.key) ++ 44#8 :: (str (ascii "token-type") ++ 58#8 :: (decimal e.kind ++ 125#8 :: r)))))))) := by
    rw [show str (b64 e.key) = 34#8 :: b64 e.key ++ [34#8] by rw [str, escape_safe (safe_b64 _)], Entry.json,
      show ascii "{\"not-after\":" = 123#8 :: str (ascii "not-after") ++ [58#8] by decide,
      show ascii ",\"not-before\":" = 44#8 :: str (ascii "not-before") ++ [58#8] by decide,
      show ascii ",\"token-key\":\"" = 44#8 :: str (ascii "token-key") ++ [58#8, 34#8] by decide,
      show ascii "\",\"token-type\":" = 34#8 :: 44#8 :: str (ascii "token-type") ++ [58#8] by decide,
      show ascii "}" = [125#8] by decide]
    simp
  rw [j, lex_mark _ (by decide), lex_str _ (by decide), lex_mark _ (by decide), lex_num h2 _ (by decide),
    lex_str _ (by decide), lex_mark _ (by decide), lex_num (by omega) _ (by decide), lex_str _ (by decide),
    lex_mark _ (by decide), lex_str _ fun c hc => (safe_b64 _ c hc).1.le, lex_mark _ (by decide),
    lex_str _ (by decide), lex_mark _ (by decide), lex_num (by omega) _ (by decide)]
  simp [entryPieces]

/-- The entries after the first. -/
def morePieces (l : List Entry) : List Piece := l.flatMap fun e => .mark 44 :: entryPieces e

def listPieces : List Entry → List Piece
  | [] => []
  | e :: l => entryPieces e ++ morePieces l

theorem lex_entries (l : List Entry) (h : ∀ e ∈ l, e.WF) (k o r) :
    ((ascii ",").intercalate (l.map Entry.json) ++ r).foldl lexStep ⟨0, k, [], o⟩ =
      r.foldl lexStep ⟨0, k, [], o ++ listPieces l⟩ := by
  induction l generalizing o with
  | nil => simp [listPieces]
  | cons e l ih =>
    cases l with
    | nil => simpa [listPieces, morePieces] using lex_entry (h e (by simp)) k o r
    | cons e' l =>
      have := ih (fun e he => h e (by simp [he])) (o ++ entryPieces e ++ [.mark 44])
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, List.append_assoc, List.append_assoc,
        lex_entry (h e (by simp)), show ascii "," = [44#8] from rfl, List.singleton_append, lex_mark _ (by decide)]
      simpa [listPieces, morePieces, show ascii "," = [44#8] from rfl] using this

def pieces (d : Directory) : List Piece :=
  [.mark 123, .text (ascii "issuer-request-uri"), .mark 58, .text d.uri, .mark 44, .text (ascii "token-keys"),
   .mark 58, .mark 91] ++ listPieces d.keys ++ [.mark 93, .mark 125]

theorem lex_json {d : Directory} (h : d.WF) : lex d.json = some (pieces d) := by
  have j : d.json = 123#8 :: (str (ascii "issuer-request-uri") ++ 58#8 :: (str d.uri ++ 44#8 ::
      (str (ascii "token-keys") ++ 58#8 :: 91#8 :: ((ascii ",").intercalate (d.keys.map Entry.json) ++
        [93#8, 125#8])))) := by
    rw [Directory.json,
      show ascii "{\"issuer-request-uri\":\"" = 123#8 :: str (ascii "issuer-request-uri") ++ [58#8, 34#8] by decide,
      show ascii "\",\"token-keys\":[" = 34#8 :: 44#8 :: str (ascii "token-keys") ++ [58#8, 91#8] by decide,
      show ascii "]}" = [93#8, 125#8] by decide, show str d.uri = 34#8 :: escape d.uri ++ [34#8] from rfl]
    simp
  unfold lex
  rw [j, lex_mark _ (by decide), lex_str _ (by decide), lex_mark _ (by decide), lex_str _ fun c hc => (h.1 c hc).1.le,
    lex_mark _ (by decide), lex_str _ (by decide), lex_mark _ (by decide), lex_mark _ (by decide),
    lex_entries _ h.2.2, lex_mark _ (by decide), lex_mark _ (by decide)]
  simp [lexStep, between, isWord, pieces]

/-! ### The parser on those pieces -/

theorem parse_entry {e : Entry} (he : e.WF) {n} (hn : n ≤ 1) (i u a b c d ks)
    (hl : List.length ks < 1024) :
    (entryPieces e).foldl parseStep ⟨n, [123, 91], 2, i, u, true, a, b, c, d, ks⟩ =
      ⟨5, [123, 91], 2, 3, u, true, .num e.kind, .text (b64 e.key), .num e.nb, .num e.na, ks ++ [e]⟩ := by
  have n1 : nameOf (ascii "not-after") = 6 := by decide
  have n2 : nameOf (ascii "not-before") = 5 := by decide
  have n3 : nameOf (ascii "token-key") = 4 := by decide
  have n4 : nameOf (ascii "token-type") = 3 := by decide
  have u : unb64 (b64 e.key) = some e.key := (decodeBy_eq_some fun _ _ _ _ h => b64_injective h).2 ⟨trivial, rfl⟩
  obtain ⟨k, hk, -⟩ := he.1
  simp [entryPieces, parseStep, onMark, onText, onScalar, enter, scalar, value, inEntry, entryValue, close, leave,
    endEntry, known, entry, Field.isAbsent, n1, n2, n3, n4, u, hk, he, hn, hl]

theorem parse_more (l : List Entry) (h : ∀ e ∈ l, e.WF) (i u a b c d ks)
    (hl : List.length ks + l.length ≤ 1024) : ∃ i' a' b' c' d',
    (morePieces l).foldl parseStep ⟨5, [123, 91], 2, i, u, true, a, b, c, d, ks⟩ =
      ⟨5, [123, 91], 2, i', u, true, a', b', c', d', ks ++ l⟩ := by
  induction l generalizing i a b c d ks with
  | nil => exact ⟨_, _, _, _, _, by simp [morePieces]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons e l ih =>
    simp only [List.length_cons] at hl
    obtain ⟨i', a', b', c', d', r⟩ := ih (fun e he => h e (by simp [he])) 3 (.num e.kind) (.text (b64 e.key))
      (.num e.nb) (.num e.na) (ks ++ [e]) (by simp; omega)
    refine ⟨i', a', b', c', d', ?_⟩
    simp only [morePieces, List.flatMap_cons, List.foldl_append, List.foldl_cons] at r ⊢
    rw [show parseStep ⟨5, [123, 91], 2, i, u, true, a, b, c, d, ks⟩ (.mark 44) =
      ⟨0, [123, 91], 2, i, u, true, a, b, c, d, ks⟩ by simp [parseStep, onMark],
      parse_entry (h e (by simp)) (by decide) _ _ _ _ _ _ _ (by omega), r]
    simp

theorem parse_pieces {d : Directory} (h : d.WF) : parse (pieces d) = some d := by
  have n1 : nameOf (ascii "issuer-request-uri") = 1 := by decide
  have n2 : nameOf (ascii "token-keys") = 2 := by decide
  obtain ⟨n, hn, i, a, b, c, e, r⟩ : ∃ n, (n = 1 ∨ n = 5) ∧ ∃ i a b c e, (listPieces d.keys).foldl parseStep
      ⟨1, [123, 91], 2, 0, .text d.uri, true, .absent, .absent, .absent, .absent, []⟩ =
      ⟨n, [123, 91], 2, i, .text d.uri, true, a, b, c, e, d.keys⟩ := by
    obtain ⟨-, h1, h2⟩ := h
    generalize d.keys = l at *
    cases l with
    | nil => exact ⟨1, .inl rfl, _, _, _, _, _, rfl⟩
    | cons e l =>
      refine ⟨5, .inr rfl, ?_⟩
      rw [listPieces, List.foldl_append, parse_entry (h2 e (by simp)) le_rfl _ _ _ _ _ _ _ (by decide)]
      exact parse_more l (fun e he => h2 e (by simp [he])) _ _ _ _ _ _ _ (by simpa [add_comm] using h1)
  unfold parse pieces
  rw [List.foldl_append, List.foldl_append, show List.foldl parseStep start _ =
    ⟨1, [123, 91], 2, 0, .text d.uri, true, .absent, .absent, .absent, .absent, []⟩ by
      simp [start, parseStep, onMark, onText, enter, scalar, value, outerValue, Field.isAbsent, n1, n2], r]
  rcases hn with rfl | rfl <;> simpa [parseStep, onMark, close, leave, inEntry, finish] using h.1

theorem zip_tail_append (a : List Piece) (y : Piece) (r : List Piece) :
    (a ++ y :: r).zip (a ++ y :: r).tail = a.zip (a.tail ++ [y]) ++ (y :: r).zip r := by
  induction a with
  | nil => rfl
  | cons x a ih => cases a <;> simp_all

theorem names_entry (e : Entry) (y : Piece) (x) :
    ((entryPieces e).zip ((entryPieces e).tail ++ [y])).foldlM namesStep x = some x := by
  have a : ∀ s ∈ [ascii "not-after", ascii "not-before", ascii "token-key", ascii "token-type"],
    (∀ c ∈ s, 31 < c.toNat ∧ c.toNat < 127) ∧ lower s = s := by decide
  have b : [ascii "not-after", ascii "not-before", ascii "token-key", ascii "token-type"].Pairwise (· ≠ ·) := by decide
  simp only [List.forall_mem_cons, List.pairwise_cons] at a b
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, -⟩ := a
  obtain ⟨⟨b1, b2, b3, -⟩, ⟨b4, b5, -⟩, ⟨b6, -⟩, -⟩ := b
  simp [entryPieces, namesStep, a2, a4, a6, a8, b1.symm, b2.symm, b3.symm, b4.symm, b5.symm, b6.symm, eq_true a1,
    eq_true a3, eq_true a5, eq_true a7]

theorem names_more (l : List Entry) (r x) :
    ((morePieces l ++ .mark 93 :: r).zip (morePieces l ++ .mark 93 :: r).tail).foldlM namesStep x =
      ((Piece.mark 93 :: r).zip r).foldlM namesStep x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨y, t, h⟩ : ∃ y t, morePieces l ++ .mark 93 :: r = y :: t := List.exists_cons_of_ne_nil (by simp)
    have : morePieces (e :: l) ++ .mark 93 :: r = [.mark 44] ++ .mark 123 :: ((entryPieces e).tail ++ y :: t) := by
      rw [← h]; simp [morePieces, entryPieces]
    rw [this, zip_tail_append, List.foldlM_append]
    have e2 := zip_tail_append (entryPieces e) y t
    rw [show (entryPieces e ++ y :: t).tail = (entryPieces e).tail ++ y :: t from rfl,
      show entryPieces e ++ y :: t = .mark 123 :: ((entryPieces e).tail ++ y :: t) from rfl] at e2
    rw [e2]
    simp only [h, List.tail_cons] at ih
    simp [namesStep, List.foldlM_append, names_entry, ih]

theorem distinct_pieces (d : Directory) : distinct (pieces d) = true := by
  have a : ∀ s ∈ [ascii "issuer-request-uri", ascii "token-keys"], (∀ c ∈ s, 31 < c.toNat ∧ c.toNat < 127) ∧ lower s = s := by decide
  have b : ascii "token-keys" ≠ ascii "issuer-request-uri" := by decide
  simp only [List.forall_mem_cons] at a
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := a
  have m : ∀ x, ((listPieces d.keys ++ [Piece.mark 93, .mark 125]).zip
      (listPieces d.keys ++ [Piece.mark 93, .mark 125]).tail).foldlM namesStep x = namesStep x (.mark 93, .mark 125) := by
    intro x
    cases d.keys with
    | nil => simp [listPieces]
    | cons e l =>
      obtain ⟨y, t, h⟩ : ∃ y t, morePieces l ++ [.mark 93, .mark 125] = y :: t := List.exists_cons_of_ne_nil (by simp)
      have := names_more l [.mark 125] x
      rw [listPieces, List.append_assoc, h, zip_tail_append, List.foldlM_append, names_entry]
      rw [h] at this
      simpa using this
  obtain ⟨y, t, h⟩ : ∃ y t, listPieces d.keys ++ [.mark 93, .mark 125] = y :: t := List.exists_cons_of_ne_nil (by simp)
  rw [h] at m
  rw [distinct, pieces, List.append_assoc, h, zip_tail_append, List.foldlM_append]
  simp only [List.tail_cons] at m
  simp [namesStep, a2, a4, b, eq_true a1, eq_true a3, m]

theorem isUtf8_ascii {t : Bytes} (h : ∀ c ∈ t, c.toNat < 128) : isUtf8 t = true := by
  have : t.foldl utf8Step (some (0, 0x80, 0xbf)) = some (0, 0x80, 0xbf) :=
    List.foldlRecOn t utf8Step (motive := (· = some (0, 0x80, 0xbf))) rfl fun s hs c hc => by
      simp [hs, utf8Step, lead, h c hc]
  rw [isUtf8, this]; rfl

theorem json_ascii {d : Directory} (h : d.WF) : ∀ c ∈ d.json, c.toNat < 128 := by
  have s : ∀ {l : Bytes}, (∀ c ∈ l, Safe c) → ∀ c ∈ l, c.toNat < 128 := fun h c hc => by have := (h c hc).2.1; omega
  have e : ∀ e : Entry, ∀ c ∈ e.json, c.toNat < 128 := fun e => by
    simp only [Entry.json, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide, s (safe_decimal _)⟩, by decide⟩, s (safe_decimal _)⟩, by decide⟩, s (safe_b64 _)⟩,
      by decide⟩, s (safe_decimal _)⟩, by decide⟩
  simp only [Directory.json, List.forall_mem_append]
  refine ⟨⟨⟨⟨by decide, fun c hc => ?_⟩, by decide⟩, fun c hc => ?_⟩, by decide⟩
  · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
    have := (h.1 x hx).2
    split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · rcases hc with rfl | rfl
      · decide
      · omega
    · subst hc; omega
  · revert c
    generalize d.keys = l
    induction l with
    | nil => nofun
    | cons x l ih =>
      cases l with
      | nil => simpa using e x
      | cons y l =>
        rw [List.map_cons, List.map_cons, List.intercalate_cons_cons]
        simp only [List.forall_mem_append]
        exact ⟨⟨e x, by decide⟩, ih⟩

end Json

theorem readDirectory_wf {t d} (h : readDirectory t = some d) : d.WF ∧ t.length ≤ 65536 := by
  unfold readDirectory at h
  split_ifs at h with c
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨Json.parse_wf (Option.filter_eq_some_iff.1 h).1, c.1⟩

theorem readDirectory_json {d : Directory} (h : d.WF) (hl : d.json.length ≤ 65536) :
    readDirectory d.json = some d := by
  rw [readDirectory, if_pos ⟨hl, Json.isUtf8_ascii (Json.json_ascii h)⟩, Json.lex_json h]
  simp [Json.parse_pieces h, Json.distinct_pieces]

end Sylvanite.Tok
