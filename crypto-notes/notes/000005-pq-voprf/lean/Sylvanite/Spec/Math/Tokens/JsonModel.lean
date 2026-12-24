import Sylvanite.Spec.Tokens.Text
/-! A model of the reader in json.rs. -/
namespace Sylvanite.Tok

/-- The value with this encoding among those that satisfy `P`. -/
noncomputable def decodeBy {α : Type} (P : α → Prop) (enc : α → Bytes) (b : Bytes) : Option α :=
  open Classical in if h : ∃ a, P a ∧ b = enc a then some h.choose else none

noncomputable def unb64 : Bytes → Option Bytes := decodeBy (fun _ => True) b64

namespace Json

def lead (c : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if c < 0x80 then some (0, 0x80, 0xbf) else if c < 0xc2 then none else if c < 0xe0 then some (1, 0x80, 0xbf)
  else if c < 0xf0 then some (2, if c = 0xe0 then 0xa0 else 0x80, if c = 0xed then 0x9f else 0xbf)
  else if c < 0xf5 then some (3, if c = 0xf0 then 0x90 else 0x80, if c = 0xf4 then 0x8f else 0xbf) else none

def utf8Step (s : Option (ℕ × ℕ × ℕ)) (c : Byte) : Option (ℕ × ℕ × ℕ) :=
  s.bind fun s => if s.1 = 0 then lead c.toNat else
    if s.2.1 ≤ c.toNat ∧ c.toNat ≤ s.2.2 then some (s.1 - 1, 0x80, 0xbf) else none

def isUtf8 (t : Bytes) : Bool := (t.foldl utf8Step (some (0, 0x80, 0xbf))).any (·.1 = 0)

def numberStep (s : ℕ) (b : Byte) : ℕ :=
  let c := b.toNat
  if 48 ≤ c ∧ c ≤ 57 then
    if s ≤ 1 then (if c = 48 then 2 else 3) else if s = 3 then 3 else if s = 4 ∨ s = 5 then 5
    else if 6 ≤ s ∧ s ≤ 8 then 8 else 9
  else if c = 45 ∧ s = 0 then 1 else if (c = 45 ∨ c = 43) ∧ s = 6 then 7
  else if c = 46 ∧ (s = 2 ∨ s = 3) then 4 else if (c = 101 ∨ c = 69) ∧ (s = 2 ∨ s = 3 ∨ s = 5) then 6 else 9

def isNumber (w : Bytes) : Bool := w.foldl numberStep 0 ∈ [2, 3, 5, 8]

inductive Piece
  | mark (c : ℕ)
  | text (s : Bytes)
  | num (n : ℕ)
  | other

structure Lexer where
  (mode code : ℕ)
  text : Bytes
  out : List Piece

def isWord (c : ℕ) : Bool := (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 122) ∨ c = 69 ∨ c = 43 ∨ c = 45 ∨ c = 46

def endWord (x : Lexer) : Lexer :=
  if isNumber x.text then ⟨0, x.code, [], x.out ++ [(parseDecimal x.text).elim .other .num]⟩
  else if x.text = ascii "true" ∨ x.text = ascii "false" ∨ x.text = ascii "null" then ⟨0, x.code, [], x.out ++ [.other]⟩
  else ⟨8, x.code, [], x.out⟩

def between (x : Lexer) (b : Byte) : Lexer :=
  let c := b.toNat
  if c = 123 ∨ c = 125 ∨ c = 91 ∨ c = 93 ∨ c = 58 ∨ c = 44 then { x with out := x.out ++ [.mark c] }
  else if c = 34 then { x with mode := 2 }
  else if isWord c then { x with text := x.text ++ [b], mode := 1 }
  else if c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 then x else { x with mode := 8 }

def inWord (x : Lexer) (b : Byte) : Lexer :=
  if isWord b.toNat then { x with text := x.text ++ [b] }
  else if (endWord x).mode = 0 then between (endWord x) b else endWord x

def inString (x : Lexer) (b : Byte) : Lexer :=
  if b.toNat = 34 then ⟨0, x.code, [], x.out ++ [.text x.text]⟩ else if b.toNat = 92 then { x with mode := 3 }
  else if b.toNat < 32 then { x with mode := 8 } else { x with text := x.text ++ [b] }

def unescape (c : ℕ) : ℕ :=
  if c = 34 ∨ c = 92 ∨ c = 47 then c else if c = 98 then 8 else if c = 102 then 12 else if c = 110 then 10
  else if c = 114 then 13 else if c = 116 then 9 else 0

def inEscape (x : Lexer) (b : Byte) : Lexer :=
  if b.toNat = 117 then { x with code := 0, mode := 4 } else if unescape b.toNat = 0 then { x with mode := 8 }
  else { x with text := x.text ++ [BitVec.ofNat 8 (unescape b.toNat)], mode := 2 }

def digit (c : ℕ) : ℕ :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 102 then c - 87 else if 65 ≤ c ∧ c ≤ 70 then c - 55 else 16

def inCode (x : Lexer) (b : Byte) : Lexer :=
  if digit b.toNat = 16 then { x with mode := 8 } else
  let code := if x.code < 8 then 16 * x.code + digit b.toNat else 255
  if x.mode = 7 then { x with code := code, text := x.text ++ [BitVec.ofNat 8 code], mode := 2 }
  else { x with code := code, mode := x.mode + 1 }

def lexStep (x : Lexer) (b : Byte) : Lexer :=
  if x.mode = 0 then between x b else if x.mode = 1 then inWord x b else if x.mode = 2 then inString x b
  else if x.mode = 3 then inEscape x b else if x.mode ≤ 7 then inCode x b else x

def lex (t : Bytes) : Option (List Piece) :=
  let x := lexStep (t.foldl lexStep ⟨0, 0, [], []⟩) 32#8
  if x.mode = 0 then some x.out else none

inductive Field
  | absent
  | text (s : Bytes)
  | num (n : ℕ)
  | other

/-- The stack holds the innermost mark last. -/
structure Parser where
  next : ℕ
  stack : List ℕ
  (outer inner : ℕ)
  uri : Field
  listed : Bool
  (kind key nb na : Field)
  keys : List Entry

def nameOf (s : Bytes) : ℕ :=
  if s = ascii "issuer-request-uri" then 1 else if s = ascii "token-keys" then 2 else if s = ascii "token-type" then 3
  else if s = ascii "token-key" then 4 else if s = ascii "not-before" then 5 else if s = ascii "not-after" then 6 else 0

def inEntry (p : Parser) : Bool := p.stack.length = 3 ∧ p.outer = 2 ∧ p.stack[2]? = some 123

def Field.isAbsent : Field → Bool
  | .absent => true
  | _ => false

def entryValue (p : Parser) (f : Field) : Bool × Parser :=
  if p.inner = 3 then (p.kind.isAbsent, { p with kind := f }) else if p.inner = 4 then (p.key.isAbsent, { p with key := f })
  else if p.inner = 5 then (p.nb.isAbsent, { p with nb := f }) else if p.inner = 6 then (p.na.isAbsent, { p with na := f })
  else (true, p)

def outerValue (p : Parser) (f : Field) (mark : ℕ) : Bool × Parser :=
  if p.outer = 1 then (p.uri.isAbsent, { p with uri := f })
  else if p.outer = 2 then (mark = 91 && !p.listed, { p with listed := true }) else (true, p)

def value (p : Parser) (f : Field) (mark : ℕ) : Bool × Parser :=
  if p.stack.length = 0 then (mark = 123, p)
  else if p.stack.length = 1 then outerValue p f mark
  else if p.stack.length = 2 then
    (p.outer ≠ 2 ∨ mark = 123, { p with kind := .absent, key := .absent, nb := .absent, na := .absent })
  else if inEntry p then entryValue p f else (true, p)

def known : Field → Option ℕ
  | .num n => if (kind n).isSome then some n else none
  | _ => none

def typed : Field → Bool
  | .num n => n ≤ 0xffff
  | _ => false

open Classical in
noncomputable def entry (k : ℕ) : Field → Field → Field → Option Entry
  | .text t, .num a, .num b => (unb64 t).bind fun key => if (⟨k, key, a, b⟩ : Entry).WF then some ⟨k, key, a, b⟩ else none
  | _, _, _ => none

noncomputable def endEntry (p : Parser) : Bool × Parser :=
  match known p.kind with
  | none => (typed p.kind, p)
  | some k =>
    match entry k p.key p.nb p.na with
    | some e => if p.keys.length < 1024 then (true, { p with keys := p.keys ++ [e] }) else (false, p)
    | none => (false, p)

noncomputable def leave (p : Parser) : Parser :=
  let r := if inEntry p then endEntry p else (true, p)
  { r.2 with stack := p.stack.dropLast, next := if r.1 = false then 7 else if p.stack.length = 1 then 6 else 5 }

noncomputable def close (p : Parser) (opening : ℕ) : Parser :=
  if (p.next = 1 ∨ p.next = 3 ∨ p.next = 5) ∧ p.stack.getLast? = some opening then leave p else { p with next := 7 }

def enter (p : Parser) (mark : ℕ) : Parser :=
  if p.next ≤ 1 ∧ p.stack.length < 128 then
    let r := value p .other mark
    if r.1 then { r.2 with stack := p.stack ++ [mark], next := if mark = 123 then 3 else 1 } else { r.2 with next := 7 }
  else { p with next := 7 }

def scalar (p : Parser) (f : Field) : Parser :=
  { (value p f 0).2 with next := if (value p f 0).1 then 5 else 7 }

noncomputable def onMark (p : Parser) (c : ℕ) : Parser :=
  if c = 123 ∨ c = 91 then enter p c else if c = 125 then close p 123 else if c = 93 then close p 91
  else if c = 58 then { p with next := if p.next = 4 then 0 else 7 }
  else { p with next := if p.next ≠ 5 then 7 else if p.stack.getLast? = some 123 then 2 else 0 }

def onText (p : Parser) (s : Bytes) : Parser :=
  if p.next ≤ 1 then scalar p (.text s)
  else if p.next ≤ 3 then
    if p.stack.length = 1 then { p with outer := nameOf s, next := 4 }
    else if inEntry p then { p with inner := nameOf s, next := 4 } else { p with next := 4 }
  else { p with next := 7 }

def onScalar (p : Parser) (f : Field) : Parser := if p.next ≤ 1 then scalar p f else { p with next := 7 }

noncomputable def parseStep (p : Parser) : Piece → Parser
  | .mark c => onMark p c
  | .text s => onText p s
  | .num n => onScalar p (.num n)
  | .other => onScalar p .other

def start : Parser := ⟨0, [], 0, 0, .absent, false, .absent, .absent, .absent, .absent, []⟩

def finish (p : Parser) : Option Directory :=
  match p.uri with
  | .text uri => if p.next = 6 ∧ p.listed ∧ ∀ c ∈ uri, 32 < c.toNat ∧ c.toNat < 127 then some ⟨uri, p.keys⟩ else none
  | _ => none

noncomputable def parse (ps : List Piece) : Option Directory := finish (ps.foldl parseStep start)

/-- The names so far, in lower case, in the innermost open object or array and in those around it. A string before a
colon is a name; `none` refuses one that repeats, is not printable ASCII or is the 65th. -/
def namesStep (x : List Bytes × List (List Bytes)) : Piece × Piece → Option (List Bytes × List (List Bytes))
  | (.mark c, _) => some <| if c = 123 ∨ c = 91 then ([], x.1 :: x.2) else
      if c = 125 ∨ c = 93 then (match x.2 with | y :: r => (y, r) | [] => x) else x
  | (.text s, .mark 58) =>
    if (∀ c ∈ s, 31 < c.toNat ∧ c.toNat < 127) ∧ x.1.length < 64 ∧ lower s ∉ x.1 then some (x.1 ++ [lower s], x.2) else none
  | _ => some x

def distinct (ps : List Piece) : Bool := ((ps.zip ps.tail).foldlM namesStep ([], [])).isSome

end Json

/-- The directory that a text holds. -/
noncomputable def readDirectory (t : Bytes) : Option Directory :=
  if t.length ≤ 65536 ∧ Json.isUtf8 t then
    (Json.lex t).bind fun ps => (Json.parse ps).filter fun _ => Json.distinct ps
  else none

end Sylvanite.Tok
