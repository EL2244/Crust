import Std.Data.HashMap
/-!
# Tokens of C

From a preprocessed file and the system headers (files whose names begin with `<`) to the tokens that the parser reads.
The only directive is `#include <x.h>`.  Text that compilers might read differently is rejected: trigraphs, digraphs,
splices, prefixes of literals.
-/
namespace NistP.Edge.C

inductive Kind | id | num | str | sign
  deriving DecidableEq, Repr, Inhabited

structure Tok where
  kind : Kind
  text : String
  space : Bool := false          -- white space before it
  sys : Bool := false            -- from a header of the system
  deriving Repr, Inhabited

def signs3 : List String := ["<<=", ">>=", "..."]
def signs2 : List String := ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "++", "--", "->", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="]
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The lines of a text as tokens. -/
def lex (text : String) (sys := false) : Except String (Array (Array Tok)) := do
  let a := text.toUTF8
  let n := a.size
  let ch (i : Nat) : Char := Char.ofNat (a[i]?.getD 0).toNat
  let cut (i j : Nat) : String := String.ofList ((List.range (j - i)).map fun k => ch (i + k))
  let upTo (i : Nat) (stop : Nat → Bool) : Nat := Id.run do
    for j in [i:n] do if stop j then return j
    return n
  for i in [0:n] do
    let c := a[i]!
    if c == 127 || c < 32 && c != 10 && c != 9 then throw "unexpected character"      -- bytes above 127 are accepted in comments only
    if ch i == '?' && ch (i + 1) == '?' then throw "trigraph"
    if ch i == '\\' then throw "backslash"
  let mut lines := #[]
  let mut line : Array Tok := #[]
  let mut space := true
  let mut i := 0
  for _ in [0:n] do
    if i ≥ n then break
    let c := ch i
    if c == '\n' then lines := lines.push line; line := #[]; space := true; i := i + 1
    else if c == ' ' || c == '\t' then space := true; i := i + 1
    else if c == '/' && (ch (i + 1) == '*' || ch (i + 1) == '/') then
      let j := if ch (i + 1) == '/' then upTo i (ch · == '\n') else upTo (i + 2) (fun j => ch j == '*' && ch (j + 1) == '/') + 2
      if j > n then throw "comment"
      space := true; i := j
    else
      let (kind, j) ←
        if c.isDigit || c == '.' && (ch (i + 1)).isDigit then
          pure (Kind.num, upTo i fun j => !(isWord (ch j) || ch j == '.' || "+-".contains (ch j) && "eEpP".contains (ch (j - 1))))
        else if isWord c then pure (.id, upTo i fun j => !isWord (ch j))
        else if c == '"' then
          let j := upTo (i + 1) fun j => ch j == '"' || ch j == '\n' || (ch j).toNat > 127
          unless ch j == '"' do throw "literal"
          pure (.str, j + 1)
        else if signs3.contains (cut i (i + 3)) then pure (.sign, i + 3)
        else if ["<:", ":>", "<%", "%>", "%:", ".."].contains (cut i (i + 2)) then throw "digraph"
        else if signs2.contains (cut i (i + 2)) then pure (.sign, i + 2)
        else if "()[]{};,.:?~!#<>=+-*/%&|^".contains c then pure (.sign, i + 1)
        else throw s!"unexpected character {c}"
      if (kind == .id || kind == .num) && ch j == '"' then throw "prefix of a literal"
      line := line.push { kind, text := cut i j, space, sys }
      space := false; i := j
  unless line.isEmpty do throw "no newline at the end"
  pure lines

def keywords : List String :=
  ["alignas", "alignof", "asm", "auto", "bool", "break", "case", "char", "const", "constexpr", "continue", "default", "defined", "do", "double",
   "else", "enum", "extern", "false", "float", "for", "goto", "if", "inline", "int", "long", "nullptr", "register", "restrict", "return",
   "short", "signed", "sizeof", "static", "static_assert", "struct", "switch", "thread_local", "true", "typedef", "typeof",
   "typeof_unqual", "union", "unsigned", "void", "volatile", "while"]

/-- Names that belong to the compiler or to its headers. -/
def reserved (s : String) : Bool :=
  keywords.contains s || s.startsWith "_" ||
  ["linux", "unix", "i386", "sun", "WIN32", "WIN64", "WINNT", "NULL", "offsetof", "assert", "errno", "alloca", "main", "bzero", "bcopy", "bcmp",
   "unreachable"].contains s ||
  ["INT", "UINT", "SIZE_", "PTRDIFF_", "SIG_", "WCHAR_", "WINT_", "TARGET_"].any (s.startsWith ·) ||
  s.endsWith "_t" || ["memcpy", "memset", "memcmp", "memmove", "strlen", "strcmp"].contains s

/-- Names that are reserved at file scope for future versions of the system headers. -/
def reservedAtTop (s : String) : Bool := reserved s || ["str", "mem", "wcs", "is", "to"].any fun p => s.startsWith p && (s.drop p.length).front.isLower

def spell (l : List Tok) : String := String.join (l.zipIdx.map fun (t, i) => (if t.space && i > 0 then " " else "") ++ t.text)

/-- The value of a number, whether it is written in decimal, and its suffix. -/
def number (s : String) : Option (Nat × Bool × String) := do
  let (base, digits) := if s.startsWith "0x" then (16, (s.drop 2).toString) else (if s.startsWith "0" then 8 else 10, s)
  let value (c : Char) := if c.isDigit then c.toNat - 48 else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87 else 99
  let (d, suffix) := digits.toList.span (value · < base)
  if d.isEmpty then none
  let suffix := String.ofList suffix
  unless ["", "u"].contains suffix do none
  pure (d.foldl (fun x c => x * base + value c) 0, base == 10, suffix)

/-- The tokens of `<builtin.h>` and of the first file, in which a header stands where it is first included. -/
def tokens (files : List (String × String)) : Except String (Array Tok) := do
  let header (n : String) : Except String (Array Tok) := do
    let some t := files.tail.lookup n | throw s!"no header {n}"
    pure (← (lex t true).mapError (s!"{n}: {·}")).flatten
  let some (_, first) := files.head? | throw "no file"
  let mut out ← header "<builtin.h>"
  let mut seen := ["<builtin.h>"]
  for line in ← lex first do
    if line[0]?.any (·.text == "#") then
      let n := spell (line.toList.drop 2)
      unless line[1]?.any (·.text == "include") do throw s!"the directive {spell line.toList}"
      unless seen.contains n do out := out ++ (← header n); seen := n :: seen
    else out := out ++ line
  pure out

end NistP.Edge.C
