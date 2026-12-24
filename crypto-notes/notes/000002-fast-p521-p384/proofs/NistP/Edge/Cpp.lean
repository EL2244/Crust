import Std.Data.HashMap
/-!
# Tokens and the preprocessor of C

From named files and a list of switches to the tokens that the parser reads.  A switch is `NAME`, `NAME=text`,
`!NAME` (known not to be defined) or `__has_builtin(x)`, `__has_attribute(x)` (answered with yes).  Files whose names begin
with `<` stand for the headers of the system.  What compilers might read otherwise is refused: trigraphs, digraphs,
splices inside tokens or comments, prefixes of literals, tests of names that neither the text nor the switches settle.
-/
namespace NistP.Edge.C

inductive Kind | id | num | str | chr | sign
  deriving DecidableEq, Repr, Inhabited

structure Tok where
  kind : Kind
  text : String
  space : Bool := false          -- white space before it
  sys : Bool := false            -- from a header of the system
  hide : List String := []       -- macros that are not expanded again
  deriving Repr, Inhabited

def Tok.is (t : Tok) (s : String) : Bool := t.kind == .sign && t.text == s

def signs3 : List String := ["<<=", ">>=", "..."]
def signs2 : List String := ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "++", "--", "->", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "##"]
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- No control character but newline and tab, and no ??, with which trigraphs begin -/
def printable : List Char → Bool
  | [] => true
  | c :: r => !(c.toNat == 127 || c.toNat < 32 && c != '\n' && c != '\t' || c == '?' && r.head? == some c) && printable r

/-- The lines of a text as tokens. -/
def lex (text : String) (sys := false) : Except String (Array (Array Tok)) := do
  let a := text.toUTF8
  let n := a.size
  let ch (i : Nat) : Char := Char.ofNat (a[i]?.getD 0).toNat
  let cut (i j : Nat) : String := String.ofList ((List.range (j - i)).map fun k => ch (i + k))
  let upTo (i : Nat) (stop : Nat → Bool) : Nat := Id.run do
    for j in [i:n] do if stop j then return j
    return n
  unless printable text.toList do throw "unexpected character or trigraph"
  let mut lines := #[]
  let mut line : Array Tok := #[]
  let mut space := true
  let mut i := 0
  for _ in [0:n] do
    if i ≥ n then break
    let c := ch i
    if c == '\n' then lines := lines.push line; line := #[]; space := true; i := i + 1
    else if c == ' ' || c == '\t' then space := true; i := i + 1
    else if c == '\\' then
      unless ch (i + 1) == '\n' && i > 0 && ch (i - 1) == ' ' && i + 2 < n do throw "backslash"
      i := i + 2
    else if c == '/' && (ch (i + 1) == '*' || ch (i + 1) == '/') then
      let j := if ch (i + 1) == '/' then upTo i (ch · == '\n') else upTo (i + 2) (fun j => ch j == '*' && ch (j + 1) == '/') + 2
      if j > n || upTo i (fun k => k ≥ j || ch k == '\\') < j then throw "comment"
      space := true; i := j
    else
      let (kind, j) ←
        if c.isDigit || c == '.' && (ch (i + 1)).isDigit then
          pure (Kind.num, upTo i fun j => !(isWord (ch j) || ch j == '.' || "+-".contains (ch j) && "eEpP".contains (ch (j - 1))))
        else if isWord c then pure (.id, upTo i fun j => !isWord (ch j))
        else if c == '"' || c == '\'' then
          let mut j := i + 1
          for _ in [i:n] do
            if ch j == c || j ≥ n then break
            if ch j == '\n' || ch j == '\\' && ch (j + 1) == '\n' || (ch j).toNat > 127 then throw "literal"
            j := j + if ch j == '\\' then 2 else 1
          if j ≥ n then throw "literal"
          pure (if c == '"' then .str else .chr, j + 1)
        else if signs3.contains (cut i (i + 3)) then pure (.sign, i + 3)
        else if ["<:", ":>", "<%", "%>", "%:", ".."].contains (cut i (i + 2)) then throw "digraph"
        else if signs2.contains (cut i (i + 2)) then pure (.sign, i + 2)
        else if "()[]{};,.:?~!#<>=+-*/%&|^".contains c then pure (.sign, i + 1)
        else throw s!"unexpected character {c}"
      if (kind == .id || kind == .num) && (ch j == '"' || ch j == '\'') then throw "prefix of a literal"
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
  ["INT", "UINT", "SIZE_", "PTRDIFF_", "SIG_", "WCHAR_", "WINT_", "TARGET_", "bit_", "signature_"].any (s.startsWith ·) && !s.startsWith "bit_mask" ||
  s.endsWith "_t" || ["xgetbv", "__edge_constant_p", "memcpy", "memset", "memcmp", "memmove", "strlen", "strcmp"].contains s

/-- Names that the headers of the system may define in the future, at the level of files. -/
def reservedAtTop (s : String) : Bool := reserved s || ["str", "mem", "wcs", "is", "to"].any fun p => s.startsWith p && (s.drop p.length).front.isLower

structure Macro where
  params : Option (List String)
  body : List Tok
  sys : Bool := false
  deriving Inhabited

abbrev Macros := Std.HashMap String Macro

def spell (l : List Tok) : String := String.join (l.zipIdx.map fun (t, i) => (if t.space && i > 0 then " " else "") ++ t.text)

def stringize (l : List Tok) : Except String Tok := do
  if l.any fun t => t.kind == .str || t.kind == .chr || t.sys || t.kind == .id && reserved t.text then throw "# of a literal or a reserved name"
  pure { kind := .str, text := "\"" ++ spell l ++ "\"" }

def paste (a b : Tok) : Except String Tok := do
  let [[t]] ← (·.toList.map (·.toList)) <$> lex (a.text ++ b.text ++ "\n") | throw "## gives no token"
  pure { t with space := a.space, sys := a.sys && b.sys, hide := a.hide.filter b.hide.contains }

/-- The arguments up to the closing parenthesis, that token, and what follows. -/
def arguments (l : List Tok) : Except String (List (List Tok) × Tok × List Tok) := do
  let mut args : Array (List Tok) := #[]
  let mut cur : Array Tok := #[]
  let mut depth := 0
  let mut rest := l
  for t in l do
    rest := rest.tail
    if depth == 0 && t.is ")" then return ((args.push cur.toList).toList, t, rest)
    if depth == 0 && t.is "," then args := args.push cur.toList; cur := #[]
    else
      if t.is "(" then depth := depth + 1
      if t.is ")" then depth := depth - 1
      cur := cur.push t
  throw "arguments of a macro"

/-- The body with the arguments put in; `full` expands an argument. -/
def substitute (full : List Tok → Except String (List Tok)) (m : Macro) (args : List (List Tok)) : Except String (List Tok) := do
  let arg (t : Tok) : Option (List Tok) := if t.kind == .id then ((m.params.getD []).zip args).lookup t.text else none
  let spaced (t : Tok) : List Tok → List Tok
    | u :: r => { u with space := t.space } :: r
    | [] => []
  let b := m.body.toArray
  let mut out : Array Tok := #[]
  let mut glue := false       -- the last token was ##
  let mut empty := false      -- what stands left of it is an empty argument
  let mut skip := false
  for i in [0:b.size] do
    let t := b[i]!
    if skip then skip := false; continue
    if t.is "##" then
      if i == 0 || i + 1 == b.size || glue then throw "##"
      glue := true; continue
    let joined := glue || b[i + 1]?.any (·.is "##")
    let piece ←
      if t.is "#" && m.params.isSome then
        let some a := b[i + 1]?.bind arg | throw "#"
        if glue || b[i + 2]?.any (·.is "##") then throw "# beside ##"
        skip := true
        pure [{ ← stringize a with space := t.space }]
      else match arg t with
        | some a => spaced t <$> if joined then pure a else full a
        | none => pure [t]
    match glue && !empty, piece, out.back? with
    | true, u :: r, some l => out := out.pop.push (← paste l u) ++ r
    | _, _, _ => out := out ++ piece
    empty := piece.isEmpty && (empty || !glue)
    glue := false
  pure out.toList

/-- With `top` a function-like macro may not end the text (it might be called across a directive). -/
def expandIn (ms : Macros) (top : Bool) : Nat → List Tok → Except String (Array Tok)
  | 0, _ => throw "macros are nested too deeply"
  | fuel + 1, l => do
    let mut out := #[]
    let mut todo := l
    for _ in [0:2 ^ 32] do
      let t :: rest := todo | return out
      let full (a : List Tok) := (·.toList) <$> expandIn ms false fuel a
      let mark (h : List String) (b : List Tok) := b.zipIdx.map fun (u, i) =>
        { u with hide := h ++ u.hide, space := if i == 0 then t.space else u.space }
      match if t.kind == .id && !t.hide.contains t.text then ms[t.text]? else none with
      | none => out := out.push t; todo := rest
      | some m =>
        match m.params, rest with
        | none, _ => todo := mark (t.text :: t.hide) (← substitute full m []) ++ rest
        | some _, [] => if top then throw s!"the macro {t.text} ends a text" else out := out.push t; todo := []
        | some ps, o :: more =>
          if !o.is "(" then out := out.push t; todo := rest; continue
          let (args, c, more) ← arguments more
          unless args.length == ps.length || ps.isEmpty && args.length == 1 && args.head!.isEmpty do throw s!"arguments of {t.text}"
          todo := mark (t.text :: t.hide.filter c.hide.contains) (← substitute full m args) ++ more
    throw "too long"

def expand (ms : Macros) (fuel : Nat) (l : List Tok) : Except String (Array Tok) := expandIn ms true fuel l

/-- The value of a number, whether it is written in decimal, and its suffix. -/
def number (s : String) : Option (Nat × Bool × String) := do
  let (base, digits) := if s.startsWith "0x" then (16, (s.drop 2).toString) else (if s.startsWith "0" then 8 else 10, s)
  let value (c : Char) := if c.isDigit then c.toNat - 48 else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87 else 99
  let (d, suffix) := digits.toList.span (value · < base)
  if d.isEmpty then none
  let suffix := String.ofList suffix
  unless ["", "u", "U", "l", "L", "ul", "UL", "ll", "LL", "ull", "ULL"].contains suffix do none
  pure (d.foldl (fun x c => x * base + value c) 0, base == 10, suffix.toLower)

/-- Conditions of `#if`: numbers below 2^31, `! && || == != < <= > >= +` and parentheses. -/
def condition : Nat → Nat → List Tok → Except String (Nat × List Tok)
  | 0, _, _ => throw "condition"
  | fuel + 1, level, l => do
    let levels := [["||"], ["&&"], ["==", "!="], ["<", "<=", ">", ">="], ["+"]]
    let some ops := levels[level]? | match l with
      | t :: r =>
        if t.is "!" then do let (x, r) ← condition fuel level r; pure ((x == 0).toNat, r)
        else if t.is "(" then do
          let (x, c :: r) ← condition fuel 0 r | throw "condition"
          if c.is ")" then pure (x, r) else throw "condition"
        else match t.kind, number t.text with
          | .num, some (x, _, _) => if x < 2 ^ 31 then pure (x, r) else throw "condition"
          | _, _ => throw s!"condition: {t.text}"
      | [] => throw "condition"
    let mut (x, r) ← condition fuel (level + 1) l
    for _ in l do
      let o :: r' := r | break
      unless o.kind == .sign && ops.contains o.text do break
      let (y, r') ← condition fuel (level + 1) r'
      x := if o.text == "+" then x + y else Bool.toNat <| match o.text with
        | "||" => x != 0 || y != 0 | "&&" => x != 0 && y != 0 | "==" => x == y | "!=" => x != y
        | "<" => x < y | "<=" => x ≤ y | ">" => x > y | _ => x ≥ y
      r := r'
    pure (x, r)

structure Pre where
  macros : Macros := {}
  out : Array Tok := #[]

def ownPrefixes : List String := ["FASTP_", "SHAKE256_", "SCHNORR_"]

section
variable (switches : List String)

/-- Whether a name is a macro; refused unless the text or the switches settle it. -/
def isDefined (ms : Macros) (t : Tok) : Except String Bool := do
  if !t.sys && ms[t.text]?.any (·.sys) then throw s!"{t.text} is a macro of the system"
  if ms.contains t.text || t.text.startsWith "__has_" && switches.contains t.text then return true
  unless t.kind == .id && (t.sys || ownPrefixes.any (t.text.startsWith ·) || switches.contains ("!" ++ t.text)) do
    throw s!"{t.text} may be defined"
  pure false

def holds (ms : Macros) (l : List Tok) : Except String Bool := do
  let bit (b : Bool) : Tok := { kind := .num, text := if b then "1" else "0" }
  let mut pre := #[]
  let mut rest := l
  for _ in l do
    match rest with
    | [] => break
    | t :: r =>
      if t.text == "defined" then
        match r with
        | o :: x :: c :: r' =>
          if o.is "(" then
            unless c.is ")" do throw "defined"
            pre := pre.push (bit (← isDefined switches ms x)); rest := r'
          else pre := pre.push (bit (← isDefined switches ms o)); rest := r.tail
        | [x] | [x, _] => pre := pre.push (bit (← isDefined switches ms x)); rest := r.tail
        | [] => throw "defined"
      else if t.text == "__has_builtin" || t.text == "__has_attribute" || t.text == "__has_feature" then
        let o :: x :: c :: r' := r | throw t.text
        let q := s!"{t.text}({x.text})"
        unless o.is "(" && c.is ")" && !ms.contains x.text && switches.contains t.text && (switches.contains q || switches.contains ("!" ++ q)) do throw q
        pre := pre.push (bit (switches.contains q)); rest := r'
      else if ms[t.text]?.any fun m => m.params.isSome || m.sys && !t.sys then throw s!"{t.text} in a condition"
      else pre := pre.push t; rest := r
  let ts ← (← expand ms 64 pre.toList).toList.mapM fun t => do
    if t.sys && !l.all (·.sys) then throw "condition"
    if t.kind != .id then return t
    if t.text == "defined" || (← isDefined switches ms t) then throw "condition"
    pure (bit false)
  let (x, []) ← condition 64 0 ts | throw "condition"
  pure (x != 0)

def define (ms : Macros) (name : Tok) (r : List Tok) (free : Bool) : Except String Macros := do
  unless name.kind == .id && (free || !reserved name.text) do throw s!"#define {name.text}"
  let m : Macro ← match r with
    | o :: r' =>
      if o.is "(" && !o.space then do
        let (ps, _, body) ← arguments r'
        let ps ← if ps.length == 1 && ps.head!.isEmpty then pure [] else ps.mapM fun
          | [p] => if p.kind == .id && !keywords.contains p.text then pure p.text else throw "parameter of a macro"
          | _ => throw "parameter of a macro"
        unless ps.eraseDups.length == ps.length do throw "parameter of a macro"
        pure ⟨some ps, body, name.sys⟩
      else if o.space then pure ⟨none, r, name.sys⟩ else throw "#define"
    | [] => pure ⟨none, [], name.sys⟩
  if let some old := ms[name.text]? then
    if old.sys != name.sys then throw s!"#define {name.text}"
    unless old.params == m.params && spell old.body == spell m.body do throw s!"{name.text} is defined twice"
  pure (ms.insert name.text m)

/-- One file; `files` are those that may be included. -/
def preprocess (files : List (String × Array (Array Tok))) : Nat → Array (Array Tok) → Pre → Except String Pre
  | 0, _, _ => throw "includes are nested too deeply"
  | fuel + 1, lines, s => do
    let mut s := s
    let mut text : Array Tok := #[]
    let mut opened : List (Bool × Bool × Bool) := []      -- active, a group was taken, #else was seen
    for line in lines.push #[{ kind := .sign, text := "#" }] do
      let active := opened.all (·.1)
      let some first := line[0]? | continue
      if !first.is "#" then
        if active then text := text ++ line
        continue
      unless text.isEmpty do
        let more ← expand s.macros 64 text.toList
        s := { s with out := s.out ++ more }
        text := #[]
      match (line.toList.drop 1).map (·.text), line.toList.drop 2 with
      | [], _ => pure ()
      | "if" :: _, r => opened := (← if active then (fun b => (b, b, false)) <$> holds switches s.macros r else pure (false, true, false)) :: opened
      | [d, _], [x] =>
        if d == "ifdef" || d == "ifndef" then
          let b ← if active then (· == (d == "ifdef")) <$> isDefined switches s.macros x else pure false
          opened := (b, b || !active, false) :: opened
        else if ["elif", "elifdef", "elifndef", "else", "endif"].contains d then throw s!"#{d}"
        else if !active then pure ()
        else if d == "define" then s := { s with macros := ← define s.macros x [] x.sys }
        else if d == "undef" then
          if (reserved x.text || s.macros[x.text]?.any (·.sys)) && !x.sys then throw "#undef"
          s := { s with macros := s.macros.erase x.text }
        else if d == "include" && x.kind == .str then
          -- files beside each other (the readings name each file once)
          let some f := files.lookup ((x.text.drop 1).dropEnd 1).toString | throw s!"no file {x.text}"
          s ← preprocess files fuel f s
        else throw s!"#{d}"
      | "elif" :: _, r =>
        let (_, done, false) :: o := opened | throw "#elif"
        let b ← if done then pure false else holds switches s.macros r
        opened := (b, done || b, false) :: o
      | ["else"], _ =>
        let (_, done, false) :: o := opened | throw "#else"
        opened := (!done, true, true) :: o
      | ["endif"], _ =>
        let _ :: o := opened | throw "#endif"
        opened := o
      | d :: w, r =>
        if ["else", "endif", "ifdef", "ifndef", "elifdef", "elifndef"].contains d then throw s!"#{d}"
        if !active then continue
        match d, w, r with
        | "define", _, x :: r => s := { s with macros := ← define s.macros x r x.sys }
        | "include", ["<", x, ".", "h", ">"], _ =>
          let some f := files.lookup s!"<{x}.h>" | throw s!"no header {x}.h"
          unless spell r == s!"<{x}.h>" do throw "#include"
          s ← preprocess files fuel f s
        | "pragma", "GCC" :: "diagnostic" :: _, _ | "pragma", "GCC" :: "visibility" :: _, _ => pure ()
        | _, _, _ => throw s!"#{d} {spell r}"
    unless opened.isEmpty do throw "#endif is missing"
    pure s

/-- Without the operator _Pragma, which is taken for diagnostics and unrolling only -/
def pragmas (all : Array Tok) : Except String (Array Tok) := do
  let mut out := #[]
  let mut skip := 0
  for i in [0:all.size] do
    if skip > 0 then skip := skip - 1
    else if all[i]!.text == "_Pragma" then
      unless all[i + 1]!.is "(" && (all[i + 2]!.text.startsWith "\"GCC diagnostic " || all[i + 2]!.text.startsWith "\"GCC unroll ") && all[i + 3]!.is ")" do throw "_Pragma"
      skip := 3
    else out := out.push all[i]!
  pure out

/-- A file with its name, as tokens -/
def lexed (f : String × String) : Except String (String × Array (Array Tok)) := do pure (f.1, ← (lex f.2 (f.1.startsWith "<")).mapError (f.1 ++ ": " ++ ·))

/-- The tokens of the first file, after `<builtin.h>` if that is among the files. -/
def tokens (files : List (String × Array (Array Tok))) : Except String (Array Tok) := do
  unless (files.map (·.1)).eraseDups.length == files.length do throw "two files of one name"
  if files.any fun f => (files.lookup s!"<{f.1}>").isSome then throw "a file has the name of a header of the system"
  let mut s : Pre := {}
  for d in switches do
    if d.startsWith "!" || d.startsWith "__has_" then continue
    let (x, v) := match d.splitOn "=" with
      | [x] => (x, "1")
      | x :: v => (x, "=".intercalate v)
      | [] => ("", "")
    let [body] ← (·.toList) <$> lex (" " ++ v ++ "\n") | throw "switch"
    s := { s with macros := ← define s.macros { kind := .id, text := x } body.toList true }
  if let some b := files.lookup "<builtin.h>" then s ← preprocess switches files 16 b s
  let some (_, first) := files.head? | throw "no file"
  pragmas (← preprocess switches files 16 first s).out.toList.toArray
end

end NistP.Edge.C
