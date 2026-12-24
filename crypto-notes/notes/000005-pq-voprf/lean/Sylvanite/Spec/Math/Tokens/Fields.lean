import Sylvanite.Spec.Tokens.Base64
/-! A model of the lexical part of auth.rs: header fields as lists of parameters. -/
namespace Sylvanite.Tok.Auth

def blank (c : Byte) : Bool := c = 32#8 || c = 9#8
def trimStart (s : Bytes) : Bytes := s.dropWhile blank
def trimEnd (s : Bytes) : Bytes := s.rdropWhile blank
def span (s : Bytes) (a b : Byte) : ℕ := (s.takeWhile fun c => c ≠ a ∧ c ≠ b).length

structure Cut where
  out : List Bytes
  part : Bytes
  (quoted escaped : Bool)

def Cut.step (x : Cut) (c : Byte) : Cut :=
  let q := x.quoted != (c = 34#8 && !x.escaped)
  let e := c = 92#8 && q && !x.escaped
  if c = 44#8 ∧ x.quoted = false then ⟨x.out ++ [x.part], [], q, e⟩ else ⟨x.out, x.part ++ [c], q, e⟩

def elements (s : Bytes) : List Bytes :=
  let x := s.foldl Cut.step ⟨[], [], false, false⟩
  x.out ++ [x.part]

inductive Slot
  | absent
  | one (v : Bytes)
  | many

structure Params where
  (challenge tokenKey maxAge extensions token : Slot)

def noParams : Params := ⟨.absent, .absent, .absent, .absent, .absent⟩

def Slot.fill : Slot → Bytes → Slot
  | .absent, v => .one v
  | _, _ => .many

def unquote (v : Bytes) : Bytes :=
  if 2 ≤ v.length ∧ v.head? = some 34#8 ∧ v.getLast? = some 34#8 then v.tail.dropLast else v

def Params.set (p : Params) (name v : Bytes) : Params :=
  if name = ascii "challenge" then { p with challenge := p.challenge.fill v }
  else if name = ascii "token-key" then { p with tokenKey := p.tokenKey.fill v }
  else if name = ascii "max-age" then { p with maxAge := p.maxAge.fill v }
  else if name = ascii "extensions" then { p with extensions := p.extensions.fill v }
  else if name = ascii "token" then { p with token := p.token.fill v }
  else p

def Params.param (p : Params) (e : Bytes) : Params :=
  let n := span e 61#8 61#8
  if n < e.length then p.set (lower (trimEnd (e.take n))) (unquote (trimStart (e.drop (n + 1)))) else p

abbrev Items := List Params × Option Params

def element (x : Items) (raw : Bytes) : Items :=
  let e := trimEnd (trimStart raw)
  let n := span e 32#8 9#8
  let rest := trimStart (e.drop n)
  if e = [] then x
  else if span (e.take n) 61#8 61#8 = n ∧ rest.head? ≠ some 61#8 then
    (x.1 ++ x.2.toList, if lower (e.take n) = ascii "privatetoken" then some (noParams.param rest) else none)
  else (x.1, x.2.map (·.param e))

def items (field : Bytes) : List Params :=
  let x := (elements field).foldl element ([], none)
  x.1 ++ x.2.toList

end Sylvanite.Tok.Auth
