import NistP.Edge.Core
/-! # Programs as text, for tests and for reading -/
namespace NistP.Edge

def Ty.text (t : Ty) : String := s!"{if t.signed then "i" else "u"}{t.bits}{if t.wraps == t.signed then "'" else ""}"
def Op.text (o : Op) : String := ((reprStr o).splitOn ".").getLast!

/-- Exact, with a parenthesis for each node. -/
def Code.exact : Code → String
  | .unset => "unset" | .num n => toString n | .fn f => s!"(fn {f})" | .glob g => s!"(glob {g})" | .get x => s!"(get {x})"
  | .set x e => s!"(set {x} {e.exact})"
  | .bin o t a b => s!"({o.text} {t.text} {a.exact} {b.exact})"
  | .cast s t a => s!"(cast {s.text} {t.text} {a.exact})"
  | .step n t p i => s!"(step {n} {t.text} {p.exact} {i.exact})"
  | .narrow p n => s!"(narrow {p.exact} {n.exact})" | .span p => s!"(span {p.exact})"
  | .toInt p => s!"(toInt {p.exact})" | .toPtr p => s!"(toPtr {p.exact})"
  | .load n p => s!"(load {n} {p.exact})" | .store n p v => s!"(store {n} {p.exact} {v.exact})" | .probe n p => s!"(probe {n} {p.exact})"
  | .copy o d s n => s!"(copy {o} {d.exact} {s.exact} {n.exact})" | .fill d v n => s!"(fill {d.exact} {v.exact} {n.exact})"
  | .apart p n q k => s!"(apart {p.exact} {n.exact} {q.exact} {k.exact})" | .alloca n => s!"(alloca {n.exact})"
  | .scope x n a b => s!"(scope {x} {n.exact} {a}\n{b.exact})"
  | .seq a b => s!"(seq {a.exact}\n{b.exact})" | .ite c a b => s!"(ite {c.exact} {a.exact} {b.exact})"
  | .loop b n => s!"(loop {b.exact} {n.exact})" | .brk => "brk" | .cont => "cont" | .ret e => s!"(ret {e.exact})"
  | .call f a => s!"(call {f.exact} {a.exact})" | .nil => "nil" | .arg a r => s!"(arg {a.exact} {r.exact})" | .stop => "stop"

def Val.text : Val → String
  | .int n => toString n | .ptr p => s!"&{p.blk}[{p.lo},{p.hi})+{p.off}" | .fn f => f | .unset => "unset"

def Program.exact (P : Program) : String :=
  String.join (P.data.zipIdx.map fun (d, g) => s!"data {g} {d.1}" ++ String.join (d.2.map fun
    | .val n v => s!" {n}:{v.text}" | .pad n => s!" pad{n}") ++ "\n") ++
  String.join (P.funcs.map fun (f, F) => s!"func {f} {F.params} {F.vars}\n{F.body.exact}\n")

section
variable (var : Nat → String) (glob : Nat → String)
def Code.line : Code → String
  | .num n => if n < 1024 then toString n else "0x" ++ String.ofList (Nat.toDigits 16 n)
  | .fn f => f | .glob g => glob g | .get x => var x
  | .set x e => s!"{var x} := {e.line}"
  | .bin o t a b => s!"({a.line} {o.text}.{t.text} {b.line})"
  | .cast s t a => s!"({s.text}>{t.text}){a.line}"
  | .step n t p i => s!"({p.line} + {n}*{i.line}:{t.text})"
  | .narrow p n => s!"{p.line}[..{n.line}]" | .span p => s!"span {p.line}"
  | .toInt p => s!"toInt {p.line}" | .toPtr p => s!"toPtr {p.line}"
  | .load n p => s!"*{n} {p.line}" | .store n p v => s!"*{n} {p.line} := {v.line}" | .probe n p => s!"probe {n} {p.line}"
  | .copy o d s n => s!"copy {o} {d.line}, {s.line}, {n.line}" | .fill d v n => s!"fill {d.line}, {v.line}, {n.line}"
  | .apart p n q k => s!"apart {p.line}, {n.line}, {q.line}, {k.line}" | .alloca n => s!"alloca {n.line}"
  | .seq a b => s!"({a.line}; {b.line})" | .ite c a b => s!"({c.line} ? {a.line} : {b.line})"
  | .ret e => s!"return {e.line}" | .call f a => s!"{f.line}({a.line})" | .nil => ""
  | .arg a .nil => a.line | .arg a r => s!"{a.line}, {r.line}"
  | c => c.exact

def Code.lines (pad : String) : Code → String
  | .seq a b => a.lines pad ++ b.lines pad
  | .ite c a b => s!"{pad}if {c.line var glob}\n" ++ a.lines (pad ++ "  ") ++ (if b = .unset then "" else s!"{pad}else\n" ++ b.lines (pad ++ "  "))
  | .loop b n => s!"{pad}loop\n" ++ b.lines (pad ++ "  ") ++ (if n = .unset then "" else s!"{pad}next\n" ++ n.lines (pad ++ "  "))
  | .scope x n a b => s!"{pad}object {var x}: {n.line var glob} bytes, aligned to {a}\n" ++ b.lines pad ++ s!"{pad}end {var x}\n"
  | c => s!"{pad}{c.line var glob}\n"
end

/-- For people: variable number 3 of name x is x'3. -/
def Program.readable (P : Program) (vars : List (String × List String)) (data : List String) : String :=
  String.join (P.funcs.map fun (f, F) =>
    let v := ((vars.lookup f).getD []).toArray
    let var (x : Nat) := s!"{v.getD x ""}'{x}"
    s!"{f}({", ".intercalate ((List.range F.params).map var)}), {F.vars} variables\n" ++
      F.body.lines var (fun g => s!"{data.getD g ""}@{g}") "  " ++ "\n")

end NistP.Edge
