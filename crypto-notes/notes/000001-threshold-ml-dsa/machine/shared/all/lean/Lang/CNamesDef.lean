import Lang.CToStmt
/-! The identifiers of the C text. The trees read objects by number and the text by name; Names says that both agree. -/
namespace Threshold.Lang.C

/-- What an identifier stands for: a variable, an array, its length, the end of a loop; a table, a function, a helper. -/
inductive Key
  | var (x : Nat) | arr (a : Nat) | len (a : Nat) | last (x : Nat)
  | tab (t : Ty) (data : Array Nat) | fn (f : Sig) (body : S) (res : Option (Ty × E)) | help (ret : Ty) (ps : List Ty) (body : E)
def Key.inner : Key → Bool | .tab .. | .fn .. | .help .. => false | _ => true
abbrev Ids := List (String × Key)

mutual
def E.ids : E → Ids
  | .lit _ => []
  | .var n _ x => [(n, .var x)]
  | .len n a => [(n, .len a)]
  | .get n _ a i => (n, .arr a) :: i.ids
  | .tab n t d i => (n, .tab t d) :: i.ids
  | .cast _ e | .not e => e.ids
  | .bin _ a b => a.ids ++ b.ids
  | .cond c a b => c.ids ++ a.ids ++ b.ids
  | .call n r ps body args => (n, .help r ps body) :: E.idsOf args
def E.idsOf : List E → Ids
  | [] => []
  | e :: es => e.ids ++ E.idsOf es
end
def Span.ids (y : Span) : Ids := (y.name, .arr y.a) :: y.off.ids ++ y.len.ids
def Obj.id (x : Obj) : String × Key := (x.name, .var x.x)
/-- The identifiers in the text of a statement; a call shows the name of the function only. -/
def S.ids : S → Ids
  | .skip | .ret => []
  | .seq a b => a.ids ++ b.ids
  | .set x _ e | .reveal x e => x.id :: e.ids
  | .put n _ a i _ e => (n, .arr a) :: i.ids ++ e.ids
  | .ite c a b => c.ids ++ a.ids ++ b.ids
  | .for i x lo hi last body => (i, .var x) :: last.toList.map (·, .last x) ++ lo.ids ++ hi.ids ++ body.ids
  | .call f body res dst args arrs => (f.name, .fn f body res) :: dst.toList.map (·.id) ++ E.idsOf args ++ arrs.flatMap (·.ids)
  | .xof _ y ys => y.ids ++ ys.flatMap (·.ids)
  | .reveals _ y z | .patch y z | .commit y z | .reply y z => y.ids ++ z.ids

/-- The parameters and local arrays, as params, proc and entry print them. -/
def declared (h : Head) : Ids :=
  (h.vars.take h.nargs).zipIdx.map (fun (v, x) => (name v.name, .var x)) ++
  (h.params ++ h.locals).zipIdx.map (fun (a, j) => (name a.name, .arr j)) ++
  (h.params.zipIdx.filter (·.1.size.isNone)).map fun (a, j) => (a.name ++ "_len", .len j)
def tree (p : Proc) : S := (toS p.head (List.range p.head.nargs) p.body).1
def ids (p : Proc) : Ids := declared p.head ++ (tree p).ids ++ (result p.head p.res).toList.flatMap (·.2.ids)
/-- What source defines at file scope from trees and tables. -/
def fns : List Fn := [ctLt32, ctEq32, ctLt64, ctEq64, ctLe32, ctNe32, ctLe64, ctNe64, ctSel32, ctSel64, mulhi .u8, mulhi .u16, mulhi .u32,
  mulhi .u64, mulhiMid, rotl .u8, rotl .u16, rotl .u32, rotl .u64]
def atTop (P : Program) : Ids :=
  fns.map (fun f => (f.name, .help f.ret (f.ps.map (·.2)) f.body)) ++ P.tables.map (fun T => (global T.name, .tab (.of T.w) T.data)) ++
  P.procs.map fun p => (global p.head.name, .fn (sig p.head p.body) (tree p) (result p.head p.res))
/-- Keywords of C99 and C23, macros of GNU modes, and the other names of prelude and header. -/
def taken : List String := ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern",
  "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct",
  "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "alignas", "alignof", "bool", "constexpr", "false", "nullptr",
  "static_assert", "thread_local", "true", "typeof", "typeof_unqual", "asm", "unix", "linux", "i386", "uint8_t", "uint16_t", "uint32_t",
  "uint64_t", "io", "work", "hide32", "hide64", "wipe", "settle", "burn", "patch", "reveal", "reveal32", "reveal64", "commit", "prog_io",
  "prog_work", "prog_xof", "prog_u128", "prog_int_has_32_bits"]
/-- An identifier that is no macro of the headers: these have an underscore inside and no small letter. -/
def plain (n : String) : Bool :=
  let l := n.toList
  l.head?.any Char.isAlpha && l.all (fun c => c.isAlphanum || c == '_') && (l.any Char.isLower || !l.dropLast.contains '_')
def outer (P : Program) : List String :=
  taken ++ (atTop P).map (·.1) ++ P.entries.flatMap fun p => ["prog_" ++ p.head.name, "prog_" ++ p.head.name ++ "_body"]

/-- Names at file scope are distinct identifiers. In each function, a name of its own is an identifier that hides nothing and stands
for one thing, which has no other name; arrays and lengths are declared; any other name is defined as what the tree takes it for. -/
def Names (P : Program) : Prop :=
  (outer P).Nodup ∧ (∀ n ∈ outer P, plain n = true) ∧ (P.entries.map fun p => name p.head.name).Nodup ∧ (∀ p ∈ P.entries, p.head.nargs = 0) ∧
  ∀ p ∈ P.procs ++ P.entries, ∀ u ∈ ids p,
    if u.2.inner then plain u.1 = true ∧ u.1 ∉ outer P ∧ (∀ v ∈ ids p, u.1 = v.1 ↔ u.2 = v.2) ∧
      ((∃ a, u.2 = .arr a ∨ u.2 = .len a) → u ∈ declared p.head)
    else u ∈ atTop P

end Threshold.Lang.C
