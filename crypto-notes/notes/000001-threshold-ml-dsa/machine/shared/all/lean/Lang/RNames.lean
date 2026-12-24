import Lang.PrintRust
/-! The identifiers of the Rust text, and what they stand for. The trees are run by numbers and printed by names. -/
namespace Threshold.Lang.Rust

/-- A variable, an array, a static array, a function, a helper of the prelude. -/
inductive Key
  | var (x : Nat) | arr (a : Nat) | tab (t : Ty) (data : Array Nat) | fn (f : Sig) (body : S) (res : Option (Ty × E))
  | help (ret : Ty) (ps : List (Ty × Bool)) (body : E)
abbrev Ids := List (String × Key)

mutual
def E.ids : E → Ids
  | .lit .. | .max _ | .bits _ => []
  | .var n _ x => [(n, .var x)]
  | .len n a => [(n, .arr a)]
  | .get n _ a i => (n, .arr a) :: i.ids
  | .tab n t d i => (n, .tab t d) :: i.ids
  | .cast _ _ e | .from _ e | .into e | .not e | .neg e | .hide e => e.ids
  | .bin _ a b | .assert a b => a.ids ++ b.ids
  | .call n r ps body args => (n, .help r ps body) :: E.idsAll args
def E.idsAll : List E → Ids
  | [] => []
  | e :: es => e.ids ++ E.idsAll es
end
/-- A borrow without its sign. -/
def unref : List Char → List Char | '&' :: 'm' :: 'u' :: 't' :: ' ' :: l => l | '&' :: l => l | l => l
def Span.ids (y : Span) : Ids := (.ofList (unref y.ref.toList), .arr y.a) :: y.off.ids ++ y.len.ids
def S.ids : S → Ids
  | .skip | .ret => []
  | .seq a b => a.ids ++ b.ids
  | .set x _ e | .reveal x e => (x.name, .var x.x) :: e.ids
  | .put n _ a i _ e => (n, .arr a) :: i.ids ++ e.ids
  | .ite c a b => c.ids ++ a.ids ++ b.ids
  | .for i x lo hi body => (i, .var x) :: lo.ids ++ hi.ids ++ body.ids
  | .call f body res dst args arrs =>
    (f.name, .fn f body res) :: dst.toList.map (fun x => (x.name, .var x.x)) ++ E.idsAll args ++ arrs.flatMap (·.ids)
  | .xof _ y ys => y.ids ++ ys.flatMap (·.ids)
  | .reveals _ y z | .patch y z | .commit y z | .reply y z => y.ids ++ z.ids

/-- The parameters and the local arrays, as params, procedure and entry of Lang/PrintRust print them. -/
def declared (h : Head) : Ids :=
  (h.vars.take h.nargs).zipIdx.map (fun (v, x) => (name v.name, .var x)) ++ (h.params ++ h.locals).zipIdx.map fun (a, j) => (name a.name, .arr j)
def helpers : List Fn := below :: differ :: [W.u8, .u16, .u32, .u64].flatMap fun w =>
  [compare .lt w, compare .le w, compare .eq w, compare .ne w, select w, mulhi w, fit w]
/-- The items that source prints: helpers, tables and procedures. -/
def items (P : Program) : Ids := helpers.map (fun f => (f.name, .help f.ret (f.ps.map (·.2)) f.body)) ++
  P.tables.map (fun T => (tableName T, .tab (.of T.w) T.data)) ++
  P.procs.map fun p => (name p.head.name, .fn (sig p.head p.body) (bodyOf p false) (result p.head p.res))

/-- The strict and reserved keywords of the Reference, and the names that the prelude and the fixed text use. -/
def taken : List String := [
  "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop",
  "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type",
  "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro", "override",
  "priv", "typeof", "unsized", "virtual", "yield", "try", "gen",
  "io", "work", "part", "part_mut", "cut", "cut_mut", "reveal", "reveal32", "reveal64", "patch", "take", "wipe", "burn",
  "black_box", "below", "differ", "words", "procs", "core", "std", "Io", "Dom", "Work", "STACK_BYTES", "Some", "None", "Ok",
  "Err", "u8", "u16", "u32", "u64", "u128", "usize", "bool"] ++ helpers.map (·.name)
/-- An identifier that is not taken and has not the form of off0_, len0_, w8_ or NAME_body_, which the text makes. -/
def free (n : String) : Bool :=
  n.toList.all (fun c => c.isAlphanum || c == '_') && n.toList.head?.any (·.isAlpha) && !taken.contains n &&
  match n.toList.reverse with
  | '_' :: c :: l => !c.isDigit && (c :: l).take 5 != ['y', 'd', 'o', 'b', '_']
  | _ => true

/-- In the text of p, equal names stand for the same thing; a variable or array has one name, which is free; arrays are declared;
all else is an item of the program. -/
def Named (P : Program) (p : Proc) (top : Bool) : Prop :=
  let l := declared p.head ++ (bodyOf p top).ids ++ (result p.head p.res).toList.flatMap (·.2.ids)
  ∀ u ∈ l, (∀ v ∈ l, u.1 = v.1 → u.2 = v.2) ∧ match u.2 with
    | .var _ => free u.1 ∧ ∀ v ∈ l, u.2 = v.2 → u.1 = v.1
    | .arr _ => free u.1 ∧ u ∈ declared p.head ∧ ∀ v ∈ l, u.2 = v.2 → u.1 = v.1
    | _ => u ∈ items P
/-- The same for all functions that are printed; items and entries have distinct names, free ones but for the helpers. -/
def NamesMatch (P : Program) : Prop :=
  (∀ p ∈ P.procs, Named P p false) ∧ (∀ p ∈ P.entries, Named P p true) ∧
  ((items P).map (·.1) ++ P.entries.map (name ·.head.name)).Nodup ∧
  ∀ n ∈ P.tables.map tableName ++ (P.procs ++ P.entries).map (name ·.head.name), free n

end Threshold.Lang.Rust
