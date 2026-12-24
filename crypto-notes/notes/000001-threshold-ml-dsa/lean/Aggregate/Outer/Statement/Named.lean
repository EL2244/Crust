import Aggregate.Outer.Statement.Compile

/-! # Compilation where the hash of the key list is keyed by a name of the list -/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Compile Aggregate.Iop.Chains

/-- The same cells, where a call on a list may carry a key. -/
abbrev Named (T : Sorts) (I : Type) : Sorts := { T with Keys := Option I × T.Keys }
/-- A cell, with the key `j` if it holds a list. -/
def nameCell {T : Sorts} {I : Type} (j : I) : Cell T → Cell (Named T I)
  | .leaf t x r => .leaf t x r
  | .node p a b => .node p a b
  | .keys l => .keys (some j, l)
  | .round c i v m => .round c i v m

namespace Check
variable {T : Sorts} {Stmt I : Type} (X : Check T Stmt)
/-- The check whose call on the list carries the key `j`. -/
abbrev under (j : I) : Check (Named T I) Stmt where
  Wit := X.Wit
  Pf := X.Pf
  rel := X.rel
  list x := (some j, X.list x)
  name x π u := nameCell j (X.name x π u)
  rest x π u := (X.rest x π u).via fun c => Common.call (nameCell j c)
  extract R D := X.extract (R ∘ nameCell j) (D ∘ nameCell j)
/-- The keyed check after one more call, on the list's name `names x`, whose value keys the call on the list. -/
abbrev named (names : Stmt → T.Keys) (key : T.Val → I) : Compiled (Option I × Cell (Named T I)) T.Val Stmt where
  Wit := X.Wit
  Pf := X.Pf
  rel := X.rel
  verify x π := .ask (none, .keys (none, names x)) fun v => ((X.under (key v)).keyed key).verify x π
  extract R D x π := (R (none, .keys (none, names x))).elim (X.extract (fun _ => none) (fun _ => none) x π) fun v =>
    ((X.under (key v)).keyed key).extract R D x π
end Check

/-- **Compilation with a named list.** Under the premises of `Compile`, this check has both bounds too, at one more call.
Any name and any key serve, constants too. The name is meant against advice on the blocks of the real hash, which the
model leaves out, so this claim shows that it does no harm and not that it helps. -/
def CompileNamed : Prop :=
  ∀ (T : Sorts) (I : Type) [Fintype (Cell (Named T I))] [Fintype I] [Fintype T.Val] [Nonempty T.Val] [Fintype T.Y]
    (G : Game T) (N : NumsFR) (Stmt : Type) (X : Check T Stmt) (names : Stmt → T.Keys) (key : T.Val → I) (c : ℕ),
    Rules G N → N.Ok → X.plain.Fails c (fun R D => G.Err R D ∨ G.system.sys.ST D) → (X.named names key).Bounds N (c + 2)

end Aggregate.Outer
