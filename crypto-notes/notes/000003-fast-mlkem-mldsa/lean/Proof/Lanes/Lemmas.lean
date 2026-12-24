import Proof.Lanes.Quote
import Proof.Lanes.KernelSmall
import Proof.Lanes.PieceSound
/-! # Proofs of lemmas on small programs, each proved once -/
namespace PQ.Lanes
open Isa Isa.Sym Lean Meta Elab

quoting Cut

theorem Lemma.checkK {L : Lemma} {c : Cut} {b : Box} (h : Lemma.check.k L c b = true) : L.On b :=
  Lemma.check_sound (Lemma.check.k_eq ▸ h)

theorem holds_nil : ∀ L ∈ ([] : List Lemma), L.Holds := nofun
theorem holds_cons {L : Lemma} {l : List Lemma} (h : L.On L.box) (t : ∀ K ∈ l, K.Holds) : ∀ K ∈ L :: l, K.Holds :=
  List.forall_mem_cons.2 ⟨h, t⟩

/-- The lemmas that have been proved, with their names; `N.holds` is the proof. -/
initialize proved : SimplePersistentEnvExtension (Lemma × Name) (Array (Lemma × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.flatten }

def library : CoreM (List Lemma) := return (proved.getState (← getEnv)).toList.map (·.1)

partial def Cut.cost : Cut → Box → Nat
  | .piece, _ => 4
  | .point, _ => 1
  | .split i x l r, b => l.cost (b.set i (b.lo i, x)) + r.cost (b.set i (x + 1, b.hi i))
  | .each i r, b => (b.hi i + 1 - b.lo i).toNat * r.cost (b.set i (b.lo i, b.lo i))

/-- A proof of `L.On b`, in pieces that the kernel evaluates one by one. -/
partial def proveOn (N : Name) (L : Expr) (c : Cut) (b : Box) : StateT Nat MetaM Expr := do
  let join (i : Nat) (x : Int) (l r : Cut) := do
    let (b1, b2) := (b.set i (b.lo i, x), b.set i (x + 1, b.hi i))
    let refl (b : Box) := mkApp2 (mkConst ``Eq.refl [1]) (Quote.ty Box) (q b)
    pure (con ``Lemma.On.join [L, q b, q b1, q b2, q i, q x, refl b1, refl b2, ← proveOn N L l b1, ← proveOn N L r b2])
  match c, decide (c.cost b > 600) with
  | .split i x l r, true => join i x l r
  | .each i r, true => if b.lo i < b.hi i then join i ((b.lo i + b.hi i) / 2) c c else proveOn N L r b
  | _, _ =>
    let n := N ++ Name.mkSimple s!"on{← modifyGet fun k => (k, k + 1)}"
    addRefl n (mkConst ``Bool) (con ``Lemma.check.k [L, q c, q b]) (q true)
    pure (con ``Lemma.checkK [L, q c, q b, mkConst n])

def addLemma (N : Name) (L : Lemma) : MetaM Name := do
  if let some (_, n) := (proved.getState (← getEnv)).find? (·.1 == L) then return n
  let some c := cutFor L L.box | throwError "no proof of {repr L}"
  let e ← addPlain N (mkConst ``Lemma) (q L)
  let value ← (proveOn N e c L.box).run' 0
  addDeep <| .thmDecl { name := N ++ `holds, levelParams := [], type := con ``Lemma.On [e, con ``Lemma.box [e]], value }
  modifyEnv (proved.addEntry · (L, N))
  return N

/-- The list, and a proof that all hold. -/
def addLemmas (N : Name) (lemmas : List Lemma) : MetaM (Expr × Expr) := do
  let ty := mkConst ``Lemma
  let mut l := mkApp (mkConst ``List.nil [0]) ty
  let mut p := mkConst ``holds_nil
  for (L, i) in lemmas.zipIdx.reverse do
    let n ← addLemma (N ++ Name.mkSimple s!"lemma{i}") L
    p := con ``holds_cons [mkConst n, l, mkConst (n ++ `holds), p]
    l := mkApp3 (mkConst ``List.cons [0]) ty (mkConst n) l
  return (l, p)

end PQ.Lanes
