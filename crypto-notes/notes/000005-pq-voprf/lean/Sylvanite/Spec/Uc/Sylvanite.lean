import Sylvanite.Spec.Uc.Simulator
import Sylvanite.Spec.Uc.Extract
/-! Sylvanite as a `Shape`, over one hash function on strings. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Suite Bridge Hash
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)

/-- Strings that do not start with a tag word of this suite (SPEC 3.1). The simulator neither
records nor alters the answers to them. -/
def free (C : Consts P) (b : Bytes) : Prop := (wordAt b 0).toNat / 2 ^ 40 ≠ 0x5301 * 2 ^ 8 + C.id

/-- The symbol `χ(k_tag + v)` with `v = H1(kid, tag, input)`. It is `none` if an argument does not
parse, the tag hash gives no vector, or `v` or the sum is zero. -/
noncomputable def symbol (k : P.Blk → P.F) (ref tag input : Bytes) : (C.seeding N).M (Option P.F) :=
  match partialInv (kref C) ref, partialInv W.tag tag, partialInv W.input input with
  | some kid, some t, some x => (C.seeding N).lift do
    let some h := (C.suite N).H.toH (← Suite.hash (.ht kid t)) | pure none
    let v : P.F := (C.suite N).H.toX (← Suite.hash (.h1 kid t x))
    let z := P.tagKey k h + v
    pure (if v = 0 ∨ z = 0 then none else some (P.chi z))
  | _, _, _ => pure none

/-- A call of H2 on a valid tag, input and field element. -/
def h2Of (a : Digest × (C.suite N).H.Tag × (C.suite N).H.Input × P.F) : Bytes :=
  h2In C (a.1, W.tag a.2.1, W.input a.2.2.1, Params.encF a.2.2.2)

/-- The main symbols of one response divided by those of another. -/
noncomputable def ratio (r a : Bytes) : List P.F :=
  match partialInv W.resp r, partialInv W.resp a with
  | some r, some a => List.ofFn fun i => r.y i / a.y i
  | _, _ => []

/-- How the simulator finds the key behind a reference. -/
structure Finder (C : Consts P) (N : Proofs P C.hashes) where
  keep : Bytes → Bool
  resolve : Log Bytes (RB Bytes Block) → (ref : Bytes) → Option Bytes
  extract : Log Bytes (RB Bytes Block) → (pk : Bytes) → (C.suite N).ClientKey →
    Comp (TQ C N) (TR C N) (Option (P.Blk → P.F))

/-- The finder of Spec/Uc/Extract. -/
noncomputable def finder {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} (W : (C.suite (proofs C.hashes c k)).Codec)
    (β : Bridge Bytes Block (ZQ C c k) (C.seeding (proofs C.hashes c k)).R) :
    Finder C (proofs C.hashes c k) :=
  ⟨keep β, resolve W β, fun L pk _ => extract W β L pk⟩

variable {Leak : Type} {Y : Parties C N Leak} {Good : P.PkWit → Prop}

/-- `ι` reads typed queries from strings. `X` simulates clients and names deviations by `dev`. -/
noncomputable def shape (X : (typed W Y Good).ClientSim) (dev : X.Dev → P.F)
    (L : (typed W Y Good).Last) (E : Finder C N)
    (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)) :
    Shape ((typed W Y Good).lower ι) (X.lower ι) Digest P.F where
  toLast := L.left ι
  Key := P.Blk → P.F
  Rest := Fin num(17 - digestWords) → Word
  last a := h2In C ((partialInv (kref C) a.1).getD 0, a.2.1, a.2.2.1, Params.encF a.2.2.2)
  read b := (partialInv (h2Of W) b).map fun a => (kref C a.1, W.tag a.2.1, W.input a.2.2.1, a.2.2.2)
  split := (Fin.appendEquiv num(digestWords) num(17 - digestWords)).symm
  key k := k.1.coins.k
  symbol k ref t x := (liftR (symbol W k ref t x) : Comp (TQ C N) (TR C N) _).subst ι
  dev := dev
  enc := Params.encF
  keep := E.keep
  resolve := E.resolve
  extract L pk ck := (E.extract L pk ck).subst ι

end Sylvanite.Final.Uc
