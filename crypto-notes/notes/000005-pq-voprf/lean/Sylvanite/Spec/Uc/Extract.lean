import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Instance
import Sylvanite.Spec.Math.Nizk.TailBSound
/-!
How the simulator finds the key behind a reference: it looks up the preimages of the key id in its
log of hash queries, reads the committed leaves of the key proof from the same log, and
interpolates.
-/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Bridge Hash Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

variable (C c k) in
/-- The typed hash queries. -/
abbrev ZQ := (C.seeding (proofs C.hashes c k)).Q

/-- The three hashes of the key id, and the leaves and nodes of key proofs. -/
def kept : ZQ C c k → Bool
  | .inr (.kid0 ..) | .inr (.kid1 _) | .inr (.kid2 _) => true
  | .inl (.inr (.inr (.inl (.leaf ..)))) | .inl (.inr (.inr (.inl (.node ..)))) => true
  | _ => false

variable (C c k) in
/-- Queries with the digests that they returned. -/
abbrev Entries := List (ZQ C c k × Digest)

/-- What `f` reads from the first entry with digest `d` that it accepts. -/
def Entries.pre {α} (E : Entries C c k) (d : Digest) (f : ZQ C c k → Option α) : Option α :=
  E.findSome? fun e => if e.2 = d then f e.1 else none

/-- The key and proof that hash to `kid`. -/
def Entries.key (E : Entries C c k) (kid : Digest) :
    Option (PubKey C.hashes × (proofs C.hashes c k).pk.Proof) := do
  let (d, d') : Digest × Digest ← E.pre kid fun | .inr (.kid0 d d') => some (d, d') | _ => none
  let pk ← E.pre d fun | .inr (.kid1 pk) => some pk | _ => none
  let π ← E.pre d' fun | .inr (.kid2 π) => some π | _ => none
  pure (pk, π)

/-- The leaf at position `i` below node `j`, which has digest `d` and `n` levels under it. -/
def Entries.leaf (E : Entries C c k) (i : ℕ) :
    (n j : ℕ) → Digest → Option (Leaf (ZMod P.q) (TailB.Row k.nr k.ρ k.nb) k.η)
  | 0, j, d => E.pre d fun
    | .inl (.inr (.inr (.inl (.leaf j' v)))) => if j' = j then some v else none
    | _ => none
  | n + 1, j, d => do
    let (a, b) : Digest × Digest ← E.pre d fun
      | .inl (.inr (.inr (.inl (.node j' a b)))) => if j' = j then some (a, b) else none
      | _ => none
    if i.testBit n then leaf E i n (2 * j + 1) b else leaf E i n (2 * j) a

variable (W : (C.suite (proofs C.hashes c k)).Codec)

/-- Recomputes the first challenge, interpolates the rows and reads the key. -/
noncomputable def Entries.extract (E : Entries C c k) (b : Bytes) :
    (C.seeding (proofs C.hashes c k)).M (Option (P.Blk → P.F)) :=
  match partialInv W.pk b with
  | none => pure none
  | some (pk, π) => (C.seeding _).lift <| Suite.liftPk (S := C.suite (proofs C.hashes c k)) do
    let h₀ ← romOracle.hash (.init pk)
    let h₁ ← romOracle.hash (.root h₀ π.rt)
    let x ← romOracle.xof (.chal 0 h₁)
    pure (some (k.wit ((k.tail C.hashes).extW (E.leaf · k.logD 1 π.rt) π.msgs [x])).key)

variable (β : Bridge Bytes Block (ZQ C c k) (C.seeding (proofs C.hashes c k)).R)

/-- The strings that the simulator logs. -/
noncomputable def keep (b : Bytes) : Bool := (β.dec b).any fun x => kept x.1

/-- A log of strings, decoded. -/
noncomputable def entries (L : Log Bytes (RB Bytes Block)) : Entries C c k :=
  L.filterMap fun e => (β.dec e.1).map fun x => (x.1, digest e.2)

/-- The public key that hashes to a reference. -/
noncomputable def resolve (L : Log Bytes (RB Bytes Block)) (ref : Bytes) : Option Bytes :=
  ((partialInv (kref C) ref).bind (entries β L).key).map W.pk

/-- The key that a public key encrypts. -/
noncomputable def extract (L : Log Bytes (RB Bytes Block)) (pk : Bytes) :
    Comp (TQ C (proofs C.hashes c k)) (TR C (proofs C.hashes c k)) (Option (P.Blk → P.F)) :=
  liftR ((entries β L).extract W pk)

end Sylvanite.Final.Uc
