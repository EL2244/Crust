import Sylvanite.Spec.QuantumMulti
import Sylvanite.Spec.QuantumSeek
import Sylvanite.Spec.QuantumTry
import Sylvanite.Spec.Final.ThinOuter
import Sylvanite.Spec.Math.Quantum.PrfTop
/-!
The POPRF simulator for slim adversaries on strings. It holds the digests of the client proof's
tree and the input hashes of its keys on one sorted list, and reads all else from an oracle on
strings and from the random function. It gives up if a key is not made, a read of the list fails or
a witness is not extracted. Beside the list it has 67 slots and classical tables; an entry of the
list names its input, up to 2^20 bits. This file: how a superposition query is answered.
-/
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {α : Type}

/-- The inputs on the list, and the outer oracle: strings and outputs. -/
abbrev In (u : ℕ) := E.T ⊕ Tr C N u
abbrev InR (u : ℕ) : In E u → Type := SumR (fun _ => E.D) (R1 (C.suite N) u)
abbrev Out (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) := Bytes ⊕ Tr C N u
abbrev OutR (N : Proofs P C.hashes) (u : ℕ) : Out C N u → Type := SumR (RB Bytes Block) fun _ => Option (C.suite N).H.Out
instance : DecidableEq (In E u) := Classical.decEq _
instance (x : In E u) : Fintype (InR E u x) := by cases x <;> infer_instance
instance (x : In E u) : Nonempty (InR E u x) := by cases x <;> infer_instance
instance : DecidableEq (Out C N u) := Classical.decEq _
instance (q : Out C N u) : Fintype (OutR N u q) := by cases q <;> infer_instance
instance (q : Out C N u) : Nonempty (OutR N u q) := by cases q <;> infer_instance
instance : DecidableEq (Bytes ⊕ Triple) := Classical.decEq _

/-- The protocol hash that a string belongs to. -/
def hashOf (b : Bytes) : Option (Q₂ C N) :=
  (T.β.dec b).bind fun | ⟨.inl (.inl q), _⟩ => some (.inl q) | _ => none

/-- The value of a protocol hash in the block `a`, and the block with that value set to `r`. -/
def valIn (q : (C.suite N).HQ) (a : Block) : (C.suite N).HR q :=
  (T.β.split (.inl (.inl q)) fun _ => a).1
def setIn (q : (C.suite N).HQ) (i : T.β.I (.inl (.inl q))) (a : Block)
    (r : (C.suite N).HR q) : Block :=
  (T.β.split (.inl (.inl q))).symm (r, (T.β.split _ fun _ => a).2) i

/-- The function that is `r` at `q`. -/
def only (q : (C.suite N).HQ) (r : (C.suite N).HR q) : ∀ c, R₂ C N c :=
  update (fun _ => Classical.arbitrary _) (.inl q) r

/-- The block with that value changed by `Φ`. -/
def redo (Φ : (∀ c, R₂ C N c) → ∀ c, R₂ C N c) (b : Bytes) (a : Block) : Block :=
  match T.β.dec b with
  | some ⟨.inl (.inl q), i⟩ => setIn T q i a (Φ (only q (valIn T q a)) (.inl q))
  | _ => a

/-- For an input of H2, string number `j` of the tag hash (one of them is of a spare kind and does
not matter), and the tag hash. -/
def tagStr (b : Bytes) (j : ℕ) : Option Bytes := (hashOf T b).bind fun
  | .inl (.h2 kid t ..) => (Finset.univ.toList[j]?).map fun i => T.β.enc ⟨.inl (.inl (.ht kid t)), i⟩
  | _ => none
def tagVal (O : Bytes → Block) (b : Bytes) : (C.suite N).H.RT :=
  match hashOf T b with
  | some (.inl (.h2 kid t ..)) => (T.β.split (.inl (.inl (.ht kid t))) fun i => O (T.β.enc ⟨_, i⟩)).1
  | _ => rt₀ _

/-- A tag hash has at most 65 strings. -/
def Tags : Prop := ∀ kid t, Fintype.card (T.β.I (.inl (.inl (.ht kid t)))) ≤ 65

variable (u M) in
abbrev inD : Finset (In E u) := ((carve T.β E).dom M).disjSum Finset.univ
variable (u M) in
def outD : Finset (Out C N u) :=
  (M.D ∪ M.D.biUnion fun b => (Finset.range 65).biUnion fun j => (tagStr T b j).toFinset).disjSum
    Finset.univ

variable (u) in
/-- The server's state, the programmed and veiled check hashes, the open inputs and their outputs. -/
structure Kept where
  st : St (C.suite N) u := {}
  side : Side (C.suite N) u (RR C N) := ([], [])
  op : List (Tr C N u × P.F) := []
  paid : List (Tr C N u × Option (C.suite N).H.Out) := []

def Kept.z (s : Kept (N := N) u) (p : Tr C N u) : Option (C.suite N).H.Out := (s.paid.lookup p).join
def Kept.look (s : Kept (N := N) u) (p : Tr C N u) : Option P.F :=
  @List.lookup _ _ instBEqOfDecidableEq p s.op

variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (s : Kept (N := N) u)

def triOf (b : Bytes) := (hashOf T b).bind K.tri

/-- The string itself, the output if the key is corrupt, and the tag hash. -/
def outerOf (b : Bytes) (j : Fin 67) : Option (Out C N u) :=
  if j.1 = 0 then some (.inl b)
  else if j.1 = 1 then (triOf T K b).bind fun p => if p.1.1 ∈ s.st.cor then some (.inr p.1) else none
  else (tagStr T b (j.1 - 2)).map .inl

/-- The input of H2 of a corrupt key with the right symbol. -/
def HitS (η : ∀ x, InR E u x) (H : ∀ c : Out C N u, OutR N u c) (b : Bytes) : Prop :=
  GateHit K G s.st.cor (fun p => η (.inr p)) (tagVal T (fun b => H (.inl b)) b) (hashOf T b)

open Classical in
/-- The three steps of a query: hits, all but inputs of H2 under keys that are not corrupt, those. -/
def valS (n : Fin 3) (b : Bytes) (η : ∀ x, InR E u x) (H : ∀ c : Out C N u, OutR N u c) : Option Block :=
  if n = 0 then if HitS T E K G s η H b then
    some (redo T (K.over fun p _ => H (.inr p)) b (H (.inl b))) else none
  else if n = 1 then if HitS T E K G s η H b ∨ Unc K s.st.cor (hashOf T b) then none else some
    (((carve T.β E).src b).elim (redo T (K.join (fun p => η (.inr p)) ∘ s.side.1.overlay) b (H (.inl b)))
      fun t => (carve T.β E).put b (η (.inl t)) (H (.inl b)))
  else if Unc K s.st.cor (hashOf T b) then
    some (redo T (K.over (gated s.st s.z s.look)) b (H (.inl b))) else none

def innerOf (n : Fin 3) (b : Bytes) : Option (In E u) :=
  (if n = 2 then none else (triOf T K b).map fun p => .inr p.1).or (((carve T.β E).src b).map .inl)

end Sylvanite.Final.QPrf.TS
