import Sylvanite.Spec.Math.Uc.QForeignDefs
import Sylvanite.Spec.Math.Quantum.PrfTrans
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainStepMore
/-! The foreign hop for Sylvanite: the parts of the oracle, loading, and the search for a key. -/
open ENNReal
namespace Sylvanite.Final.Uc.QF
open Function (partialInv)
open Quantum Nizk Suite
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) (RR : QR → Type)

noncomputable abbrev Nz := proofs C.hashes c k
abbrev Pk := PubKey C.hashes
abbrev Pf := (Nz C c k).pk.Proof
abbrev Lf := Leaf (ZMod P.q) (TailB.Row k.nr k.ρ k.nb) k.η

/-- The hashes of key ids, and the leaves and nodes of key proofs. All return a digest. -/
inductive KQ
  | kid0 (d d' : Digest)
  | kid1 (pk : Pk C)
  | kid2 (π : Pf C c k)
  | leaf (i : ℕ) (v : Lf k)
  | node (i : ℕ) (a b : Digest)
noncomputable instance : DecidableEq (KQ C c k) := Classical.decEq _
abbrev RK : KQ C c k → Type := fun _ => Digest

/-- Inputs of H2, and names: key id, deviation, tag, input. -/
abbrev T := Digest × C.hashes.Tag × C.hashes.Input × P.F
abbrev Name := Digest × P.F × C.hashes.Tag × C.hashes.Input
noncomputable instance : DecidableEq (T C) := Classical.decEq _
noncomputable instance : DecidableEq (Name C) := Classical.decEq _
/-- The whole oracle. As the third part, its inputs in the first two parts are never read. -/
abbrev Z := QPrf.Q₂ C (Nz C c k) ⊕ QR
abbrev RZ : Z C c k QR → Type := SumR (QPrf.R₂ C (Nz C c k)) RR
noncomputable instance : DecidableEq (Z C c k QR) := Classical.decEq _
noncomputable instance [∀ q, Fintype (RR q)] (q : Z C c k QR) : Fintype (RZ C c k QR RR q) := by
  cases q <;> infer_instance
instance [∀ q, Nonempty (RR q)] (q : Z C c k QR) : Nonempty (RZ C c k QR RR q) := by
  cases q <;> infer_instance
abbrev Key (P : Params) := P.Blk → P.F

/-- Each input in its part. -/
def part : (q : Z C c k QR) →
    Σ x : Q3 (KQ C c k) (T C) (Z C c k QR), R3 (RK C c k) Digest (RZ C c k QR RR) x ≃ RZ C c k QR RR q
  | .inl (.inl (.h2 kid t x v)) => ⟨.inr (.inl (kid, t, x, v)), .refl _⟩
  | .inl (.inr (.inl (.inl (.leaf i v)))) => ⟨.inl (.leaf i v), .refl _⟩
  | .inl (.inr (.inl (.inl (.node i a b)))) => ⟨.inl (.node i a b), .refl _⟩
  | .inl (.inr (.inr (.kid0 d d'))) => ⟨.inl (.kid0 d d'), .refl _⟩
  | .inl (.inr (.inr (.kid1 pk))) => ⟨.inl (.kid1 pk), .refl _⟩
  | .inl (.inr (.inr (.kid2 π))) => ⟨.inl (.kid2 π), .refl _⟩
  | q => ⟨.inr (.inr q), .refl _⟩

/-- The input that a part stands for. -/
def whole : Q3 (KQ C c k) (T C) (Z C c k QR) → Z C c k QR
  | .inl (.kid0 d d') => .inl (.inr (.inr (.kid0 d d')))
  | .inl (.kid1 pk) => .inl (.inr (.inr (.kid1 pk)))
  | .inl (.kid2 π) => .inl (.inr (.inr (.kid2 π)))
  | .inl (.leaf i v) => .inl (.inr (.inl (.inl (.leaf i v))))
  | .inl (.node i a b) => .inl (.inr (.inl (.inl (.node i a b))))
  | .inr (.inl (kid, t, x, v)) => .inl (.inl (.h2 kid t x v))
  | .inr (.inr q) => q

theorem whole_part (q) : whole C c k QR (part C c k QR RR q).1 = q := by
  unfold part; split <;> rfl

def emb : Emb (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) (RZ C c k QR RR) where
  dec q := some (part C c k QR RR q)
  inj q q' a a' h h' e := by
    cases h; cases h'
    rw [← whole_part C c k QR RR q, e, whole_part]

variable {C c k QR RR}

abbrev KZ (C : Consts P) (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) (RR : QR → Type) :=
  Comp (KQ C c k ⊕ Z C c k QR) (SumR (RK C c k) (RZ C c k QR RR))

/-- A query outside H2. -/
noncomputable def askKZ : ∀ x : Q3 (KQ C c k) (T C) (Z C c k QR),
    KZ C c k QR RR (R3 (RK C c k) Digest (RZ C c k QR RR) x)
  | .inl q => ask (R := SumR (RK C c k) (RZ C c k QR RR)) (.inl q)
  | .inr (.inl _) => pure default
  | .inr (.inr q) => ask (R := SumR (RK C c k) (RZ C c k QR RR)) (.inr q)

/-- A program that asks neither H2 nor the client proof's oracle. -/
noncomputable def kz {α} (p : (C.seeding (Nz C c k)).M α) : KZ C c k QR RR α :=
  ((liftR p : Comp (TQ C (Nz C c k)) (TR C (Nz C c k)) α).subst (QPrf.ask₂ C _)).subst fun q =>
    (part C c k QR RR (.inl q)).2 <$> askKZ (part C c k QR RR (.inl q)).1

def askH (q : (C.suite (Nz C c k)).HQ) : Comp (Z C c k QR) (RZ C c k QR RR) ((C.suite (Nz C c k)).HR q) :=
  ask (R := RZ C c k QR RR) (.inl (.inl q))
def askPk (q : (Nz C c k).pk.Q) : Comp (Z C c k QR) (RZ C c k QR RR) ((Nz C c k).pk.R q) :=
  ask (R := RZ C c k QR RR) (.inl (.inr (.inl q)))

/-- The symbol of a key at a tag and an input. -/
noncomputable def symbol (key : Key P) (kid : Digest) (t : C.hashes.Tag) (x : C.hashes.Input) :
    Comp (Z C c k QR) (RZ C c k QR RR) (Option P.F) := do
  let some h := C.hashes.toH (← askH (.ht kid t)) | pure none
  let v : P.F := C.hashes.toX (← askH (.h1 kid t x))
  let z := P.tagKey key h + v
  pure (if v = 0 ∨ z = 0 then none else some (P.chi z))

/-- The first challenge of a key proof. -/
noncomputable def first (pk : Pk C) (π : Pf C c k) : Comp (Z C c k QR) (RZ C c k QR RR) (Raw k.B) := do
  let h₀ ← askPk (.inl (.init pk))
  let h₁ ← askPk (.inl (.root h₀ π.rt))
  askPk (.inr (.chal 0 h₁))

variable (C c k) in
/-- Rules for choosing among preimages. -/
structure Picks where
  pair : Pick (Digest × Digest)
  pk : Pick (Pk C)
  proof : Pick (Pf C c k)
  leaf : Pick (Lf k)

variable (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

/-- The digests, key and proof that the view hashes to `kid`. -/
def digests (p : Part (RK C c k)) (kid : Digest) : Option (Digest × Digest) :=
  pc.pair.pick {d | p (.kid0 d.1 d.2) = some kid}
def chain (p : Part (RK C c k)) (kid : Digest) : Option (Pk C × Pf C c k) := do
  let d ← digests pc p kid
  let pk ← pc.pk.pick {pk | p (.kid1 pk) = some d.1}
  let π ← pc.proof.pick {π | p (.kid2 π) = some d.2}
  pure (pk, π)

/-- The tree entries of a view. -/
def tree {St Msg : Type} (p : Part (RK C c k)) : HTab St Msg (Lf k) Digest
  | .leaf i v => p (.leaf i v)
  | .node i a b => p (.node i a b)
  | _ => none

/-- The key in the table that is interpolated from the leaves under the proof's root. -/
noncomputable def keyAt (p : Part (RK C c k)) (π : Pf C c k) (x : Raw k.B) : Key P :=
  (k.wit ((k.tail C.hashes).extW
    (resolve pc.pair pc.leaf (tree (St := Unit) (Msg := Unit) p) k.logD π.rt) π.msgs [x])).key

open Classical in
noncomputable def foreign : Foreign (RK C c k) (T C) (RZ C c k QR RR) (Name C) Digest (Key P) Bytes
    (C.suite (Nz C c k)).ClientKey where
  col t := t.1
  colN n := n.1
  load b := match partialInv W.pk b with
    | none => pure none
    | some (pk, π) => do
      let some ck ← kz ((C.seeding _).lift ((C.suite (Nz C c k)).checkKey pk π)) | pure none
      let x ← liftR (first pk π)
      pure (some (ck, fun p => if chain pc p ck.kid = some (pk, π) then some (keyAt pc p π x) else none))
  ref ck := ck.kid
  keyOf ck := (C.suite (Nz C c k)).keyOf Good ck.K
  name key t := Option.map (fun s => (t.1, t.2.2.2 / s, t.2.1, t.2.2.1)) <$> symbol key t.1 t.2.1 t.2.2.1
  point key n := Option.map (fun s => (n.1, n.2.2.1, n.2.2.2, n.2.1 * s)) <$> symbol key n.1 n.2.2.1 n.2.2.2
  find p kid := match chain pc p kid with
    | none => pure none
    | some (pk, π) => (fun x => some (keyAt pc p π x)) <$> first pk π

end Sylvanite.Final.Uc.QF
