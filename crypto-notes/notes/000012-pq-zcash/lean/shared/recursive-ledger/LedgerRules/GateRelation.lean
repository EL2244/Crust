import LedgerRules.GateAlgebra
import LedgerRules.ExpandedCircuit
import CellSpec.CellRelation
/-! A relation over any gate algebra, on numbered variables; its statement; the check on the bytes of the expanded circuit. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
abbrev Vars := Fn Nat Nat Nat
def after (f : Fn W N B W' N' B') (v : Vars W N B) : Vars W' N' B' := ⟨f.w ∘ v.w, f.n ∘ v.n, f.b ∘ v.b⟩
/-- named checks, the public word, words shown to foreign rows -/
structure Rel (ν : Type) where
  cks : {W N B : Type} → Alg W N B → Vars W N B → List (ν × Chk W N B)
  out : {W N B : Type} → Alg W N B → Vars W N B → W
  port : {W N B : Type} → Alg W N B → Vars W N B → List W
/-- it commutes with homomorphisms -/
def Rel.Natural (R : Rel ν) : Prop := ∀ {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ v,
  R.cks A' (after f v) = (R.cks A v).map (fun c => (c.1, c.2.map f)) ∧ R.out A' (after f v) = f.w (R.out A v) ∧ R.port A' (after f v) = (R.port A v).map f.w
def Rel.stm (R : Rel ν) (cv : Nat → Dg) : Stm :=
  ⟨(R.cks (tmAlg cv) vars).flatMap (zeros ·.2), (R.out (tmAlg cv) vars).l, (R.port (tmAlg cv) vars).flatMap D.l⟩
def Rel.names (R : Rel ν) : List ν := (R.cks (tmAlg fun _ => ⟨1, 0, 0, 0⟩) vars).flatMap fun c => (zeros c.2).map fun _ => c.1
/-- v meets every check; y is its public word, q its port words -/
def Rel.Holds [DecidableEq W] (R : Rel ν) (o : LedgerRules.Ops W) (v : Vars W UInt64 Bool) (y : W) (q : List W) : Prop :=
  (∀ c ∈ R.cks (val o) v, c.2.ok = true) ∧ R.out (val o) v = y ∧ R.port (val o) v = q
/-- BLAKE3's compression -/
def realC : Cf := fun t lf k p q => (cmp t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l), Cell.cmpHi t (lf.toNat % 2 ^ 32) (lf.toNat / 2 ^ 32) k (p.l ++ q.l))
/-- The check. ex = the expanded circuit, n = instances, pc = columns of the ports; p, L are advice. -/
def Rel.check (R : Rel ν) (cv : Nat → Dg) (ex : ByteArray) (n : Nat) (pc : List Nat) (p : Prog) (L : Lay) : Bool :=
  let x := parse ex; let T := table x n; let i := index T
  exact ex && p.port.map (·.2) == pc && CompiledCircuits.check T x.NB (R.stm cv) i.find p L
/-! A verifier written as terms (a signature row): its own variables σ, port terms = what it is shown. -/
def Stm.Met (G : Stm) (c : Cf) (q : List K) (σ : Nat → K) : Prop := let ρ : Env := ⟨σ, c, fun _ _ => []⟩
  (∀ z ∈ G.zs, z.v ρ = 0) ∧ G.port.map (·.v ρ) = q
/-- one copy of G on each 8 port columns -/
def copies (T : Array RowChecker.Row) (cap : Nat) (G : Stm) (find : RowChecker.Row → Nat) : List Nat → List (Prog × Lay) → Bool
  | pc, [] => pc.isEmpty
  | pc, g :: l => g.1.port.map (·.2) == pc.take 8 && CompiledCircuits.check T cap G find g.1 g.2 && copies T cap G find (pc.drop 8) l
/-- The check with no foreign row: every port pair meets a copy of G -/
def Rel.checkG (R : Rel ν) (cv : Nat → Dg) (G : Stm) (ex : ByteArray) (n : Nat) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) : Bool :=
  let x := parse ex; let T := table x n; let i := index T; let pc := p.port.map (·.2)
  R.check cv ex n pc p L && copies T x.NB G i.find pc gs
/-- several verifiers Gs (a history child, signature rows), each on the next port columns -/
def parts' (T : Array RowChecker.Row) (cap : Nat) (find : RowChecker.Row → Nat) : List Stm → List Nat → List (Prog × Lay) → Bool
  | [], pc, _ => pc.isEmpty
  | G :: Gs, pc, g :: l => g.1.port.map (·.2) == pc.take G.port.length && CompiledCircuits.check T cap G find g.1 g.2 && parts' T cap find Gs (pc.drop G.port.length) l
  | _, _, [] => false
def Rel.checkL (R : Rel ν) (cv : Nat → Dg) (Gs : List Stm) (ex : ByteArray) (n : Nat) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) : Bool :=
  let x := parse ex; let T := table x n; let i := index T; let pc := p.port.map (·.2)
  R.check cv ex n pc p L && parts' T x.NB i.find Gs pc gs
/-- the limbs q are cut into the ports of Gs, and each G passes on its variables -/
def Mets (c : Cf) : List Stm → List K → List (Nat → K) → Prop
  | [], q, _ => q = []
  | G :: Gs, q, σ :: l => G.Met c (q.take G.port.length) σ ∧ Mets c Gs (q.drop G.port.length) l
  | _, _, [] => False
def pairs (l : List (W × W)) : List W := l.flatMap fun x => [x.1, x.2]
end CompiledCircuits
