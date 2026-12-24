import LedgerRules.GameMeaning
/-! A core with a disk put in the place of its unit disk. -/
namespace LedgerRules.HostCore
variable {W : Type} [DecidableEq W]
/-- chains that the validator accepts -/
inductive Valid (c : Core W) : List c.Blk → c.St → Prop
  | nil : Valid c [] c.init
  | cons {ch s b s' x} : Valid c ch s → c.apply s b = some (s', x) → Valid c (b :: ch) s'
/-- host code that reads and writes a disk -/
structure Cached (c : Core W) where
  D : Type
  d0 : D
  doc : D → Doc W
  accept : (Acct → c.PK) → D → List c.Blk → List (Acct × c.Note) → Acct × c.Note → Bool × D
  part : (Acct → c.PK) → D → List c.Blk → Req c.Note W → (Nat → W) → Option (c.Plan × c.Part × D)
  prove : (Acct → c.PK) → D → List c.Blk → c.Plan → List (W × W) → List c.Pack → Nat → Nat → (Nat → W) →
    Option (c.Pack × List (Step c.Fact c.Wit c.Op) × D)
  ask : (Acct → c.PK) → D → List c.Blk → Acct × c.Note → Pol → Option c.Ask → (Nat → W) → Option (c.Ask × D)
  absorb : (Acct → c.PK) → D → List c.Blk → List c.Fact → D
@[reducible] def Cached.core {c : Core W} (X : Cached c) : Core W :=
  { c with Disk := X.D, disk0 := X.d0, docDisk := X.doc, accept := X.accept, part := X.part, prove := X.prove, ask := X.ask, absorb := X.absorb }
def blkW (c : Core W) (ch : List c.Blk) : List W := ch.flatMap fun b => (c.docBlk b).words
/-- On every disk that keeps Inv the answers are those of the diskless core. A write adds words of the chain and, if priv,
    of the notes delivered, the plan and the pack made. -/
structure Cached.Law {c : Core W} (X : Cached c) (priv : Bool) (Inv : (Acct → c.PK) → X.D → Prop) : Prop where
  unit : ∀ a b : c.Disk, a = b
  bare : (c.docDisk c.disk0).words = [] ∧ (X.doc X.d0).words = []
  inv0 : ∀ k, Inv k X.d0
  accept : ∀ {k d ch s} b x, Inv k d → Valid c ch s → x ∈ b → let r := X.accept k d ch b x
    r.1 = (c.accept k c.disk0 ch b x).1 ∧ Inv k r.2 ∧
    (X.doc r.2).words ⊆ (X.doc d).words ++ blkW c ch ++ cond priv (b.flatMap fun y => (c.docNote y.2).words) []
  acceptAny : ∀ {k d ch s} b x, Inv k d → Valid c ch s → (X.accept k d ch b x).1 = (c.accept k c.disk0 ch b x).1
  part : ∀ {k d ch s} q co, Inv k d → Valid c ch s →
    (X.part k d ch q co).map (fun r => (r.1, r.2.1)) = (c.part k c.disk0 ch q co).map (fun r => (r.1, r.2.1)) ∧
    ∀ r ∈ X.part k d ch q co, Inv k r.2.2 ∧ (X.doc r.2.2).words ⊆ (X.doc d).words ++ blkW c ch
  prove : ∀ {k d ch s} p sg hs fee dp co, Inv k d → Valid c ch s →
    (X.prove k d ch p sg hs fee dp co).map (fun r => (r.1, r.2.1)) = (c.prove k c.disk0 ch p sg hs fee dp co).map (fun r => (r.1, r.2.1)) ∧
    ∀ r ∈ X.prove k d ch p sg hs fee dp co, Inv k r.2.2 ∧
      (X.doc r.2.2).words ⊆ (X.doc d).words ++ blkW c ch ++ cond priv ((c.docPlan p).words ++ (c.docPack r.1).words) []
  ask : ∀ {k d ch s} x pol e co, Inv k d → Valid c ch s →
    (X.ask k d ch x pol e co).map (·.1) = (c.ask k c.disk0 ch x pol e co).map (·.1) ∧
    ∀ r ∈ X.ask k d ch x pol e co, Inv k r.2 ∧ (X.doc r.2).words ⊆ (X.doc d).words ++ blkW c ch
  absorb : ∀ {k d ch s} fs, Inv k d → Valid c ch s → Inv k (X.absorb k d ch fs) ∧ (X.doc (X.absorb k d ch fs)).words ⊆ (X.doc d).words ++ blkW c ch
end LedgerRules.HostCore
