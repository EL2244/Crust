import Faest.Spec.Scheme
/-!
# Security games

`advEUF` is what the theorem bounds. `advOW`, `advTree` and `advInj` are the advantages of explicit
reductions (`Reductions.lean`, `Capped.lean`) against the assumptions A0, A2* and A3 of the paper.
The assumption games hand the whole random oracle to the adversary.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-! ## Unforgeability -/

inductive AdvQ (C : Ctx) where
  | ro (q : Query)
  | sign (msg : Bits) (rho : C.Key)

/-- The forger's oracles. It chooses the signer's randomness `ρ`, which covers randomised signing
(choose it uniformly) and deterministic signing (choose zero). -/
abbrev AdvSig : Sig :=
  ⟨AdvQ C, fun | .ro _ => C.Ans | .sign _ _ => Option (Signature C.P)⟩

abbrev Forger := PK C.P → Prog C.AdvSig (Bits × Signature C.P)

def isRO (t : Tag) : AdvQ C → Bool
  | .ro q => q.tag = t
  | .sign _ _ => false

def isSign : AdvQ C → Bool
  | .ro _ => false
  | .sign _ _ => true

/-- At most `q t` queries to the oracle with tag `t` and at most `qs` signing queries. -/
def Bounded (A : C.Forger) (q : Tag → Nat) (qs : Nat) : Prop :=
  ∀ pk, (∀ t, (A pk).AtMost (C.isRO t) (q t)) ∧ (A pk).AtMost C.isSign qs

/-- The real oracles. The state lists the signed messages with the signatures returned. -/
def realOracles (k : C.Key) (pk : PK C.P) :
    (q : AdvQ C) → List (Bits × Option (Signature C.P)) →
      Prog C.O (C.AdvSig.R q × List (Bits × Option (Signature C.P)))
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s)
  | .sign msg rho, s => (C.sign k pk msg rho).bind fun σ => .pure (σ, (msg, σ) :: s)

def eufGame (A : C.Forger) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let ((msg, σ), signed) ← (A pk).simulate (C.realOracles k pk) []
  let ok ← C.verify pk msg σ
  pure (ok && !(signed.map (·.1)).contains msg)

def advEUF (A : C.Forger) : Rat := probROM (C.eufGame A)

/-! ## A0: one-wayness of the public-key map -/

def advOW (I : PK C.P → Prog Sig.empty C.Key) : Rat :=
  Prog.prob do
    let (_, pk) ← C.keyGen
    let k' ← I pk
    pure (C.validKey pk k')

/-! ## A2*: the hidden part of the seed tree is pseudorandom -/

structure TreeOut (C : Ctx) where
  ivpre : BitVec 128
  /-- keys of the revealed nodes -/
  nodes : List C.Key
  uhi : BitVec (10 * C.P.w)
  /-- commitments and expanded seeds of the hidden leaves -/
  coms : Vector C.Com C.P.tau
  hid : Vector C.Stream C.P.tau

inductive TreeQ (C : Ctx) where
  | ro (q : Query)
  | tree (mu : C.Mu) (δ : C.Chal)

abbrev TreeSig : Sig := ⟨TreeQ C, fun | .ro _ => C.Ans | .tree _ _ => TreeOut C⟩

def isTree : TreeQ C → Bool
  | .ro _ => false
  | .tree _ _ => true

def isTreeRO {C : Ctx} (t : Tag) : TreeQ C → Bool
  | .ro q => q.tag = t
  | .tree _ _ => false

/-- A call whose opening would need more than `T_open` keys. The reductions make none. -/
def isWideTree : TreeQ C → Bool
  | .ro _ => false
  | .tree _ δ => C.P.Topen < (C.revealed δ).length

/-- Expand a fresh root with AES under a hashed IV. -/
def treeReal : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)
  | .ro q => ask (S := C.O) q
  | .tree mu δ => do
    let ivpre ← bits 128
    let r ← bits C.P.lam
    let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
    let uh ← C.uhash iv
    let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
    let leaf (i : Nat) := C.leafCommit uh iv i (keys.getD (C.P.pos i (C.idx δ i)) 0)
    pure { ivpre := ivpre
           nodes := (C.revealed δ).map fun α => keys.getD α 0
           uhi := C.prg r iv (2 ^ 31 - 1) _
           coms := Vector.ofFn fun i => (leaf i).2
           hid := Vector.ofFn fun i => C.stream iv i (leaf i).1 }

/-- Return independent uniform strings. -/
def treeIdeal : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)
  | .ro q => ask (S := C.O) q
  | .tree _ δ => do
    let ivpre ← bits 128
    let nodes ← vec (bits C.P.lam) (C.revealed δ).length
    let uhi ← bits _
    let coms ← vec (bits _) C.P.tau
    let hid ← vec (bits _) C.P.tau
    pure { ivpre := ivpre, nodes := nodes.toList, uhi := uhi, coms := coms, hid := hid }

/-- Distinguishing advantage in multiplicative form. The ideal world has independent blocks, while AES
under one key never repeats a block, so the assumption is meant for `η ≥ 2^-45` (at `2^64` calls),
for example `η = 2^-10`. -/
def advTree (η : Rat) (B : Prog C.TreeSig Bool) : Rat :=
  max 0 (probROM (B.lift C.treeReal) - (1 + η) * probROM (B.lift C.treeIdeal))

/-! ## A3 (FAEST-EM only): leaf commitments are almost injective

The winning condition is not efficiently decidable, and the assumption fails against adversaries with
precomputed collisions as advice; it is meant for uniform adversaries. -/

open Classical in
noncomputable def advInj (B : Prog C.O (BitVec 128 × C.Mu × List (Nat × C.Com))) : Rat :=
  probROM do
    let (ivpre, mu, l) ← B
    let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
    pure (decide (l.length ≤ C.P.L ∧ ∃ iy ∈ l, iy.1 < C.P.tau ∧ ∃ r r' : C.Key, r ≠ r' ∧
      C.prg r iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2 ∧ C.prg r' iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2))

end Ctx
end Faest
