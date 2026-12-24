import Faest.Spec.Bound
/-!
# From the tree assumption A2* to AES as a pseudorandom permutation

Two further games, and the hybrid reductions between them and the tree game of `Games.lean`:
A2 (many keys, hashed IVs) and the standard single-key PRP game.
-/
namespace Faest
open Prog hiding pure bind

/-- A program without oracles, seen as a program over any interface. -/
def Prog.noOracle {S : Sig} {α : Type} (p : Prog Sig.empty α) : Prog S α :=
  p.lift fun (e : Empty) => nomatch e

abbrev Block := BitVec 128

/-! ## The PRP game -/

abbrev PrpSig : Sig := ⟨Block, fun _ => Block⟩

/-- The `i`-th block, in increasing order, among those not in `used`. -/
def nthUnused (used : List Block) (i : Nat) : Block :=
  (((List.range (2 ^ 128)).map (BitVec.ofNat 128)).filter (!used.contains ·)).getD i 0

/-- A uniform permutation, sampled lazily: a new point gets a uniform unused value. -/
def lazyPerm (x : Block) (t : List (Block × Block)) : Prog Sig.empty (Block × List (Block × Block)) :=
  match t.lookup x with
  | some y => .pure (y, t)
  | none => .unif (2 ^ 128 - t.length - 1) fun i =>
    let y := nthUnused (t.map (·.2)) i
    .pure (y, (x, y) :: t)

def prpIdeal (B : Prog PrpSig Bool) : Rat :=
  ((B.simulate (S := PrpSig) lazyPerm []).bind fun r => .pure r.1).prob

namespace Ctx
variable (C : Ctx)

def prpReal (B : Prog PrpSig Bool) : Rat :=
  ((bits C.P.lam).bind fun k => B.lift (S := PrpSig) fun x => .pure (C.E k x)).prob

/-- PRP advantage with forward queries, in multiplicative form; `η = 0` is the textbook definition. -/
def advPRP (η : Rat) (B : Prog PrpSig Bool) : Rat := max 0 (C.prpReal B - (1 + η) * prpIdeal B)

/-! ## A2: many keys under hashed IVs

A call names sets of (tweak, counter) pairs before the IV is drawn, and gets for each set the
encryptions under a fresh key, or independent uniform blocks. This is the PRF form of the paper's A2:
as for `advTree`, it is meant for `1 + η ≥ renyi qs` (about `1 + 2^-45` at `2^64` calls). -/

inductive MuQ (C : Ctx) where
  | ro (q : Query)
  | new (mu : C.Mu) (sets : List (List (Nat × Nat)))

abbrev MuSig : Sig := ⟨MuQ C, fun | .ro _ => C.Ans | .new _ _ => BitVec 128 × List (List Block)⟩

def isNew : MuQ C → Bool
  | .ro _ => false
  | .new _ _ => true

def isMuRO {C : Ctx} (t : Tag) : MuQ C → Bool
  | .ro q => q.tag = t
  | .new _ _ => false

/-- The call is not allowed: more than `τ` sets, a set with more than `n` pairs, a repeated pair, or
a tweak or counter that does not fit 32 bits. -/
def badNew (n : Nat) : MuQ C → Bool
  | .ro _ => false
  | .new _ sets => !(sets.length ≤ C.P.tau && sets.all (·.length ≤ n) && sets.flatten.Nodup
      && sets.flatten.all fun tj => tj.1 < 2 ^ 32 && tj.2 < 2 ^ 32)

/-- At most `qs` calls, all of them allowed. -/
def MuBounded (B : Prog C.MuSig Bool) (qs n : Nat) : Prop :=
  B.AtMost C.isNew qs ∧ B.AtMost (C.badNew n) 0

def encSet {S : Sig} (iv : BitVec 128) (s : List (Nat × Nat)) : Prog S (List Block) :=
  (bits C.P.lam).bind fun k => .pure (s.map fun tj => C.E k (ivAdd iv tj.1 tj.2))

def unifSet {S : Sig} (s : List (Nat × Nat)) : Prog S (List Block) := mapList (fun _ => bits 128) s

def muOracle (real : Bool) : (q : MuQ C) → Prog C.O (C.MuSig.R q)
  | .ro q => ask (S := C.O) q
  | .new mu sets => do
    let ivpre ← bits 128
    let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
    let blocks ← mapList (fun s => if real then C.encSet iv s else unifSet s) sets
    pure (ivpre, blocks)

def advMU (η : Rat) (B : Prog C.MuSig Bool) : Rat :=
  max 0 (probROM (B.lift (C.muOracle true)) - (1 + η) * probROM (B.lift (C.muOracle false)))

/-! ## A2 from PRP security: one hybrid per key -/

/-- Keys are numbered `call · τ + position`. Those before `J` are replaced by uniform blocks, key `J`
is the PRP oracle. The state is the simulated random oracle and the number of calls so far. -/
def prpHandler (J : Nat) :
    (q : MuQ C) → Cache C.P.M × Nat → Prog PrpSig (C.MuSig.R q × (Cache C.P.M × Nat))
  | .ro q, (c, n) => (lazyRO q c).noOracle.bind fun r => .pure (r.1, (r.2, n))
  | .new mu sets, (c, n) => do
    let ivpre ← bits 128
    let (iv, c) ← ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c).noOracle
    let blocks ← mapList (fun (sc : List (Nat × Nat) × Nat) =>
      if n * C.P.tau + sc.2 < J then unifSet sc.1
      else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then
        mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) sc.1
      else C.encSet iv sc.1) sets.zipIdx
    pure ((ivpre, blocks), (c, n + 1))

def prpAdv (B : Prog C.MuSig Bool) (J : Nat) : Prog PrpSig Bool :=
  (B.simulate (C.prpHandler J) ([], 0)).bind fun r => .pure r.1

/-! ## A2* from A2: one hybrid per level of the tree -/

def nblk (m : Nat) : Nat := (m + 127) / 128
def depth (α : Nat) : Nat := (α + 1).log2
/-- Depth of the tree. -/
def D : Nat := depth (2 * C.P.L - 2)
/-- Number of hybrid steps. -/
def nh : Nat := C.D + if C.P.em then 1 else 2
/-- Bound on the number of blocks produced from one key. -/
def muBlocks : Nat := nblk (4 * C.P.lam) + nblk C.P.lhat + nblk (10 * C.P.w)

/-- Uniform stand-ins for node keys, mask bits, hidden seeds, commitments and streams. -/
structure Fresh (C : Ctx) where
  keys : Vector C.Key (2 * C.P.L - 1)
  uhi : BitVec (10 * C.P.w)
  sds : Vector C.Key C.P.tau
  coms : Vector C.Com C.P.tau
  hid : Vector C.Stream C.P.tau

def fresh {S : Sig} : Prog S (Fresh C) := do
  let keys ← vec (bits _) _
  let uhi ← bits _
  let sds ← vec (bits _) _
  let coms ← vec (bits _) _
  let hid ← vec (bits _) _
  pure ⟨keys, uhi, sds, coms, hid⟩

/-- Hybrid `h`: the outputs of the first `h` levels of keys are taken from `f`. Levels `0 … D-1` are
the internal nodes, level `D` the leaves, level `D+1` (FAEST only) the seeds. -/
def hybOut (h : Nat) (δ : C.Chal) (ivpre iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (f : Fresh C) :
    TreeOut C :=
  let keys := C.expandTree iv (fun α => depth α < h) f.keys.toArray
  let leaf (i : Nat) : C.Key × C.Com :=
    if h ≤ C.D then C.leafCommit uh iv i (keys.getD (C.P.pos i (C.idx δ i)) 0)
    else (f.sds.getD i 0, f.coms.getD i 0)
  { ivpre := ivpre
    nodes := (C.revealed δ).map fun α => keys.getD α 0
    uhi := if h = 0 then C.prg (keys.getD 0 0) iv (2 ^ 31 - 1) _ else f.uhi
    coms := Vector.ofFn fun i => (leaf i).2
    hid := Vector.ofFn fun i => if h < C.nh then C.stream iv i (leaf i).1 else f.hid[i] }

/-- The keys of level `h`: hidden internal nodes of depth `h`, or the `τ` hidden leaves or seeds. -/
def level (h : Nat) (δ : C.Chal) : List Nat :=
  if h < C.D then (List.range (C.P.L - 1)).filter fun α => C.hidden δ α && depth α = h
  else List.range C.P.tau

/-- The inputs of `PRG(·, iv, t; m)`. -/
def prgSet (t m : Nat) : List (Nat × Nat) := (List.range (nblk m)).map fun j => (t, j)

/-- The inputs on which key `a` of level `h` is used. -/
def levelSet (h a : Nat) : List (Nat × Nat) :=
  if h < C.D then prgSet a (2 * C.P.lam) ++ if a = 0 then prgSet (2 ^ 31 - 1) (10 * C.P.w) else []
  else if h > C.D then prgSet (a + 2 ^ 31) C.P.lhat
  else if C.P.em then prgSet (a + C.P.L - 1) C.P.ncom ++ prgSet (a + 2 ^ 31) C.P.lhat
  else prgSet (a + C.P.L - 1) (4 * C.P.lam)

/-- The first `m` bits of the blocks from position `o` on. -/
def join (m o : Nat) (b : List Block) : BitVec m := joinBlocks m fun j => b.getD (o + j) 0

/-- Put the blocks obtained for key `a` of level `h` in the place of its outputs. -/
def patch (h : Nat) (uh : BitVec (3 * C.P.lam)) (f : Fresh C) (ab : Nat × List Block) : Fresh C :=
  let (a, b) := ab
  if h < C.D then
    let s := join (2 * C.P.lam) 0 b
    { f with keys := (f.keys.setIfInBounds (2 * a + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * a + 2)
                       (s.extractLsb' C.P.lam _)
             uhi := if a = 0 then join _ (nblk (2 * C.P.lam)) b else f.uhi }
  else if h > C.D then { f with hid := f.hid.setIfInBounds a (join _ 0 b) }
  else if C.P.em then
    { f with coms := f.coms.setIfInBounds a (join _ 0 b)
             hid := f.hid.setIfInBounds a (join _ (nblk C.P.ncom) b) }
  else
    let s := join (4 * C.P.lam) 0 b
    let sd := s.extractLsb' 0 C.P.lam
    { f with sds := f.sds.setIfInBounds a sd
             coms := f.coms.setIfInBounds a ((C.leafHash uh sd (s.extractLsb' C.P.lam _)).setWidth _) }

/-- Answer the tree adversary's queries with one A2 call for the keys of level `h`. -/
def muHandler (h : Nat) : (q : TreeQ C) → Prog C.MuSig (C.TreeSig.R q)
  | .ro q => ask (S := C.MuSig) (.ro q)
  | .tree mu δ => do
    let ro (q : Query) : Prog C.MuSig C.Ans := ask (S := C.MuSig) (.ro q)
    let (ivpre, blocks) ← ask (S := C.MuSig) (.new mu ((C.level h δ).map (C.levelSet h)))
    let iv ← (C.hash .H4 (C.zH4 ivpre mu) 128).lift ro
    let uh ← (C.uhash iv).lift ro
    let f ← C.fresh
    pure (C.hybOut (h + 1) δ ivpre iv uh (((C.level h δ).zip blocks).foldl (C.patch h uh) f))

def muAdv (B : Prog C.TreeSig Bool) (h : Nat) : Prog C.MuSig Bool := B.lift (C.muHandler h)

/-! ## Bounds -/

def sumTo (n : Nat) (f : Nat → Rat) : Rat := ((List.range n).map f).sum

/-- Price of replacing distinct blocks by independent ones, for `τ · qs` keys. -/
def renyi (qs : Nat) : Rat := 1 / (1 - (C.P.tau * qs * C.muBlocks ^ 2 : Nat) / 2 ^ 128)

end Ctx
end Faest
