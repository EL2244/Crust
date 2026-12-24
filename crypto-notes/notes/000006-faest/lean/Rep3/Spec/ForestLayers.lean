import Rep3.Spec.Circuit
import Faest.Spec.Instances
/-!
# All the AES of a batch, as layers of S-boxes (table `tab:circuit` of the paper)

This is meant for `λ = 128`. Every S-box has a byte of its own, which holds its inverse once its layer is done. All else is affine in those.
-/
namespace Faest.Rep3.Trees
open List (range)

/-! ## AES-128 on several blocks under one key. Rounds count from 0. -/

inductive Cell where
  /-- a byte of the key, where that enters the circuit -/
  | given (i : Nat)
  /-- the four S-boxes of the key schedule -/
  | key (round i : Nat)
  | state (round position : Nat) (block : List B8)
  deriving DecidableEq

def Cell.round : Cell → Nat | .given _ => 0 | .key r _ | .state r _ _ => r

/-- The position that `ShiftRows` moves to `p`. -/
def shifted (p : Nat) : Nat := 4 * ((p / 4 + p % 4) % 4) + p % 4
/-- For `t < 4`, the S-boxes that feed position `p` of the next round. -/
def feeds (p t : Nat) : Nat := shifted (4 * (p / 4) + (p % 4 + t) % 4)

/-- An S-box is named by the bytes of the block that it depends on, so in the first two rounds blocks share it if they agree on those. -/
def cell (r p : Nat) (block : List B8) : Cell := .state r p <| match r with
  | 0 => tab 16 fun q => if q = p then block.getD q 0 else 0
  | 1 => tab 16 fun q => if q ∈ tab 4 (feeds p) then block.getD q 0 else 0
  | _ => block

/-- The positions that the first `n` bytes of output need, `d` rounds before the last. -/
def needed (n : Nat) : (d : Nat) → List Nat
  | 0 => tab n shifted
  | d + 1 => ((needed n d).flatMap fun p => tab 4 (feeds p)).eraseDups

/-- The S-boxes of round `r`, for blocks that each come with a number of output bytes. -/
def cells (schedule : Bool) (blocks : List (List B8 × Nat)) (r : Nat) : List Cell :=
  (blocks.flatMap fun b => (needed b.2 (9 - r)).map (cell r · b.1)).eraseDups ++ if schedule then tab 4 (.key r) else []

structure Aes where
  secret : List B8
  /-- Even-Mansour swaps the roles: the public block is the key, and the secret is encrypted. -/
  publicKey : Option (List B8)
  inverse : Cell → B8

namespace Aes
variable (A : Aes)

def scheduled (n : Nat) : B8 :=
  if n < 16 then A.secret.getD n 0 else scheduled (n - 16) +
    if n % 16 < 4 then sboxAffine (A.inverse (.key (n / 16 - 1) (n % 16))) + (if n % 16 = 0 then rcon (n / 16 - 1) else 0)
    else scheduled (n - 4)

/-- Byte `n` of the expanded key. -/
def keyByte (n : Nat) : B8 := A.publicKey.elim (A.scheduled n) fun x => (keyExpansion 4 4 10 x).getD n 0

def sub (r p : Nat) (block : List B8) : B8 := sboxAffine (A.inverse (cell r p block))

def input : Cell → B8
  | .given i => A.inverse (.given i)
  | .key r i => A.keyByte (16 * r + 12 + (i + 1) % 4)
  | .state 0 p b => b.getD p 0 + A.secret.getD p 0
  | .state (r + 1) p b => byte 2 * A.sub r (feeds p 0) b + byte 3 * A.sub r (feeds p 1) b + A.sub r (feeds p 2) b +
      A.sub r (feeds p 3) b + A.keyByte (16 * (r + 1) + p)

def output (block : List B8) (p : Nat) : B8 := A.sub 9 (shifted p) block + A.keyByte (160 + p)

def prg (iv : BitVec 128) (t m : Nat) : BitVec m :=
  bvOfFn m fun i => (A.output (bytesOf (Ctx.ivAdd iv t (i / 128))) (i % 128 / 8)).val.getLsbD (i % 8)

end Aes

def prgBlocks (iv : BitVec 128) (t m : Nat) : List (List B8 × Nat) :=
  tab ((m + 127) / 128) fun j => (bytesOf (Ctx.ivAdd iv t j), min 16 ((m + 7) / 8 - 16 * j))

/-! ## The keys of a batch -/

/-- The one-way function; and in session `j` an inner node, leaf `l` of vector `i`, and (unless Even-Mansour) the seed of that leaf. -/
inductive Job where
  | owf
  | node (j α : Nat)
  | leaf (j i l : Nat)
  | seed (j i l : Nat)
  deriving DecidableEq

abbrev Bytes := Job × Cell → B8

/-- The number of levels of inner nodes. -/
def height (P : Params) : Nat := (P.L - 1).log2 + 1

/-- A key has the ten layers from `10 · level` on. -/
def Job.level (P : Params) : Job → Nat
  | .owf => 0
  | .node _ α => (α + 1).log2
  | .leaf .. => height P
  | .seed .. => height P + 1

def under {n : Nat} (v : Bytes) (job : Job) (key : BitVec n) : Aes := ⟨bytesOf key, none, fun c => v (job, c)⟩
def givenKey (n : Nat) (v : Bytes) (job : Job) : BitVec n := ofBytes n (tab (n / 8) fun i => v (job, .given i))

def load {n : Nat} (size : Nat) (k : BitVec n) (root : Nat → BitVec n) : Bytes
  | (.owf, .given i) => (bytesOf k).getD i 0
  | (.node j 0, .given i) => if j < size then (bytesOf (root j)).getD i 0 else 0
  | _ => 0

/-- The public values that the circuit depends on. -/
structure Wiring (C : Ctx) where
  size : Nat
  iv : Nat → BitVec 128
  x : BitVec C.P.nx

namespace Wiring
variable {C : Ctx} (W : Wiring C) (v : Bytes)

def node (j α : Nat) : C.Key :=
  if α = 0 then givenKey _ v (.node j 0) else
  ((under v (.node j ((α - 1) / 2)) (node j ((α - 1) / 2))).prg (W.iv j) ((α - 1) / 2) (2 * C.P.lam)).extractLsb'
    (if α % 2 = 1 then 0 else C.P.lam) _
decreasing_by omega

/-- What `LeafCommit` draws from the key of a leaf. -/
def drawn (j i l m : Nat) : BitVec m := (under v (.leaf j i l) (W.node v j (C.P.pos i l))).prg (W.iv j) (i + C.P.L - 1) m

def aes : Job → Aes
  | .owf => { under v .owf (givenKey C.P.lam v .owf) with publicKey := if C.P.em then some (bytesOf W.x) else none }
  | .node j α => under v (.node j α) (W.node v j α)
  | .leaf j i l => under v (.leaf j i l) (W.node v j (C.P.pos i l))
  | .seed j i l => under v (.seed j i l) ((W.drawn v j i l (4 * C.P.lam)).extractLsb' 0 C.P.lam)

def blocks : Job → List (List B8 × Nat)
  | .owf => [(bytesOf W.x, 16)]
  | .node j α => prgBlocks (W.iv j) α (2 * C.P.lam) ++ if α = 0 then prgBlocks (W.iv j) (2 ^ 31 - 1) (10 * C.P.w) else []
  | .leaf j i _ => if C.P.em then prgBlocks (W.iv j) (i + C.P.L - 1) C.P.ncom ++ prgBlocks (W.iv j) (i + 2 ^ 31) C.P.lhat
    else prgBlocks (W.iv j) (i + C.P.L - 1) (4 * C.P.lam)
  | .seed j i _ => prgBlocks (W.iv j) (i + 2 ^ 31) C.P.lhat

def jobs : List Job := .owf :: (range W.size).flatMap fun j => tab (C.P.L - 1) (.node j) ++
  (range C.P.tau).flatMap fun i => tab (C.P.N i) (.leaf j i) ++ if C.P.em then [] else tab (C.P.N i) (.seed j i)

def layer (n : Nat) : Layer (Job × Cell) where
  mix v c := if 10 * c.1.level C.P + c.2.round = n then (W.aes v c.1).input c.2 else v c
  boxes := (W.jobs.filter (·.level C.P = n / 10)).flatMap fun job =>
    (cells (!(job = .owf && C.P.em)) (W.blocks job) (n % 10)).map (job, ·)

/-! ## What is read off at the end -/

def image : BitVec C.P.ny :=
  let A := W.aes v .owf
  ofBytes _ (tab 16 fun p => A.output (bytesOf W.x) p + if C.P.em then A.secret.getD p 0 else 0)

def witness : BitVec C.P.ell :=
  let A := W.aes v .owf
  ofBytes _ (A.secret ++ (if C.P.em then [] else (range 10).flatMap fun r => tab 4 fun i => A.keyByte (16 * (r + 1) + i)) ++
    (range 4).flatMap fun r => tab 16 fun p => A.sub (2 * r + 1) (shifted p) (bytesOf W.x))

def commitment (uh : BitVec (3 * C.P.lam)) (j i l : Nat) : C.Com :=
  if C.P.em then W.drawn v j i l _ else
  let s := W.drawn v j i l (4 * C.P.lam)
  (C.leafHash uh (s.extractLsb' 0 _) (s.extractLsb' C.P.lam _)).setWidth _

def stream (j i l : Nat) : C.Stream := (W.aes v (if C.P.em then .leaf j i l else .seed j i l)).prg (W.iv j) (i + 2 ^ 31) _

def uhi (j : Nat) : BitVec (10 * C.P.w) := (W.aes v (.node j 0)).prg (W.iv j) (2 ^ 31 - 1) _

end Wiring
end Faest.Rep3.Trees
