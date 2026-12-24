import LedgerRules.JointAuthorityPlain
/-! Syntax of a shielded core. The same code runs on bytes, on free terms, and in theorems. -/
namespace LedgerRules

/-- All a core may do with words. -/
structure Ops (W : Type) where
  H : Nat → List W → W
  num : Int → W
  lt : W → W → Bool

/-- Wire form of every object. `set d` marks the list d as unordered (sorted on the wire). -/
inductive Doc (W : Type) where
  | w (x : W) | n (k : Int) | nil | cons (a b : Doc W) | set (d : Doc W)
  deriving DecidableEq, Repr, Inhabited

namespace Doc
def list : List (Doc W) → Doc W
  | [] => .nil | a :: r => .cons a (list r)
def tup (tag : Nat) (xs : List (Doc W)) : Doc W := .cons (.n tag) (list xs)
def ws (xs : List W) : Doc W := list (xs.map .w)
def bag (xs : List (Doc W)) : Doc W := .set (list xs)
def words : Doc W → List W
  | .w x => [x] | .n _ => [] | .nil => [] | .cons a b => a.words ++ b.words | .set d => d.words
/-- wire order: integers, words by lt, lists lexicographically -/
def cmp (lt : W → W → Bool) : Doc W → Doc W → Ordering
  | .w a, .w b => if lt a b then .lt else if lt b a then .gt else .eq
  | .n a, .n b => compare a b | .nil, .nil => .eq
  | .cons a b, .cons c d => (cmp lt a c).then (cmp lt b d) | .set a, .set b => cmp lt a b
  | .nil, _ => .lt | _, .nil => .gt | .n _, _ => .lt | _, .n _ => .gt | .w _, _ => .lt | _, .w _ => .gt
  | .cons _ _, _ => .lt | _, .cons _ _ => .gt
def rising (lt : W → W → Bool) : Doc W → Bool
  | .cons a (.cons b r) => cmp lt a b != .gt && rising lt (.cons b r) | _ => true
/-- every set is written in wire order -/
def sorted (lt : W → W → Bool) : Doc W → Bool
  | .cons a b => a.sorted lt && b.sorted lt | .set d => d.rising lt && d.sorted lt | _ => true
def sortOn (lt : W → W → Bool) (f : α → Doc W) (l : List α) : List α := l.mergeSort fun a b => cmp lt (f a) (f b) != .gt
def toList : Doc W → List (Doc W) | .cons a b => a :: toList b | .nil => [] | d => [d]
/-- the document with its sets in wire order -/
def wire (lt : W → W → Bool) : Doc W → Doc W
  | .cons a b => .cons (a.wire lt) (b.wire lt) | .set d => .set (list (sortOn lt id (d.wire lt).toList)) | d => d
def skel : Doc W → Doc Unit
  | .w _ => .w () | .n k => .n k | .nil => .nil | .cons a b => .cons a.skel b.skel | .set d => .set d.skel
/-- size in words; an integer costs one word for each 64 bits -/
def size : Doc W → Nat
  | .w _ => 1 | .n k => 1 + k.natAbs.log2 / 64 | .nil => 0 | .cons a b => max 1 a.size + b.size | .set d => d.size
end Doc

/-- An account: party p, key index j. -/
abbrev Acct := Nat × Nat

/-- Effects outside the pool. coin: a transparent coin, used once a branch; 0 none, even the
    coalition's, odd an honest party's (it moves only on a press on the txid). till: last height, 0 none. -/
structure Ext where
  coin : Nat := 0
  till : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- What a device shows and a user approves, and the id it computed. -/
structure Display (N W : Type) where
  txid : W
  ins : List N            -- the signer's own notes that are spent
  outs : List N           -- outputs these notes pay for (key and value are shown)
  conds : List N := []    -- outputs shown that others pay for
  rest : Nat              -- inputs and outputs not shown (0 in a plain payment)
  net : Int               -- ins - outs - change at fee 0
  pub : Int               -- value leaving the pool, fee apart (negative: entering)
  cap : Nat               -- fee cap
  chg : Option N          -- the change note at fee 0 (none: a co-payer's matter)
  memo : List W           -- opaque
  ext : Ext
  last : Option Nat := none  -- last epoch in which it may be mined

/-- A payment request. The environment picks the inputs. An output is a payment key, a value, and a note
    seed that the payment protocol supplies. -/
structure Req (N W : Type) where
  ins : List (Acct × N)
  outs : List (W × Nat × W)
  pub : Int
  cap : Nat
  chg : W
  memo : List W
  ext : Ext

/-- What the public body of a transaction says. -/
structure Head (W : Type) where
  txid : W
  pub : Int
  fee : Nat
  memo : List W
  ext : Ext
  deriving DecidableEq

/-- What the witnesses say it does. `chg`: the fee change. A spend opens its note; a made note may
    be known only by its seal and value. -/
structure Moves (N W : Type) where
  ins : List N
  outs : List (W × Nat)
  chg : List (W × Nat)

/-- A proof step: prove a fact from a witness one knows, or post-process facts one holds. -/
inductive Step (F Wt Op : Type) where
  | own (f : F) (w : Wt)
  | via (op : Op) (prem : List F)

/-- Sync policy, picked by the environment: epochs lo..hi-1; mode 0 list to a service, 1 own proof from
    clear reads, 2 from private reads; birth: also read where the note was made; det: decoys from keys;
    sess: asks that the server can link; extend: the earlier ask whose proof is extended. -/
structure Pol where
  lo : Nat
  hi : Nat
  decoys : Nat := 0
  mode : Nat := 0
  birth : Bool := false
  det : Bool := false
  real : Bool := true        -- false: decoys only
  srv : Nat := 0
  sess : Nat := 0
  extend : Option Nat := none
  deriving DecidableEq, Repr

/-- Stranger's action on packs; anchors are given as a depth below the tip. -/
inductive AggOp where
  | lift (depth : Nat) | merge | cut
  deriving DecidableEq, Repr

/-- A core. Chains are block lists, newest first; the block at height h (first block 0) is in epoch h / E.
    Coins are `Nat → W`, fresh at each call. A signature is a pair (verification key, message). -/
structure Core (W : Type) : Type 1 where
  (Note Tx Pack Blk St Fact Wit Op PK Plan SReq Part Disk Ask : Type)
  [dN : DecidableEq Note] [dF : DecidableEq Fact]
  E : Nat
  /-- declared constants (a, b) of the size bounds -/
  bound : Nat × Nat
  /-- declared: the anchor of a chain of n blocks has tag epoch (n - lag) / E; joint: co-payers are supported -/
  lag : Nat := 1
  joint : Bool := false
  wait : Nat := 0           -- declared: blocks above a note before it is accepted
  /-- declared: a version dies early blocks before the end of its tag epoch + 1; an approval lasts keep epochs -/
  early : Nat := 0
  /-- declared: the validator's state is bounded by the blocks of the last kept epochs -/
  kept : Nat := 2
  /-- declared: most actions and memo words in a request, largest value, epochs in the life of the chain -/
  maxActs : Nat := 4095
  maxMemo : Nat := 65536
  maxValue : Nat := 2100000000000000
  maxEpoch : Nat := 1048575
  keep : Option Nat := none
  -- wire forms: injective, and sets of honest objects are in wire order
  docNote : Note → Doc W
  docTx : Tx → Doc W
  docPack : Pack → Doc W
  docBlk : Blk → Doc W
  docSt : St → Doc W
  docWit : Wit → Doc W
  docOp : Op → Doc W
  docPK : PK → Doc W
  docPlan : Plan → Doc W
  docSReq : SReq → Doc W
  docPart : Part → Doc W
  docDisk : Disk → Doc W
  docAsk : Ask → Doc W
  docFact : Fact → Doc W
  -- keys, from seed and index
  sk : W → Nat → W          -- signing key; its verification key is H 0 [sk] (tag 0 is reserved)
  pak : W → Nat → PK        -- all that a host holds
  docPak : PK → Doc W := docPK  -- the part that is handed out as a proving key
  pk : PK → W               -- payment key
  owner : Note → W
  value : Note → Nat
  nid : Note → W             -- binding name of a note (cm)
  atFee : Note → Nat → Note  -- the change note at a fee
  /-- notes of one owner with equal class share their tags -/
  cls : Note → W
  -- validator: new state, facts that proofs must attest, signatures checked in the clear
  init : St
  apply : St → Blk → Option (St × List Fact × List (W × W))
  txs : Blk → List Tx
  head : Tx → Head W
  /-- tag epoch of a transaction in a block on top of a chain (public data only) -/
  tagOf : List Blk → Blk → Tx → Nat := fun _ _ _ => 0
  /-- the relation: none = false; some s = true given the signatures s -/
  R : Fact → Wit → Option (List (W × W))
  /-- declared: the fact stands for bytes that the device puts out at the press (a signature); no prover makes it -/
  bare : Fact → Bool := fun _ => false
  /-- what anyone may do to proofs it holds (lift, extend): the statement that results, from statements alone -/
  postF : Op → List Fact → Option Fact
  /-- and the witness that the box composes for it -/
  post : Op → List (Fact × Wit) → Option (Fact × Wit)
  /-- notes spent and made by a transaction of an accepted block, read from the witnesses -/
  moves : Blk → (Fact → Option Wit) → Tx → Moves Note W
  -- device: a pure function of seed and request
  sign : W → SReq → Option (Display Note W × List (W × W))
  /-- joint cores: what a display declares that it pays (on the screen) -/
  pays : Display Note W → List (JointAuthority.Tgt W × Nat) := fun _ => []
  -- host; the disk is a cache that the environment may replace by any earlier one
  disk0 : Disk
  accept : (Acct → PK) → Disk → List Blk → List (Acct × Note) → Acct × Note → Bool × Disk
  part : (Acct → PK) → Disk → List Blk → Req Note W → (Nat → W) → Option (Plan × Part × Disk)
  /-- close a plan with the co-payers' parts (none for a plain payment). Shuffle box: a permutation of all actions
      (own ins, own outs, then each part's), uniform in a real wallet -/
  join : Plan → List Part → List Nat → Option Plan
  /-- the final form, in the closed plan, of an output of the open plan -/
  closeOut : Plan → Note → Note := fun _ n => n
  sreq : Plan → Nat → SReq
  /-- plaintexts for the delivery channel at a fee: fixed outputs (in request order until the plan is closed), and notes that depend on the fee -/
  made : Plan → Nat → List Note × List Note
  /-- first proof, re-proof and fee change: plan, signatures, co-payers' partial packs, fee, anchor depth -/
  prove : (Acct → PK) → Disk → List Blk → Plan → List (W × W) → List Pack → Nat → Nat → (Nat → W) →
    Option (Pack × List (Step Fact Wit Op) × Disk)
  /-- what a delegated prover is given for a plan, a fee and an anchor depth: words and signatures -/
  job : (Acct → PK) → List Blk → Plan → List (W × W) → Nat → Nat → Doc W × List (W × W)
  ask : (Acct → PK) → Disk → List Blk → Acct × Note → Pol → Option Ask → (Nat → W) → Option (Ask × Disk)
  /-- the honest service: proofs handed back, and a pack it may post -/
  serve : List Blk → Ask → (Nat → W) → List (Step Fact Wit Op) × Option Pack
  /-- private-read box: evidence that anyone makes from the chain, its row keys (table, lo, hi), and the
      (table, word) pairs that an ask looks up unseen; a row answers x if lo = x or lo < x < hi -/
  store : List Blk → List (Step Fact Wit Op) := fun _ => []
  rowKey : Fact → Option (Nat × Option W × Option W) := fun _ => none
  want : Ask → List (Nat × W) := fun _ => []
  absorb : (Acct → PK) → Disk → List Blk → List Fact → Disk
  -- packs (transactions with their stamp) and strangers
  packTxs : Pack → List Tx
  /-- proofs and clear signatures that a pack hands to whoever sees it -/
  claims : Pack → List Fact × List (W × W)
  agg : List Blk → AggOp → List Pack → (Nat → W) → Option (Pack × List (Step Fact Wit Op))
  mkBlk : List Blk → List Pack → Blk

attribute [instance] Core.dN Core.dF

/-- A design is a core for every word type. -/
abbrev Design := (W : Type) → [DecidableEq W] → Ops W → Core W

/-- Free terms. Lists are nil/cons terms. -/
inductive Term where
  | seed (p : Nat) | coin (t i : Nat) | adv (i : Nat) | num (k : Int)
  | nil | cons (a b : Term) | h (tag : Nat) (a : Term)
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Term
def ofList : List Term → Term
  | [] => .nil | a :: r => .cons a (ofList r)
def rank : Term → Nat
  | .seed _ => 0 | .coin .. => 1 | .adv _ => 2 | .num _ => 3 | .nil => 4 | .cons .. => 5 | .h .. => 6
def slt : Term → Term → Bool
  | .seed a, .seed b => a < b | .coin a b, .coin c d => a < c || (a == c && b < d)
  | .adv a, .adv b => a < b | .num a, .num b => a < b
  | .cons a b, .cons c d => a.slt c || (a == c && b.slt d)
  | .h g a, .h k b => g < k || (g == k && a.slt b)
  | a, b => a.rank < b.rank
def lt (a b : Term) : Bool := slt a b
/-- built from words that pass ok by hashing proper lists; list = true: the term is read as a list -/
def built (ok : Term → Bool) : Bool → Term → Bool
  | true, .nil => true | true, .cons a b => built ok false a && built ok true b | true, _ => false
  | false, .nil => false | false, .cons _ _ => false | false, .num _ => true | false, .adv _ => true
  | false, .h g a => ok (.h g a) || built ok true a
  | false, t => ok t
/-- Derivable from known words: hashes are one-way, integers and own atoms are free. -/
def known (K : List Term) : Term → Bool := built K.contains false
/-- a word that can be built from atoms -/
def wf : Term → Bool := built (fun | .seed _ => true | .coin _ _ => true | _ => false) false
end Term

def symOps (lt : Term → Term → Bool := Term.lt) : Ops Term :=
  { H := fun t xs => .h t (.ofList xs), num := .num, lt := lt }

/-- Who is shown something. -/
inductive Role where
  | chain | pool | agg (a : Nat) | svc (s : Nat) | prover (q : Nat) | peer (i : Nat)
  deriving DecidableEq, Repr

def Role.doc : Role → Doc W
  | .chain => .tup 0 [] | .pool => .tup 1 [] | .agg a => .tup 2 [.n a] | .svc a => .tup 3 [.n a]
  | .prover a => .tup 4 [.n a] | .peer a => .tup 5 [.n a]

/-- A note as requests name it: output i of plan r, change of plan r at a fee, k-th hostile delivery. -/
inductive NRef where
  | out (r i : Nat) | chg (r fee : Nat) | got (k : Nat)
  deriving DecidableEq, Repr

/-- A note as extracted or delivered: equal ids = equal seals. -/
structure INote where
  id : Nat
  owner : Option Acct      -- none: a key of the coalition, or not yet opened
  value : Nat
  cls : Nat                -- first other named note with the same class word
  src : Option Nat         -- first honest plan that makes it; none: made by the coalition
  ref : Option NRef        -- first name with this seal
  clsRef : Option NRef     -- its name
  deriving DecidableEq, Repr

inductive Rev where
  | pk (a : Acct) | pak (a : Acct) | host (a : Acct) | seed (p : Nat) | note (n : NRef) | disk (p d : Nat) | plan (r : Nat)
  | nseed (k : Nat)
  deriving DecidableEq, Repr

/-- One transaction form in a pack or block: plan (none: not an honest plan), fee; notes only if plan = none. -/
structure IForm where
  plan : Option Nat
  ver : Option Nat         -- first honest pack with this body
  tag : Nat
  fee : Nat
  pub : Int
  ins : List INote
  outs : List INote
  chg : List INote
  ext : Ext := {}
  pos : Nat := 0           -- index in a block that the coalition wrote or mixed
  deriving DecidableEq, Repr

/-- The ideal execution: what happened, in names and integers. Blocks, plans, packs, asks are numbered
    in order; a refused plan, pack or ask keeps its number. ok is the core's verdict: a leak function may not read it.
    `to`: roles that receive the object. Tips and anchors are block numbers (0 = empty chain). -/
inductive Ev where
  | plan (r p tip : Nat) (ins : List (Acct × NRef)) (outs : List (Option Acct × Nat × Nat)) (pub : Int) (cap : Nat)
      (chg : Option Acct) (memo len : Nat) (ext : Ext) (hk : List Nat) (tape : Nat) (ok : Bool)
      -- hk, for outs and chg: 0 an honest account, k+1 the k-th key that the coalition named
  | part (r : Nat) (to : List Role)
  | join (r : Nat) (honest : List Nat) (hostile : Nat) (order : List Nat) (ok : Bool)
  | press (r : Nat) (to : List Role) (ok : Bool)
  | pressX (p : Nat)                                        -- request of a hostile host
  | prove (v r fee tip anchor epoch : Nat) (help : List Nat) (ok : Bool)  -- pack v of plan r
  | job (r tip fee anchor : Nat) (to : List Role)
  | send (v : Nat) (to : List Role)
  | agg (v a tip : Nat) (op : AggOp) (args : List Nat) (ok : Bool)
  | ask (s : Nat) (a : Acct) (tip : Nat) (n : NRef) (pol : Pol) (to : List Role) (ok : Bool)
  | absorb (s tip v : Nat) (honest : Bool)                  -- v: number of the pack the service may post
  | block (b parent epoch : Nat) (packs : List Nat) (forms : List IForm) (honest ok : Bool)
  | offer (v : Nat) (holds : List (Nat × Nat × Option Nat))  -- the coalition's pack; plan, fee, version of honest forms in it
  | deliver (a : Acct) (n : INote) (tip : Nat)
  | credit (a : Acct) (n : NRef) (tip : Nat) (ok : Bool)
  | reveal (x : Rev)
  | nop
  deriving DecidableEq, Repr

/-- A leak function: coalition and ideal execution to a document over names, read up to renaming. -/
abbrev Leak := List Role → List Ev → Doc Nat

end LedgerRules
