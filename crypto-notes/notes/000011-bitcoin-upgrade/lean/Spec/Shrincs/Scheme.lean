import Spec.Scheme
/-! SHRINCS 0.2.0 as a scheme of Appendix G, after `scripts/shrincs/shrincs.py`. -/
namespace Upgrade.Shrincs
open ManyKeys

abbrev Word := Fin (2 ^ 128)
abbrev Digest := Fin (2 ^ 256)
abbrev Bytes := List (Fin 256)
/-- A few-time key or a bottom one-time key: its tree and keypair. -/
abbrev Tree := Fin (2 ^ 36)
abbrev Pair := Fin 512
/-- A stateless one-time key: layer, tree and keypair. -/
abbrev KL := Fin 5 × Tree × Pair
/-- A stateful position that the verifier takes: height and index. -/
abbrev KF := {p : Fin 255 × Fin (2 ^ 64) // p.2.val < 2 ^ (255 - p.1.val)}

/-- `x` modulo `n`. -/
abbrev fin (n : ℕ) [NeZero n] (x : ℕ) : Fin n := Fin.ofNat n x

inductive Pos
  | wotsTwLink (k : KL) (chain : Fin 35) (link : Fin 16)
  | xmssNode (layer : Fin 5) (tree : Tree) (height : Fin 10) (index : Pair)
  | forsSk (tree : Tree) (pair : Pair) (index : Fin 81920)
  | forsNode (tree : Tree) (pair : Pair) (height : Fin 14) (index : Fin 81920)
  | forsRoot (tree : Tree) (pair : Pair)
  | wotsCLink (p : KF) (chain : Fin 32) (link : Fin 16)
  | fxmssNode (height : Fin 256) (index : Fin (2 ^ 64))

/-- The addresses of hashes at positions. In a tree, `below` is the height of the children. -/
inductive Tw
  | wotsTwHash (k : KL) (chain : Fin 35) (link : Fin 15)
  | wotsTwPk (k : KL)
  | xmssTree (layer : Fin 5) (tree : Tree) (below : Fin 9) (index : Pair)
  | forsLeaf (tree : Tree) (pair : Pair) (index : Fin 81920)
  | forsTree (tree : Tree) (pair : Pair) (below : Fin 13) (index : Fin 81920)
  | forsRoots (tree : Tree) (pair : Pair)
  | wotsCHash (p : KF) (chain : Fin 32) (link : Fin 15)
  | wotsCPk (p : KF)
  | fxmssTree (below : Fin 255) (index : Fin (2 ^ 64))

/-- The addresses of the PRF. The last is for pruned nodes. -/
inductive Ad
  | wotsTwPrf (k : KL) (chain : Fin 35)
  | forsPrf (tree : Tree) (pair : Pair) (index : Fin 81920)
  | wotsCPrf (p : KF) (chain : Fin 32)
  | pruned (layer : Fin 5) (tree : Tree) (height : Fin 10) (index : Pair)

inductive Seed | skSeed | skPrf

/-- The address in `shrincs.py`: layer or height, tree or node index, type and three words. -/
def Tw.address : Tw → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | wotsTwHash (l, t, k) c j => (l, t, 0, k, c, j)
  | wotsTwPk (l, t, k) => (l, t, 1, k, 0, 0)
  | xmssTree l t z i => (l, t, 2, 0, z + 1, i)
  | forsLeaf t k i => (0, t, 3, k, 0, i)
  | forsTree t k z i => (0, t, 3, k, z + 1, i)
  | forsRoots t k => (0, t, 4, k, 0, 0)
  | wotsCHash p c j => (p.1.1, p.1.2, 16, 0, c, j)
  | wotsCPk p => (p.1.1, p.1.2, 17, 0, 0, 0)
  | fxmssTree z i => (z + 1, i, 18, 0, 0, 0)

@[reducible] def Tw.ar : Tw → ℕ
  | wotsTwHash .. | forsLeaf .. | wotsCHash .. => 1
  | xmssTree .. | forsTree .. | fxmssTree .. => 2
  | wotsTwPk _ => 35
  | forsRoots .. => 10
  | wotsCPk _ => 32

def Tw.out : Tw → Pos
  | wotsTwHash k c j => .wotsTwLink k c j.succ
  | wotsTwPk (l, t, k) => .xmssNode l t 0 k
  | xmssTree l t z i => .xmssNode l t z.succ i
  | forsLeaf t k i => .forsNode t k 0 i
  | forsTree t k z i => .forsNode t k z.succ i
  | forsRoots t k => .forsRoot t k
  | wotsCHash p c j => .wotsCLink p c j.succ
  | wotsCPk p => .fxmssNode p.1.1.castSucc p.1.2
  | fxmssTree z i => .fxmssNode z.succ i

def Tw.ins : (t : Tw) → Fin t.ar → Pos
  | wotsTwHash k c j, _ => .wotsTwLink k c j.castSucc
  | wotsTwPk k, c => .wotsTwLink k c (.last _)
  | xmssTree l t z i, b => .xmssNode l t z.castSucc (fin _ (2 * i + b))
  | forsLeaf t k i, _ => .forsSk t k i
  | forsTree t k z i, b => .forsNode t k z.castSucc (fin _ (2 * i + b))
  | forsRoots t k, j => .forsNode t k (.last _) (fin _ j)
  | wotsCHash p c j, _ => .wotsCLink p c j.castSucc
  | wotsCPk p, c => .wotsCLink p c (.last _)
  | fxmssTree z i, b => .fxmssNode z.castSucc (fin _ (2 * i + b))

/-! ### Digits and digests -/

/-- Digit `i`, of `b` bits, of a number of `bits` bits. -/
def base2b (x bits b i : ℕ) : ℕ := x / 2 ^ (bits - b * (i + 1)) % 2 ^ b
def digitSum (y : Word) : ℕ := ∑ i ∈ Finset.range 32, base2b y 128 4 i
def wotsTwIndex (y : Word) (c : ℕ) : ℕ :=
  if c < 32 then base2b y 128 4 c else base2b ((480 - digitSum y) * 16) 16 4 (c - 32)
def forsIndex (d : Digest) (j : ℕ) : ℕ := j * 2 ^ 13 + base2b (d / 2 ^ 120) 136 13 j
def digestTree (d : Digest) : ℕ := d / 2 ^ 80 % 2 ^ 40 % 2 ^ 36
def digestPair (d : Digest) : ℕ := d / 2 ^ 64 % 2 ^ 16 % 2 ^ 9

/-! ### Paths. Each climbs `n` levels from height `z` and index `i`. -/

def xmssPath (l : Fin 5) (t : Tree) : (n z i : ℕ) → List (Σ t : Tw, Fin t.ar)
  | 0, _, _ => []
  | n + 1, z, i => ⟨.xmssTree l t (fin _ z) (fin _ (i / 2)), fin 2 i⟩ :: xmssPath l t n (z + 1) (i / 2)
def fxmssPath : (n z i : ℕ) → List (Σ t : Tw, Fin t.ar)
  | 0, _, _ => []
  | n + 1, z, i => ⟨.fxmssTree (fin _ z) (fin _ (i / 2)), fin 2 i⟩ :: fxmssPath n (z + 1) (i / 2)
/-- From the secret at index `i` to the node above it at height `z`. -/
def forsPlan (t : Tree) (k : Pair) (i : ℕ) : ℕ → Plan Pos Tw Tw.ar
  | 0 => .hash (.forsLeaf t k (fin _ i)) fun _ => .given (.forsSk t k (fin _ i))
  | z + 1 => .hash (.forsTree t k (fin _ z) (fin _ (i / 2 ^ (z + 1)))) fun b =>
      if b = fin 2 (i / 2 ^ z) then forsPlan t k i z else .given (.forsNode t k (fin _ z) (fin _ (i / 2 ^ z ^^^ 1)))
/-- The one-time keys of `n` layers from layer `l` up. -/
def hypertree : (n l tree pair : ℕ) → List KL
  | 0, _, _, _ => []
  | n + 1, l, t, k => (fin _ l, fin _ t, fin _ k) :: hypertree n (l + 1) (t / 512) (t % 512)

/-! ### Messages -/

def toBytes (x : ℕ) : ℕ → Bytes
  | 0 => []
  | n + 1 => fin _ (x / 256 ^ n) :: toBytes x n
def encodeMessage (ctx message : Bytes) : Bytes := toBytes ctx.length 2 ++ ctx ++ message
/-- A context and a message of at most `n` bytes. -/
abbrev Msg (n : ℕ) := {m : Bytes × Bytes // m.1.length ≤ 255 ∧ m.2.length ≤ n}
abbrev Str (n : ℕ) := {s : Bytes // s.length ≤ n + 289}
/-- What the message hashes and the PRFs for randomizers take, beside the randomizer or seed and the position. -/
def bound (u : Use) (pk : Word × Word) (m : Bytes × Bytes) : Bytes :=
  match u with
  | .prfL => encodeMessage m.1 (toBytes pk.2 16 ++ m.2)
  | .hashL => toBytes pk.1 16 ++ encodeMessage m.1 (toBytes pk.2 16 ++ m.2)
  | .prfF => encodeMessage m.1 (toBytes pk.1 16 ++ m.2)
  | .hashF => toBytes pk.2 16 ++ encodeMessage m.1 (toBytes pk.1 16 ++ m.2)

end Upgrade.Shrincs
