import Refine.Pingo.Statement.Rows
import Pingo.Seeds.Statement.Sharing
/-! # Names, commitments, trees, covers, masks and locks -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Common (Prog)
open Mldsa (AllRed vq)

/-! ## The hashes of a pool and a block -/

def input (d : Bytes) (n : List ℕ) : Bytes := d ++ n.flatMap two
def request (set : List ℕ) (blocks attempts : ℕ) : Bytes := set.flatMap two ++ two blocks ++ two attempts
def poolName (kid request list : Bytes) : Bytes := digest cshake "pingo/pool" [kid, request, list]
def turnName (lst coins : Bytes) (masked : List ℕ) (sent : Bytes) : Bytes := digest cshake "pingo/turn" [lst, coins, masked.flatMap two, sent]
def leafName (nm : Bytes) (k : ℕ) (salt : Bytes) (v : List ℤ) : Bytes := digest cshake "pingo/leaf" [nm, two k, salt, v.flatMap put16]
def sumName (pid : Bytes) (b : ℕ) (padded : Bytes) : Bytes := digest cshake "pingo/sum" [pid, two b, padded]
def content (tr : Bytes) (b : ℕ) (mu cms sum : Bytes) : Bytes := digest cshake "pingo/content" [tr, two b, mu, cms, sum]
def statement (nm ct : Bytes) (k : ℕ) (hash : Bytes) : Bytes := nm ++ ct ++ two k ++ hash
/-- One stream gives the commitment to sd and then the pads of the cells, four from each five bytes. The model has a point of
the oracle for each. -/
def commitment (nm sd : Bytes) : Bytes := digest cshake "pingo/commit" [nm, sd]
def cellPad (nm sd : Bytes) (x : ℕ) : ℕ :=
  number (read (stream cshake "pingo/commit" [nm, sd]) (64 + 5 * (x / 4)) 5) / 2 ^ (10 * (x % 4)) % 1024
/-- sd with one cover added or taken away, bit by bit. The model adds bytes modulo 256. -/
def covered (ct : Bytes) (idle keeper : ℕ) (gate sd : Bytes) : Bytes :=
  List.zipWith (· ^^^ ·) sd (read (stream cshake "pingo/cover" [ct, two idle, two keeper, gate]) 0 48)
/-- The sums of cells: each sd must open its commitment, and its pads are then taken away. -/
def opened (pid : Bytes) (b : ℕ) (parties : List ℕ) (cms padded : Bytes) (sds : List Bytes) : Except Abort (List ℕ) := do
  let n := padded.length / 1920 * 1536
  let cells ← formed (getBits (.replicate n 10) padded)
  if ∀ a < parties.length, commitment (input pid [b, parties[a]!]) sds[a]! = (cms.drop (64 * a)).take 64 then
    pure ((List.range n).map fun x => (((cells[x]! : ℕ) - ∑ a ∈ Finset.range parties.length,
      (cellPad (input pid [b, parties[a]!]) sds[a]! x : ℕ) : ZMod 1024)).val)
  else throw .Test
/-- A mask or a lock: 1,280 numbers of 80 bits from place i of a stream, as the model reduces them. -/
def vector (f : Flow) (i : ℕ) : Common.Vec 5 Fq :=
  Seeds.vector fun x => Fin.ofNat _ (number (read f (i + 10 * x.val) 10))
def lockOf (vw : Bytes) (keeper : ℕ) (key : F) : Flow := stream cshake "pingo/lock" [vw, two keeper, putF key]
/-- Five polynomials as a vector of the model. -/
def flat (z : List Mldsa.Poly) : Common.Vec 5 Fq := fun x => (((z[x.val / 256]!).val[x.val % 256]!).val : Fq)
/-- The node at place p of the tree with this name, as a program of the model that makes no call. -/
def nodeOf (nm : Bytes) (p : ℕ) (x y : Dig) : Prog Empty (fun _ => Unit) Dig :=
  pure (fix 64 (digest cshake "pingo/node" [nm, le 4 p, List.ofFn x, List.ofFn y]))
abbrev Digest := Std.Array U8 64#usize
def dig (x : Digest) : Dig := fixed 64 x.val
/-- The leaves at their places in a tree of depth d, with zeros past them. -/
def leavesAt (l : List Dig) (d p : ℕ) : Dig := l.getD (p - 2 ^ d) 0
/-- nodes holds the model's tree over the leaves l, from place 1 on. Place 0 is never read. -/
def IsTree (nm : Bytes) (l : List Dig) (nodes : List Digest) : Prop := let d := Nat.clog 2 l.length
  nodes.length = 2 * 2 ^ d ∧ ∀ h ≤ d, ∀ p, 2 ^ (d - h) ≤ p → p < 2 * 2 ^ (d - h) → tree (nodeOf nm) (leavesAt l d) h p = pure (dig nodes[p]!)

/-! ## Claims -/

/-- An input of a hash is short enough for the length that is written before it. -/
abbrev Short (s : Slice U8) : Prop := s.length < 2 ^ 56

/-- Each name is its hash. -/
def Hashes : Prop := Words64 → ∀ (x y : Digest) (s t : Slice U8) (a b : Usize), Short s → Short t →
  (∀ n : Slice Usize, n.length < 2 ^ 32 → names.input x n ⦃ r => bytes r.val = input (bytes x.val) (nats n.val) ⦄ ∧
    names.request n ⟨a, b⟩ ⦃ r => bytes r.val = request (nats n.val) a.val b.val ⦄) ∧
  names.pool x s t ⦃ r => bytes r.val = poolName (bytes x.val) (bytes s.val) (bytes t.val) ⦄ ∧
  (∀ c : engine.Coins, c.masked.length < 2 ^ 32 →
    names.turn x c s ⦃ r => bytes r.val = turnName (bytes x.val) (bytes c.digest.val) (nats c.masked.val) (bytes s.val) ⦄) ∧
  (∀ salt (v : Slice I128), v.length < 2 ^ 32 →
    names.leaf s a salt v ⦃ r => bytes r.val = leafName (bytes s.val) a.val (bytes salt.val) (ints v.val) ⦄) ∧
  names.sum x a s ⦃ r => bytes r.val = sumName (bytes x.val) a.val (bytes s.val) ⦄ ∧
  (∀ z, names.content x a y s z ⦃ r => bytes r.val = content (bytes x.val) a.val (bytes y.val) (bytes s.val) (bytes z.val) ⦄) ∧
  names.statement s x a t ⦃ r => bytes r.val = statement (bytes s.val) (bytes x.val) a.val (bytes t.val) ⦄ ∧
  (∀ sd, names.cover x a b s sd ⦃ r => bytes r.val = covered (bytes x.val) a.val b.val (bytes s.val) (bytes sd.val) ⦄) ∧
  ∀ key, Canon key → names.lock x a key ⦃ r => Gives r (lockOf (bytes x.val) a.val (fe key)) 0 ⦄

/-- commit gives the commitment and the pads, and open, on any padded cells, gives the opened sums or its refusal. -/
def Commits : Prop := Words64 →
  (∀ (nm : Slice U8) sd (n : Usize), Short nm → n.val < 2 ^ 32 → names.commit nm sd n ⦃ cm pad =>
    bytes cm.val = commitment (bytes nm.val) (bytes sd.val) ∧
    nats pad.val = (List.range (n.val * 1536)).map (cellPad (bytes nm.val) (bytes sd.val)) ⦄) ∧
  ∀ pid b (parties : Slice Usize) (cms padded : Slice U8) (sds : Slice (Std.Array U8 48#usize)), padded.length < 2 ^ 40 →
    parties.length ≤ sds.length → 64 * parties.length ≤ cms.length → names.open pid b parties cms padded sds ⦃ r =>
      Res (fun a y => a.val.flatMap (nats ·.val) = y) r
        (opened (bytes pid.val) b.val (nats parties.val) (bytes cms.val) (bytes padded.val) (sds.val.map (bytes ·.val))) ⦄

/-- build, path and root are the model's tree, path and climb. -/
def Trees : Prop := Words64 → ∀ nm : Slice U8, Short nm →
  (∀ n : Usize, n.val ≤ 2 ^ 32 → tree.depth n ⦃ d => d.val = Nat.clog 2 n.val ⦄) ∧
  (∀ l : Slice Digest, l.length ≤ 2 ^ 31 → tree.build nm l ⦃ r => IsTree (bytes nm.val) (l.val.map dig) r.val ⦄) ∧
  (∀ l (nodes : Slice Digest) (k : Usize), IsTree (bytes nm.val) l nodes.val → let d := Nat.clog 2 l.length; k.val < 2 ^ d →
    tree.path nodes k ⦃ r => path (nodeOf (bytes nm.val)) (leavesAt l d) d 0 (2 ^ d + k.val) = pure (r.val.map dig) ⦄) ∧
  ∀ leaf (k : Usize) (p : Slice Digest), p.length < 32 → k.val < 2 ^ 32 →
    tree.root nm leaf k p ⦃ r => climb (nodeOf (bytes nm.val)) (2 ^ p.length + k.val) (dig leaf) (p.val.map dig) = pure (dig r) ⦄

/-- shift adds the model's mask or lock to five reduced polynomials, or takes it away, and challenge is SampleInBall as the games
read it. -/
def Shifts : Prop := (∀ s f i up (z : Slice Mldsa.Poly), Gives s f i → z.length = 5 → AllRed z.val 5 → names.shift s up z ⦃ s' r =>
    Gives s' f (i + 12800) ∧ r.length = 5 ∧ AllRed r.val 5 ∧ flat r.val = if up then flat z.val + vector f i else flat z.val - vector f i ⦄) ∧
  ∀ h : Slice U8, 48 ≤ h.length → names.challenge h ⦃ c x =>
    let y := Common.sampleInBall fun i => Fips204.real.H ((bytes h.val).take 48) i.val
    Mldsa.Red c ∧ (∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = y k) ∧ IntsAre x.val y ⦄

/-- The lengths of Roots and of a proof. -/
def Lengths : Prop := ∀ (Γ : Family) d (ℓ : engine.Layout), Words64 → OnRow d Γ.row → ℓ.blocks.val < 2 ^ 16 → ℓ.attempts.val < 2 ^ 16 →
  let kappa := (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8
  names.kappa_len d ⦃ r => r.val = kappa ⦄ ∧ names.turns d.row ℓ ⦃ r => r.val = min ℓ.blocks.val Γ.turns ⦄ ∧
  (∀ (p : Place Γ) (x : Usize), x.val = p → names.roots_len d ℓ x ⦃ r => r.val =
    kappa * ((List.range (min ℓ.blocks.val Γ.turns)).filter (Γ.Active · p)).length +
      64 * ((List.range ℓ.blocks.val).filter (Γ.Active · p)).length ⦄) ∧
  names.proof_len d ℓ ⦃ r => r.val =
    32 + 64 * Nat.clog 2 ℓ.attempts.val + ((∑ e : Relation.Entry, (e.size + Γ.row.extra)) + 7) / 8 + 32 * 19 ⦄

def Naming : Prop := Hashes ∧ Commits ∧ Trees ∧ Shifts ∧ Lengths

end Refine.Pingo
