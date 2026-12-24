import Graupel.Keygen.Whole.Statement.Game
import MoulinUnaided.Statement.Wire
/-! # Graupel's key generation on real messages: the hash, the PRF and their inputs

Section 2 of specs/graupel-keygen.md, and section 3 of specs/moulin-unaided.md. The hash and the PRF are any functions on typed
inputs. Each line of an input type stands for an injective encoding under a label of its own. A stream is read as uniform
values, and all lines of Table 3 under one key count as one stream.

*Difference.* The specification's digest has one label for all replies, and the place of a reply fixes its kind. Here the hash is read
on an encoding that also marks the kind. With one label two lists of replies can have the same bytes, so the term for collisions
is small only on the marked encoding where the coordinator names the earlier replies, as in Wire. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open Moulin (Fp)
open MoulinUnaided (Bits)
open Checks (Shown)
open Channels (chain)

/-! ## Replies and the running digest -/
/-- A commitment: 64 bytes, and the 17 bytes of a check share under a pad. -/
abbrev Vow := Digest × Bits
/-- The common parts of the replies to rounds 23 to 31. -/
inductive Part
  | opened (came : Whole.Cell → Fp) (ω : Coin) | sums (rows : Halves) (t : Vec 6 Fq) | coin (ω : Coin)
  | lengths (shown : Shown layout) (second third : Fin 512 → Fp) | digits (J : Digit → Fp)
  | lists (ω : Coin) (y : Party → Lists) | vows (c : Party → Vow) | openings (r : Party → Digest)
/-- A list has an entry for each of the N parties alone. -/
def Part.cut (N : ℕ) : Part → Part :=
  let cut {β : Type} [Zero β] (y : Party → β) (j : Party) := if j.val < N then y j else 0
  fun | lists ω y => lists ω (cut y) | vows c => vows (cut c) | openings r => openings (cut r) | p => p

/-! ## Streams under the key of a pair -/
/-- The four echoes, with their values. -/
inductive Echoed | weights | vow (c : Vow) | opening (r : Digest) | stored (group : Digest)
/-- What a stream serves, on the name S of the session and the digest D: the pad of a round, where 31 stands for the pad of
the check share, a tag, a dealt point, the pad of a point that travels, and the stored key. -/
inductive Use (S D : Type) | pad (ι : ℕ) (dg : D) | tag (e : Echoed) (dg : D) | point (sid : S) (dg : D) | encrypt (sid : S) (dg : D)
  | stored (sid : S)
/-- An input names two parties: the lesser first for pads and stored keys, and else the sender first. -/
abbrev Input (S D : Type) := Party × Party × Use S D
/-- A stream, of which each use reads one part. -/
abbrev Lines := Padded × Point × Key

/-! ## Streams under the keys of a party's coins -/
/-- The bytes for the masks and for the errors, 16 for each draw from a table. -/
abbrev MaskTape := Place ⊕ Fin 128 ⊕ Fin 28672 ⊕ Fin 512 ⊕ Fin 512 ⊕ Digit → NoiseBytes
abbrev ErrorTape := Group × Fin 4 × Fin 15360 → NoiseBytes
abbrev Coins := MaskTape × ErrorTape × Digest × Key
/-- The inputs: the masks, the key of the errors, the errors, the opening of the commitment to x, and the coin key. -/
inductive CoinInput | masks | errorKey (dg : Digest) | errors | opening (dg : Digest) (x : Bits) | coinKey (handle record : Digest)
/-- The draw of tableDraw from its 16 bytes, and the sum of chain from its bytes. -/
def scan (s : ℝ) (K : ℕ) (v : Fin 16 → Fin 256) : ℤ :=
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < tableEntry s K 16 k}
  if x % 2 = 1 then -size else size
def chained (i : ℕ) (named : List ℕ) (u : NoiseBytes) : ℤ :=
  ∑ k : Fin 20, ((List.range' 1 i).map chainWeight ++ named).getD k 0 * scan 13.2 155 (u k)
/-- Lines 1 to 6 of Table 3, with no errors yet, and lines 7 and 8. -/
def masks (u : MaskTape) : Draw where
  mask p := chained 12 [5018819977] (u (.inl p))
  noise k := chained 19 [650 * 2 ^ 43] (u (.inr (.inl k)))
  m i := let b := i.val / 512; let y := u (.inr (.inr (.inl i)))
    if b < 51 then chained 3 [60, 6] y else if b < 54 then chained 5 [4218] y else if b = 54 then chained 6 [6962] y else chained 5 [6747] y
  second r := chained 9 [5764803] (u (.inr (.inr (.inr (.inl r)))))
  third r := chained 10 [49407927] (u (.inr (.inr (.inr (.inr (.inl r))))))
  n d := chained 12 [5018819977] (u (.inr (.inr (.inr (.inr (.inr d))))))
  e := 0
def errors (u : ErrorTape) : Errors := fun g a k => if g.Seed then chained 2 [22, 8] (u (g, a, k)) else scan (√25.92) 60 (u (g, a, k) 0)

/-! ## The functions -/
/-- The names of sessions, the common parts of the replies to rounds 0 to 22 and the names of the keys of honest pairs. The hash of
names and digests, the hashes of the group key and of the stored record, and the PRF under keys of 32 and of 64 bytes. -/
structure Tools : Type 1 where
  (Name Past KeyName : Type) [neN : Inhabited Name] [neK : Inhabited KeyName]
  (hash : Name ⊕ Digest × (Past ⊕ Part) → Digest) (group : Digest × Published → Digest) (record : RQ × (Party → Key) → Digest)
  (pair : Key → Input Digest Digest → Lines) (own : Digest → CoinInput → Coins)
attribute [instance] Tools.neN Tools.neK
variable (Λ : Tools)
namespace Tools
/-- A history: the name of the session and the common parts so far, newest first. -/
abbrev Hist := Λ.Name × List (Λ.Past ⊕ Part)
def sid (s : Λ.Name) : Digest := Λ.hash (.inl s)
def digest (h : Λ.Hist) : Digest := chain Λ.hash h.1 h.2
/-- The input that the PRF reads. -/
def hashed (x : Input Λ.Name Λ.Hist) : Input Digest Digest := (x.1, x.2.1, match x.2.2 with
  | .pad ι h => .pad ι (Λ.digest h) | .tag e h => .tag e (Λ.digest h) | .point s h => .point (Λ.sid s) (Λ.digest h)
  | .encrypt s h => .encrypt (Λ.sid s) (Λ.digest h) | .stored s => .stored (Λ.sid s))
/-- A stream of two honest parties, under the key that a name and the pair name. -/
abbrev Paired (S D : Type) := (Λ.KeyName × Party × Party) × Input S D
/-- The coins of party i in the session s, and its coin key. -/
inductive Drawn (D : Type) | masks (s : Λ.Name) (i : Party) | errors (s : Λ.Name) (i : Party) (dg : D)
  | opening (s : Λ.Name) (i : Party) (dg : D) (x : Bits) | coinKey (i : Party) (handle : D) (record : Digest)
/-- The streams that honest parties alone read. -/
abbrev Secret (S D : Type) := Λ.Paired S D ⊕ Λ.Drawn D
abbrev Secret.Ans {S D : Type} : Λ.Secret S D → Type := Two (fun _ => Lines) fun _ => Coins
def Secret.dist {S D : Type} : (z : Λ.Secret S D) → PMF (Secret.Ans Λ z) | .inl _ | .inr _ => unif _
end Tools
/-- The random oracles that all may call: those of signing, the streams of the coins, and G for commitments, at the name of the
session, the party and the opening. -/
abbrev Public := (Oracle ⊕ Stream) ⊕ Digest × Party × Digest
abbrev Public.Ans : Public → Type := Two (Two Oracle.Ans Stream.Ans) fun _ => Vow
def Public.dist : (z : Public) → PMF z.Ans | .inl (.inl z) => z.dist | .inl (.inr z) => z.dist | .inr _ => unif _
end Graupel.Keygen.Links
