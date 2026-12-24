import Refine.GlazeProof.Statement.Input
/-! # Glaze's values, encodings and hashes (sections 2, 7 and 9 of the specification) -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R bitsToBytes bytesToBits integerToBits bitsToInteger)
open Mldsa (read intProduct)

/-! ## Values -/

/-- The field of MAC keys, F_P[Y]/(Y^3 - 7). -/
abbrev F3 := Moulin.F
abbrev Four := Fin 4 → F

/-- Why a step refuses. -/
inductive Abort | malformed | coordinator | party (j : ℕ) | nobody | key
  deriving DecidableEq

/-- The numbers of the group that the steps read. -/
structure Setting where
  (signers n k l bits chain perBlock : ℕ)
  (level window b m0 halfB2 : ℤ)
  /-- The variances of the two parts of a nonce's integer draw, as fractions. -/
  variances : List (ℤ × ℤ)
  (pk tr : Bytes)
  /-- The ends of the shells, and the length of a leaf's salt. -/
  (low high : List ℕ)
  salt : ℕ
  /-- The number of a listed row or 0, whether the row is centred, the variance of polynomial l, the steering name, and the
  length of a commitment hash (specs/glaze-centred.md). -/
  number : ℕ
  centred : Bool
  wide : ℤ × ℤ
  tag : Option Bytes
  hash : ℕ
  /-- The scale that the group's T and N give. -/
  scale : ℤ

/-- A party's key. The rest and the two real elements that shape the nonce are read by the sampler alone. -/
structure Key where
  id : ℕ
  share : List R
  scale : ℤ
  kappa : R
  pairs : List Bytes
  set : List ℕ
  group : Bytes
  /-- What the key check was run on: the variances, (m0, b), l, and the count of polynomials and the scale of the rest. -/
  variances : List (ℤ × ℤ)
  bound : ℤ × ℤ
  (l polys : ℕ)
  restScale : ℤ
  /-- The number of the row and the variance of polynomial l that the check read, and the list of rows and sets. -/
  row : ℕ
  wide : ℤ × ℤ
  list : Option (List ℕ × List ℕ)
  /-- Whether the pair keys with the other members of the set are not zero and all differ. It is a free mark here, and keyOf in
  Statement/Calls computes it. -/
  apart : Bool

/-- A party's shares for one attempt: of E, of mu, of the MAC key, and of the MACs of E and of mu_1 to mu_4. -/
structure Coin where
  e : F
  mu : Four
  key : F3
  macs : Fin 5 → F3
structure Coins where
  pool : Bytes
  set : List ℕ
  party : ℕ
  group : Bytes
  (chain far : ℕ)
  tag : Option Bytes
  shares : List Coin

/-- What a party fixes before the toss: the direction, its rounding a, and two indices. -/
structure Fixed where
  (direction a : List ℤ)
  (j j' : ℕ)
/-- A rotation: the vector of each reflection, its squared length and its sign, and the name that seeds the last rounding. -/
structure Rot where
  vectors : List (List ℤ)
  (squares signs : List ℤ)
  tag : Bytes
structure Latent where
  shell : ℕ
  rho : ℤ
  g : List ℤ
/-- A nonce, and the cells of its image, row after row. -/
structure Nonce where
  y : List R
  cells : List ℕ
/-- What steering picks: the offset (e, b), w1, the commitment hash, the challenge, and on a centred row the first polynomial
of the offset. -/
structure Pick where
  offset : ℕ × ℕ
  w1 : List R
  ct : Bytes
  c : R
  first : Option R

instance : Inhabited Coin := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inhabited Fixed := ⟨⟨[], [], 0, 0⟩⟩
instance : Inhabited Latent := ⟨⟨0, 0, []⟩⟩
instance : Inhabited Nonce := ⟨⟨[], []⟩⟩

/-- The functions that the steps call and that this text does not define. A sampler reads a stream from one place and gives the
next. The value none stands for a call that does not end, except at steer, where it is a void attempt. -/
structure Outside where
  H : Hash
  /-- SHAKE256, for mu. -/
  shake : Bytes → Flow
  fix : Flow → ℕ → Option (Fixed × ℕ)
  /-- The rotation of a toss seed, a party and an attempt, and its rounded matrix. -/
  expand : Bytes → ℕ → ℕ → Option Rot
  rounded : Rot → Option (List ℤ)
  latent : Fixed → ℕ × ℕ → Rot → Flow → ℕ → Option (Latent × ℕ)
  /-- The nonce on the first 256 coordinates of the latent, under the party's key. -/
  nonce : List ℤ → Flow → ℕ → Option (Nonce × ℕ)
  /-- The score on kappa c, in fixed point, and its dithered value in units. -/
  padded : R → Latent → ℤ
  dithered : ℤ → Flow → ℕ → Option (ℤ × ℕ)
  /-- Steering on mu, the opened cells and the count of signers. -/
  steer : Bytes → List ℕ → ℕ → Option Pick
  /-- The argument. The inner none is a refusal of the prover. -/
  blockCommit : Bytes → Bytes → List ℤ → Option (Option Bytes)
  leaf : Bytes → Bytes → Before → Option (Option (List F))
  leafDigest : Bytes → ℕ → List F → Bytes → Bytes
  prove : Input → Before → ℕ → Bytes → Bytes → Option (Option Bytes)
  verify : Input → Bytes → Option Bool

/-! ## Encodings -/

def two (n : ℕ) : Bytes := le 2 n
def eight (n : ℕ) : Bytes := le 8 n
/-- Elements of F_P, 6 bytes each. -/
def putF (x : List F) : Bytes := x.flatMap fun v => le 6 v.val
def putF3 (x : F3) : Bytes := putF (List.ofFn (Moulin.coords x))
def putFours (x : List Four) : Bytes := x.flatMap fun v => putF (List.ofFn v)
def four (x : List F) : Four := fun j => x[j.val]!
def three (x : List F) : F3 := Moulin.coords.symm fun j => x[j.val]!
/-- Values of w bits, lowest bits first. -/
def pack (w : ℕ) (x : List ℕ) : Bytes := bitsToBytes (x.flatMap (integerToBits · w))
/-- n values of w bits, from bytes of just that length whose spare bits are zero. -/
def unpack (w n : ℕ) (b : Bytes) : Option (List ℕ) :=
  if b.length = (n * w + 7) / 8 ∧ number b < 2 ^ (n * w) then some ((List.range n).map fun i => number b / 2 ^ (w * i) % 2 ^ w)
  else none

/-- A reader of bytes. It fails on a read past the end and on an element that is not below P. -/
abbrev Parse := StateT Bytes Option
namespace Parse
def take (n : ℕ) : Parse Bytes := fun s => if n ≤ s.length then some (s.take n, s.drop n) else none
def num (n : ℕ) : Parse ℕ := number <$> take n
/-- n strings of w bytes. -/
def many (w n : ℕ) : Parse (List Bytes) := (fun b => (List.range n).map fun i => (b.drop (w * i)).take w) <$> take (n * w)
def elements (n : ℕ) : Parse (List F) := do
  let x := (← many 6 n).map number
  if ∀ v ∈ x, v < Moulin.P then pure (x.map Nat.cast) else failure
/-- A string after its length. -/
def string : Parse Bytes := do take (← num 4)
/-- The whole message is read, or it is malformed. -/
def all {α : Type} (p : Parse α) (msg : Bytes) : Except Abort α :=
  match p.run msg with
  | some (x, []) => .ok x
  | _ => .error .malformed
end Parse

/-! ## Hashes and draws -/
variable (H : Hash)

def stream (l : String) (parts : List Bytes) : Flow := H l (strings parts)
def digest (l : String) (parts : List Bytes) : Bytes := read (stream H l parts) 0 64
/-- below(n): 8 bytes at a time until the value is below 2^64 - (2^64 mod n), then the value mod n. -/
def below (n : ℕ) : Flow → ℕ → Option (ℕ × ℕ) :=
  firstKept 8 fun b => if number b < 2 ^ 64 - 2 ^ 64 % n then some (number b % n) else none
/-- n draws below(P). -/
def drawF (f : Flow) (n i : ℕ) : Option (List F × ℕ) := draws (fun j => (below Moulin.P f j).map fun (x, k) => ((x : F), k)) n i

/-- The two shifts of a party and an attempt. below(32) keeps each candidate. -/
def shifts (seed : Bytes) (party k : ℕ) : ℕ × ℕ :=
  let f := stream H "glaze/toss-out" [seed, eight party, eight k]
  (number (read f 0 8) % 32, number (read f 8 8) % 32)
/-- lambda'. -/
def linkChallenge (seed : Bytes) : Option Four := (drawF (stream H "glaze/link" [seed]) 4 0).map fun x => four x.1
/-- rho, four for each attempt. -/
def coefficients (seed : Bytes) (count : ℕ) : Option (List F3) :=
  (drawF (stream H "glaze/check-coefficients" [seed]) (12 * count) 0).map fun x =>
    (List.range (4 * count)).map fun i => three (x.1.drop (3 * i))
/-- The pad that two members share in the check. -/
def pairPad (key pool view : Bytes) (i j : ℕ) : Option F3 :=
  (drawF (stream H "glaze/check-pad" [key, pool, view, two (min i j), two (max i j)]) 3 0).map fun x => three x.1
/-- The pad of the n cells of attempt k of a block. -/
def cellPad (pool : Bytes) (party block : ℕ) (seed : Bytes) (k n bits : ℕ) : List ℕ :=
  let f := stream H "glaze/cell-pad" [pool, two party, two block, seed, eight k]
  (List.range n).map fun x => number (read f (2 * x) 2) % 2 ^ bits
/-- The mask of a pair on coefficient x of the response of attempt k. -/
def mask (key content : Bytes) (k x : ℕ) : Fq := (number (read (stream H "glaze/mask" [key, content, eight k]) (10 * x) 10) : ℕ)

def padCommit (pool : Bytes) (party block : ℕ) (seed : Bytes) : Bytes :=
  digest H "glaze/pad-commit" [pool, two party, two block, seed]
def checkCommit (pool : Bytes) (party : ℕ) (share : F3) (salt : Bytes) : Bytes :=
  digest H "glaze/check-commit" [pool, two party, putF3 share, salt]
def context (pool : Bytes) (party block : ℕ) : Bytes := pool ++ two party ++ two block

/-! ## The tree -/

def node (a b : Bytes) : Bytes := read (H "glaze/tree" (a ++ b)) 0 64
/-- The level above. -/
def up (level : List Bytes) : List Bytes := (List.range (level.length / 2)).map fun i => node H level[2 * i]! level[2 * i + 1]!
def depth (n : ℕ) : ℕ := Nat.clog 2 n
/-- The levels over the leaves, which zero digests fill up to a power of two. -/
def levels (leaves : List Bytes) : List (List Bytes) :=
  let d := depth leaves.length
  (List.range (d + 1)).map fun j => (up H)^[j] (leaves ++ .replicate (2 ^ d - leaves.length) (.replicate 64 0))
def root (tree : List (List Bytes)) : Bytes := (tree[tree.length - 1]!)[0]!
/-- The siblings on the way from leaf i to the root. -/
def path (tree : List (List Bytes)) (i : ℕ) : List Bytes := (List.range (tree.length - 1)).map fun j => (tree[j]!)[(i / 2 ^ j) ^^^ 1]!
/-- The leaf at place i leads to the root along the path. -/
def Leads (root leaf : Bytes) (i : ℕ) (path : List Bytes) : Prop :=
  path.foldl (fun (h, at') s => (if at' % 2 = 0 then node H h s else node H s h, at' / 2)) (leaf, i) = (root, 0)

/-! ## The link -/

/-- A member's share of mu + lambda' E. -/
def Coin.link (c : Coin) (lambda : Four) : Four := fun j => c.mu j + lambda j * c.e
/-- The check share before its pad. -/
def checkShare (coins : List Coin) (lambda : Four) (links : List Four) (rho : List F3) : F3 :=
  ∑ k ∈ Finset.range coins.length, ∑ j : Fin 4,
    rho[4 * k + j.val]! * (coins[k]!.macs j.succ + lambda j • coins[k]!.macs 0 - links[k]! j • coins[k]!.key)
/-- The share of zero: the pad of each pair, added toward a higher number and taken away toward a lower one. -/
def checkPad (pairs : List Bytes) (me : ℕ) (set : List ℕ) (pool view : Bytes) : Option F3 :=
  set.foldlM (fun pad other => if other = me then some pad else
    (pairPad H pairs[other]! pool view me other).map fun x => if me < other then pad + x else pad - x) 0

/-! ## What the coordinator and the parties compute alike -/
variable (Γ : Setting)

def Setting.cells : ℕ := Γ.k * 256
/-- The opened sums of cells of each attempt of a block. -/
def openSums (pool : Bytes) (set : List ℕ) (block : ℕ) (sums : Bytes) (seeds : List Bytes) : Option (List (List ℕ)) := do
  let v ← unpack Γ.bits (Γ.perBlock * Γ.cells) sums
  guard (seeds.length = set.length)
  pure <| (List.range Γ.perBlock).map fun k => (List.range Γ.cells).map fun x =>
    (((v[k * Γ.cells + x]! : ℤ) - ∑ l ∈ Finset.range set.length,
      ((cellPad H pool set[l]! block seeds[l]! k Γ.cells Γ.bits)[x]! : ℤ)) % 2 ^ Γ.bits).toNat
/-- The sum of the scores lies in the window, as an integer in [0, P). -/
def InWindow (sent : List F) : Prop := Γ.level ≤ sent.sum.val ∧ (sent.sum.val : ℤ) < Γ.level + Γ.window
/-- The value of E on a chain of ones at a dealer. The engine adds a point of the comb. -/
def Setting.far : ℕ := ((Γ.level + Γ.window / 2).toNat + Moulin.P / 2) % Moulin.P
/-- The sums of the padded cells, and the opened links. -/
def sumCells (replies : List Bytes) : Option Bytes := do
  let n := Γ.perBlock * Γ.cells
  let v ← replies.mapM (unpack Γ.bits n)
  pure (pack Γ.bits ((List.range n).map fun x => (v.map (·[x]!)).sum % 2 ^ Γ.bits))
def sumLinks (count : ℕ) (replies : List Bytes) : Option Bytes := do
  let v ← replies.mapM fun r => ((Parse.elements (4 * count)).all r).toOption
  pure (putF ((List.range (4 * count)).map fun x => (v.map (·[x]!)).sum))

end Refine.Glaze
