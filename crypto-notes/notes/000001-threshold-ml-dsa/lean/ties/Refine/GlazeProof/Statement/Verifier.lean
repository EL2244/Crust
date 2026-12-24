import Refine.GlazeProof.Statement.Relation
/-! # The verifier of Glaze's argument

The argument is SmallWood over F, in the form of the crate glaze-proof. A proof is read as a stream of bits. Its challenges
come from a hash H of all that came before. The verifier rebuilds the opened leaves of the block's tree from the values that
the proof claims, tests the root, and then tests the two relations of the IOP at each point. A challenge that is drawn by
rejection may not exist, so the verdict is a partial value. -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Classical Rust glaze_proof
open Aeneas.Std (core.result.Result)
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)

/-! ## Parameters -/

/-- The numbers that differ between the two sets: bits of security, bytes of a digest and of a salt, points, repetitions,
opened positions, and polynomials of the degree test. Both sets have rows of 16 entries, columns of 16 coefficients, 4
layers, a coset of 2^13 points and 12 bits of work. -/
structure Level where
  (lambda hash salt points reps queries tests : ℕ)
def level192 : Level := ⟨192, 48, 24, 6, 5, 27, 20⟩
def level228 : Level := ⟨228, 64, 32, 7, 6, 32, 22⟩
/-- The structure Params holds the numbers of L. -/
structure ParamsIs (p : params.Params) (L : Level) : Prop where
  (lambda : p.lambda.val = L.lambda) (hash : p.hash_bytes.val = L.hash) (salt : p.salt_bytes.val = L.salt)
  (s : p.s.val = 16) (lp : p.lp.val = L.points) (rho : p.rho.val = L.reps) (mu : p.mu.val = 16) (beta : p.beta.val = 4)
  (log_n : p.log_n.val = 13) (queries : p.queries.val = L.queries) (eta : p.eta.val = L.tests) (grind : p.grind.val = 12)
  (digits : p.kappa_digits.val = 3)

namespace Level
variable (L : Level)
/-- The degrees of a row's polynomial, of Q1 and its mask, and of the mask of Q2. -/
def dRow : ℕ := 15 + L.points
def d1 : ℕ := 9 * L.dRow - 16
def d2 : ℕ := 45 + 2 * L.points
/-- The committed polynomials are the 146 rows, the masks of Q1 and the masks of Q2. -/
def polys : ℕ := 146 + 2 * L.reps
def degree (j : ℕ) : ℕ := if j < 146 then L.dRow else if j < 146 + L.reps then L.d1 else L.d2
/-- Polynomial j fills these many columns of 16 coefficients, from the column first j on. -/
def columns (j : ℕ) : ℕ := (L.degree j + 1 - L.points + 15) / 16
def first (j : ℕ) : ℕ := ∑ i ∈ range j, L.columns i
/-- All columns, the columns of one of the four layers, and the rows of the commitment. -/
def nu : ℕ := L.first L.polys
def nc : ℕ := (L.nu + 3) / 4
def nr : ℕ := 4 * (16 + L.points)
end Level

/-! ## Reading a proof -/

/-- A reader moves along a string, and may fail. -/
abbrev Reads := StateT ℕ Option
def many {α : Type} (n : ℕ) (p : Reads α) : Reads (List α) := draws p n
/-- The next n bits of B, lowest first. -/
def bits (B : Bytes) (n : ℕ) : Reads ℕ := fun a =>
  if a + n ≤ 8 * B.length then some (number B / 2 ^ a % 2 ^ n, a + n) else none
def octet (B : Bytes) : Reads (Fin 256) := Fin.ofNat 256 <$> bits B 8
/-- 44 bits that hold a number below P. -/
def element (B : Bytes) : Reads F := do
  let v ← bits B 44
  if v < Moulin.P then pure (v : F) else failure

structure Message where
  root : Bytes
  (test later : List F)
  (q1 q2 : List (List F))
  (v vbar : List F)
  nonce : ℕ
  cols : List F
  salts : Bytes
  nodes : List Bytes

def parse (L : Level) (B : Bytes) : Reads Message := do
  let root ← many L.hash (octet B)
  let test ← many (L.tests * (L.nc + L.queries)) (element B)
  let later ← many 671 (element B)
  let q1 ← many L.reps (many (L.d1 + 1) (element B))
  let q2 ← many L.reps (many L.d2 (element B))
  let v ← many (L.points * L.nu) (element B)
  let vbar ← many (L.points * 4 * L.queries) (element B)
  let nonce ← bits B 64
  let cols ← many (L.queries * 64) (element B)
  let salts ← many (L.queries * L.salt) (octet B)
  let n ← bits B 16
  if L.queries * 13 < n then failure
  let nodes ← many n (many L.hash (octet B))
  pure ⟨root, test, later, q1, q2, v, vbar, nonce, cols, salts, nodes⟩
/-- The message ends in the last byte of B, and the bits after it are zero. -/
def decode (L : Level) (B : Bytes) : Option Message := do
  let (m, a) ← parse L B 0
  if (a + 7) / 8 = B.length ∧ number B / 2 ^ a = 0 then some m else none

/-! ## Hashes and challenges -/

def elements (v : List F) : Bytes := v.flatMap fun x => le 8 x.val
/-- Bytes, elements or a number, under a tag. -/
def tagged (t : String) (x : Bytes) : Bytes := strings [label t, x]
def taggedF (t : String) (v : List F) : Bytes := encodeString (label t) ++ leftEncode v.length ++ elements v
def taggedN (t : String) (n : ℕ) : Bytes := encodeString (label t) ++ leftEncode n
/-- The stream of challenges under a tag, after the transcript T. -/
def challenges (H : Hash) (l : String) (T : Bytes) (t : String) : Flow := H l (T ++ strings [label "challenge", label t])
def digest (H : Hash) (L : Level) (l : String) (x : Bytes) : Bytes := Mldsa.read (H l x) 0 L.hash

/-- The statement, as the transcript takes it. Signed numbers are written in two's complement. -/
def statement (L : Level) (s : Input) : Bytes :=
  taggedN "lambda" L.lambda ++ tagged "party" s.party ++ tagged "content" s.content ++ taggedN "attempt" s.attempt ++
  tagged "challenge" (s.challenge.flatMap fun c => le 1 (c % 2 ^ 8).toNat) ++
  tagged "rotation" (s.rotation.flatMap fun x => le 2 (x % 2 ^ 16).toNat) ++
  tagged "shifts" (s.shifts.flatMap (le 1)) ++ tagged "shells" ((s.low ++ s.high).flatMap (le 4)) ++
  taggedF "link challenge" s.lambda ++ taggedF "sent" [s.sent] ++ taggedF "links" s.links ++ taggedN "b" s.b ++
  taggedF "half b2" [s.halfB2] ++ taggedN "multiplier" s.m0 ++ tagged "block context" s.context ++
  tagged "block" (s.block.take L.hash) ++ taggedF "opened" s.opened

/-- An element by rejection: the low 44 bits of six bytes, kept below P. -/
def sample (f : Flow) : Reads F :=
  firstKept 6 (fun x => if number x % 2 ^ 44 < Moulin.P then some (number x % 2 ^ 44 : ℕ) else none) f
/-- A matrix of elements, row by row. -/
def matrix (f : Flow) (rows n : ℕ) : Option (List (List F)) := (many rows (many n (sample f)) 0).map (·.1)
/-- A position of the coset: the low 13 bits of four bytes. -/
def position (f : Flow) : Reads ℕ := fun a => some (number (Mldsa.read f a 4) % 2 ^ 13, a + 4)
/-- The values of a list that are kept, each at its first place. -/
def fresh {α : Type} (keep : α → Prop) (l : List α) : List α :=
  l.foldl (fun v x => if keep x ∧ x ∉ v then v ++ [x] else v) []
/-- The first n distinct values that are kept, if the draws give that many. -/
def distinct {α : Type} (draw : Reads α) (keep : α → Prop) (n : ℕ) : Option (List α) :=
  if h : ∃ m, ∃ p ∈ many m draw 0, (fresh keep p.1).length = n then (many (Nat.find h) draw 0).map (fresh keep ·.1)
  else none

/-! ## Polynomials -/

/-- The value at x of the polynomial with coefficients c, lowest first. -/
def eval (c : List F) (x : F) : F := ∑ i ∈ range c.length, c.getD i 0 * x ^ i
/-- The value at x of the polynomial of degree below n that is one at i + 1 and zero at the other numbers from 1 to n. -/
def lagrange (n i : ℕ) (x : F) : F := ∏ j ∈ (range n).erase i, (x - (j + 1 : ℕ)) / ((i + 1 : ℕ) - (j + 1 : ℕ))
/-- The n entries of a list from place i on. -/
def part {α : Type} (l : List α) (i n : ℕ) : List α := (l.drop i).take n

/-! ## The opening of the block's commitment -/

/-- The point of position p: the coset of 7^1000003 under a root of order 2^13, with 32 positions in a row on one coset of the
subgroup of order 32. -/
def point (p : ℕ) : F := 7 ^ 1000003 * (148483674554 ^ 16) ^ (p % 32 * 256 + p / 32)

section
variable (L : Level) (m : Message) (e : List F)
/-- The value at x of the combination of layer k that the proof sends for the point e_i. -/
def combined (x : F) (i k : ℕ) : F :=
  ∑ c ∈ range L.nc, (if k * L.nc + c < L.nu then lagrange (L.nc + L.queries) c x * m.v.getD (i * L.nu + (k * L.nc + c)) 0 else 0) +
  ∑ t ∈ range L.queries, lagrange (L.nc + L.queries) (L.nc + t) x * m.vbar.getD ((i * 4 + k) * L.queries + t) 0
/-- The matrix with entries e_i^(16 + j). -/
def powers : Matrix (Fin L.points) (Fin L.points) F := fun i j => e.getD i 0 ^ (16 + j.val)
/-- The rows of layer k at x: the 16 opened ones, then those that make each combination true. -/
def layer (top : List F) (x : F) (k : ℕ) : List F :=
  top ++ List.ofFn ((powers L e)⁻¹.mulVec fun i => combined L m x i k - eval top (e.getD i 0))
/-- The values in the leaf at x, the n-th opened one: all rows, then the masks that make the degree test true. -/
def leafValues (γ : List (List F)) (n : ℕ) (x : F) : List F :=
  let rows := (List.range 4).flatMap fun k => layer L m e (part m.cols ((n * 4 + k) * 16) 16) x k
  rows ++ (List.range L.tests).map fun k => eval (part m.test (k * (L.nc + L.queries)) (L.nc + L.queries)) x -
    ∑ i ∈ range L.nr, (γ.getD k []).getD i 0 * rows.getD i 0
/-- The value of polynomial j at the point e_i. Its last column holds the top coefficients, moved down so that the degree
bound is met exactly. -/
def value (i j : ℕ) : F :=
  let a := i * L.nu + L.first j
  let last := L.columns j - 1
  let x := e.getD i 0
  eval (part m.v a last) (x ^ 16) +
    m.v.getD (a + last) 0 * (x ^ 16) ^ last / x ^ (16 * L.columns j + L.points - (L.degree j + 1))
end

/-- One level of a Merkle tree. Known nodes are listed by rising place. A node whose sibling is not known takes the next of
the nodes ns. -/
def climb (node : Bytes → Bytes → Bytes) : List (ℕ × Bytes) → List Bytes → Option (List (ℕ × Bytes) × List Bytes)
  | [], ns => some ([], ns)
  | [(i, d)], ns => match ns with
    | [] => none
    | s :: ns => some ([(i / 2, if i % 2 = 0 then node d s else node s d)], ns)
  | (i, d) :: (j, d') :: rest, ns =>
    if i % 2 = 0 ∧ j = i + 1 then (climb node rest ns).map fun r => ((i / 2, node d d') :: r.1, r.2)
    else match ns with
      | [] => none
      | s :: ns => (climb node ((j, d') :: rest) ns).map fun r => ((i / 2, if i % 2 = 0 then node d s else node s d) :: r.1, r.2)
/-- The leaves and all of the nodes lead to this root in 13 levels. -/
def LeadsTo (node : Bytes → Bytes → Bytes) (leaves : List (ℕ × Bytes)) (nodes : List Bytes) (root : Bytes) : Prop :=
  (List.range 13).foldlM (fun s _ => climb node s.1 s.2) (leaves, nodes) = some ([(0, root)], [])

/-- The rebuilt leaves at the positions lead to the root. -/
def Opens (H : Hash) (L : Level) (context : Bytes) (m : Message) (γ : List (List F)) (e : List F) (positions : List ℕ) :
    Prop :=
  LeadsTo (fun l r => digest H L "glaze-proof/node" (l ++ r))
    (positions.zipIdx.map fun (p, n) => (p, digest H L "glaze-proof/leaf" (encodeString context ++ le 4 p ++
      elements (leafValues L m e γ n (point p)) ++ part m.salts (n * L.salt) L.salt)))
    m.nodes m.root

/-! ## The IOP -/

/-- The sum of the products of weights and values. -/
def combine (γ x : List F) : F := (List.zipWith (· * ·) γ x).sum
/-- The two relations of one repetition, with the challenges γ, at the point x, where the rows have the values row and the
masks the values m1 and m2. The constant term that Q2 leaves out follows from the targets. -/
def Relations (s : Input) (γ q1 q2 : List F) (x : F) (row : ℕ → F) (m1 m2 : F) : Prop :=
  let c := (combine (γ.drop 103) ((globals s).map (·.target)) - ∑ h ∈ range 16, eval q2 (h + 1 : ℕ) * (h + 1 : ℕ)) / 16
  (∏ h ∈ range 16, (x - (h + 1 : ℕ))) * (eval q1 x - m1) = combine γ (parallels.map (· row)) ∧
  eval q2 x * x + c = m2 + combine (γ.drop 103) ((globals s).map (·.form ⟨(lagrange 16 · x), fun p => row p.1⟩))
/-- What the witness adds to the committed rows: the opened leaf and the later entries at their places, and zero elsewhere. -/
def offsets (opened later : List F) : Place → F :=
  (leafPlaces.zip opened ++ laterPlaces.zip later).foldl (fun d x => Function.update d x.1 x.2) 0
/-- The relations hold in each repetition and at each point. A row of the witness is its committed polynomial plus the
polynomial with the offsets at 1 to 16 and zeros at the next numbers. -/
def Checks (L : Level) (s : Input) (m : Message) (γ : List (List F)) (e : List F) : Prop :=
  ∀ k < L.reps, ∀ i < L.points, Relations s (γ.getD k []) (m.q1.getD k []) (m.q2.getD k []) (e.getD i 0)
    (fun r => value L m e i r + ∑ c ∈ range 16, offsets s.opened m.later (r, c) * lagrange (16 + L.points) c (e.getD i 0))
    (value L m e i (146 + k)) (value L m e i (146 + L.reps + k))

/-! ## The two calls -/

/-- The verdict on the proof B for the statement s. -/
def verify (H : Hash) (L : Level) (s : Input) (B : Bytes) : Option (core.result.Result Unit proof.Refusal) :=
  if ¬ WellFormed s then some (.Err .Malformed) else
  match decode L B with
  | none => some (.Err .Malformed)
  | some m =>
    if digest H L "glaze-proof/block-commitment" (encodeString s.context ++ m.root ++ elements m.test) ≠ s.block.take L.hash
    then some (.Err .Block) else do
    let γtest ← matrix (challenges H "glaze-proof/block" (tagged "context" s.context ++ tagged "root" m.root) "degree test")
      L.tests L.nr
    let draw := challenges H "glaze-proof/transcript"
    let T := statement L s ++ tagged "root" m.root ++ taggedF "test" m.test ++ taggedF "post" m.later
    let γ ← matrix (draw T "combination") L.reps 762
    let T := T ++ (m.q1 ++ m.q2).flatMap (taggedF "q")
    let e ← distinct (sample (draw T "points")) (2 ^ 20 ≤ ·.val) L.points
    let T := T ++ taggedF "evaluations" m.v ++ taggedF "masked evaluations" m.vbar ++ taggedN "nonce" m.nonce
    if number (Mldsa.read (draw T "grind") 0 8) % 2 ^ 12 ≠ 0 then some (.Err .Grind) else do
    let drawn ← distinct (position (draw T "positions")) (fun _ => True) L.queries
    let positions := (List.range (2 ^ 13)).filter (· ∈ drawn)
    if ¬ Opens H L s.context m γtest e positions then some (.Err .Opening)
    else if ¬ Checks L s m γ e then some (.Err .Relation) else some (.Ok ())
/-- The same verdict as a bit. -/
def accepts (H : Hash) (L : Level) (s : Input) (B : Bytes) : Option Bool := (verify H L s B).map fun r => r = .Ok ()

/-- The digest of an attempt's leaf, filled with zeros to 64 bytes. -/
def leafDigest (H : Hash) (L : Level) (context : Bytes) (place : ℕ) (values : List F) (salt : Bytes) : Bytes :=
  digest H L "glaze-proof/attempt-leaf"
    (encodeString context ++ leftEncode place ++ leftEncode values.length ++ elements values ++ encodeString salt) ++
  List.replicate (64 - L.hash) 0

end Refine.Glaze.Argument
