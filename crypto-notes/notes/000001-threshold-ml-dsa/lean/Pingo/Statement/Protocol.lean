import Common.Threshold
import Common.Hardness
import Pingo.Relation.Statement
import Pingo.Masks.Statement.Piece
import Pingo.Seeds.Statement.Responses
import Pingo.Seeds.Statement.Toss
import Pingo.Folding.Statement.FiatShamir
import Pingo.Coin.Statement
import Pingo.Folding.Prime
import Pingo.Squares.Statement.Entries
import JointTest.Statement.Nonce
import JointTest.Statement.Steer

/-! # Pingo: the protocol

The nine steps of a signer, as a scheme of the common threshold game. A *pool* is a run that an operator starts with a
layout: a signer set, a number of blocks and their size. The steps Name, Coins, Roots, Toss and Ready (the last two are step 4) make it, and each
block then passes through Commit, Reveal, Score, Prove and Answer. The adversary is the network and the coordinator.

**Ideal here.**
* *Seeds.* Each group of parties has a tape of independent uniform values, which only its members can read. A value
  under a label and an input is one cell of the tape. Field values and vectors modulo `q` are exactly uniform.
* *Coins.* The engine is the functionality of `proofs/pingo.md`: it forms each `d` from a hidden coin and the bits of the tapes,
  shows it to the adversary, and lets a signer pass only if all honest signers have started on the name.
* *Hashes.* FIPS 204's hash is a random oracle on bytes. The protocol's hash has one random oracle for each label, on typed
  inputs, and its coins in the field are uniform. A commitment and the pads of its attempts are separate points.
* *Keys.* One key comes from a dealer, so the identifier of the key is a constant and is left out of the inputs. The matrix is
  uniform beside its seed.
* *Draws.* The 32 bytes of step 1, salts and `sd` are drawn uniformly, with no hash of fresh bytes, and the other private draws of an attempt are a parameter (`Draws`).

Messages are decoded values, and a test of shape stands for each test of length or encoding. All blocks of a pool have one
size, and blocks take their active sets in cyclic turns.

**Parameters.** The points, the strings under twist, the draws, the dealer and the rules of steering are fields of `Family`.
`Statement/Stock` (`design`) and `Statement/Ramp` fix them.

**Departures from the specification.** A signer serves each signer set that holds it. It tests its own entries in each list, where
the specification may put its own copy there. Covers are added byte by byte modulo 256, in place of exclusive or. No step
notes a release, so claims count at approval (`Statement/Claim`) or at complete contents (`Statement/Contents`).

**The tests of the specification.** (C1) `Desk.step`; (C2), (C4), (C5) `pooling`; (C3) `roots`; (C6) `Desk.step` and `reveal`; (C7) `score`;
(C8) `blocking` and `proving`; (C9), (C10) `prove`; (C11) `answer` and `checked`; (C12) `blocking`; (C13) `checked`. Of (C14) `blocking` tests the set alone, as the game has one key and one description and each party keeps its own approvals. A Reveal with no approval for the signer set uses the block up, where (C14) changes nothing. -/
noncomputable section
namespace Pingo
open Classical Finset Function
open Common
open Common.Threshold
open Coin (Row Score CoinBits)
open Relation (Leaf Later Rule Shared Sent)

/-- The field of the check. -/
abbrev F := ZMod prime
/-- The number of a block or an attempt, or a count of them. -/
abbrev Serial := Fin (2 ^ 16)
/-- 32 bytes. -/
abbrev Salt := Fin 32 → Fin 256
/-- 48 bytes. -/
abbrev Sd := Fin 48 → Fin 256
/-- A nonce, with its eleven polynomials in a row. -/
abbrev Nonce := Fin (11 * 256) → ℤ
abbrev Challenge := Fin 256 → ℤ

/-- What a string under the label twist gives: the shift of the rank, the exact rotation, the integer matrix of the relation,
and the test for a void rotation. -/
structure Twists where
  (W : Type) [finite : Fintype W] [some : Nonempty W]
  (shift : W → ℤ) (turn : W → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (matrix : W → Fin 257 → Fin 257 → ℤ) (void : W → Prop)
attribute [instance] Twists.finite Twists.some

/-- What a party holds for one active set: the first part of its share modulo `q`, its rest, and `κ`. -/
structure Part where (share : Vec 5 Fq) (rest : Fin 11 → Fin 256 → ℝ) (kappa : Fin 128 → ℤ)

/-- The private draws of an attempt. `Held` is what a signer keeps hidden between them. -/
structure Draws (W : Type) where
  Held : Type
  /-- Step 3: the rounded direction `a` and `u`. -/
  fix : PMF ((Leaf → ℤ) × Held)
  /-- Step 5: the nonce, under the string of the toss. -/
  commit : Mat → Part → W → (Leaf → ℤ) → Held → PMF (Nonce × Held)
  /-- Step 7: the score at a challenge. -/
  score : Part → Challenge → Held → PMF (ℤ × Held)
  /-- Step 8: the radius at 112 bits. -/
  radius : Held → PMF ℤ

/-- The public output of the dealer: the matrix with its seed, all of `t`, and further public values. -/
structure Public (X : Type) where (key : KeyOnly.Public) (more : X)

/-- A pick of the steering: the commitment hash and the challenge. -/
structure Pick where (ct : Seed) (c : Challenge)
/-- Steering on `μ` and the opened sum `x`: 64 candidates, their challenges, and the pick. -/
def steer (ρ : JointTest.Rules) (k : KeyOnly.Public) (mu : Bytes) (x : Pad 10) : P (Option Pick) := do
  let y ← each 64 fun j => call (mu ++ w1Encode (ρ.high k x j))
  let c ← JointTest.challenges (fun ct => call (List.ofFn ct)) y
  pure ((ρ.pick k x c).map fun j => ⟨JointTest.seedOf (y j), c j⟩)

/-- The public description of a design: the row, the points of the signers, rotations, draws, the dealer and the rules of
steering. -/
structure Family where
  row : Row
  places : Places row.T F
  tw : Twists
  draws : Draws tw.W
  X : Type
  /-- The dealer draws the key, public values, and a part for each party and active set. It reads no matrix. -/
  deal : PMF (Pair × X × (Fin row.N → Finset (Fin row.N) → Part))
  rules : JointTest.Rules
variable {Γ : Family} {Q α β : Type} {R : Q → Type}

abbrev Party (Γ : Family) := Fin Γ.row.N
abbrev Place (Γ : Family) := Fin Γ.row.T
abbrev Slot (Γ : Family) := Fin Γ.row.active
/-- A pool: the signer set in rising order, the number of blocks and the number of attempts in a block. -/
structure Layout (Γ : Family) where (S : Place Γ ↪o Party Γ) (blocks size : Serial)

/-! ## Turns -/
/-- The number of turns: `T`, or one if all signers are active. -/
def Family.turns (Γ : Family) : ℕ := if Γ.row.active = Γ.row.T then 1 else Γ.row.T
/-- The place in slot `a` of turn `n`, for a place `j` that shows that there are places. -/
def Family.seat (Γ : Family) (j : Place Γ) (n : ℕ) (a : Slot Γ) : Place Γ := ⟨(n % Γ.turns + a) % Γ.row.T, Nat.mod_lt _ j.pos⟩
/-- Place `j` is active in turn `n`, or in block `n`. -/
def Family.Active (Γ : Family) (n : ℕ) (j : Place Γ) : Prop := ∃ a, Γ.seat j n a = j
/-- The slots of the keepers. -/
def Keeps (a : Slot Γ) : Prop := a.val ≤ Γ.row.f
def Family.actives (Γ : Family) (n : ℕ) : Finset (Place Γ) := {j | Γ.Active n j}
def Family.keepers (Γ : Family) (n : ℕ) : Finset (Place Γ) := {j | ∃ a, Keeps a ∧ Γ.seat j n a = j}
/-- The active set of a block, as a set of parties. -/
def Layout.team (L : Layout Γ) (n : ℕ) : Finset (Party Γ) := (Γ.actives n).map L.S.toEmbedding
/-- The turn is that of some block of the pool. -/
def Layout.Uses (L : Layout Γ) (n : Place Γ) : Prop := n.val < Γ.turns ∧ n.val < L.blocks
/-- The depth of the tree of a block. -/
def Layout.depth (L : Layout Γ) : ℕ := Nat.clog 2 L.size

/-! ## Messages -/
/-- Step 3: the masked `κ` for each own turn, and the root for each own block. -/
structure Roots (Γ : Family) where (kappa : Place Γ → Option (Fin 128 → ℤ)) (root : Serial → Option Dig)
/-- The message has an entry exactly where place `j` is active, and each masked `κ` has its length. -/
def Roots.Shaped (L : Layout Γ) (j : Place Γ) (m : Roots Γ) : Prop :=
  (∀ n, ((m.kappa n).isSome ↔ L.Uses n ∧ Γ.Active n j) ∧
    ∀ v ∈ m.kappa n, ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) ∧
  ∀ b, (m.root b).isSome ↔ b < L.blocks ∧ Γ.Active b j
/-- Step 8: the salt, the path, the masked entries and the folding. -/
structure Proof where (salt : Salt) (path : List Dig) (leaf : Leaf → ℤ) (later : Later → ℤ) (pairs : Fin 9 → F × F) (last : F)
/-- Cells for the attempts of a block, and zero past them. -/
abbrev Cells := Serial → Pad 10
/-- The masked coins of a pool, by block and attempt, and zero past them. -/
abbrev Coins := Serial → Serial → Score

/-! ## Hashes -/
/-- What names a proof. -/
structure Name (Γ : Family) where (pid : Dig) (b : Serial) (i : Party Γ) (ct : Dig) (k : Serial) (pick : Seed)
/-- The uses of the hash that give a digest alone. -/
inductive Point (Γ : Family)
  | pool (L : Layout Γ) (list : Place Γ → Salt)
  | leaf (pid : Dig) (b k : Serial) (i : Party Γ) (salt : Salt) (v : Leaf → ℤ)
  | node (pid : Dig) (b : Serial) (i : Party Γ) (p : ℕ) (x y : Dig)
  | list (pid : Dig) (m : Place Γ → Roots Γ)
  | turn (lst dig : Dig) (d : Coins) (a : Fin (Γ.row.f + 1) → F)
  | commit (pid : Dig) (b : Serial) (i : Party Γ) (sd : Sd)
  | sum (pid : Dig) (b : Serial) (x : Cells)
  | content (tr : Dig) (b : Serial) (mu : Bytes) (cm : Slot Γ → Dig) (sum : Dig)
/-- The labels apart from fold and view, and FIPS 204's hash. -/
inductive Other (Γ : Family)
  | digest (p : Point Γ)
  | twist (tr : Dig) (b k : Serial) (i : Party Γ)
  | pad (pid : Dig) (b : Serial) (i : Party Γ) (sd : Sd) (k : Serial)
  | cover (ct : Dig) (j i : Party Γ) (gate : Salt)
  | lock (vw : Dig) (i : Party Γ) (key : F)
  | fips (y : Bytes)
abbrev Other.Ans : Other Γ → Type
  | digest _ => Dig | twist .. => Γ.tw.W | pad .. => Pad 10 | cover .. => Sd | lock .. => Vec 5 Fq | fips _ => Out
def Other.law : (z : Other Γ) → PMF z.Ans | digest _ | twist .. | pad .. | cover .. | lock .. | fips _ => unif _
/-- The input of the first call of a folding. -/
structure First (Γ : Family) where (name : Name Γ) (sent : Score) (leaf : Leaf → ℤ) (later : Later → ℤ)
/-- The input of a view. -/
structure View (Γ : Family) where (ct : Dig) (k : Serial) (pick : Seed) (o : Slot Γ → Score) (π : Slot Γ → Proof)
abbrev Family.shape (Γ : Family) : Folding.Shape := ⟨First Γ, View Γ, Other Γ, Other.Ans, Dig, 37, 9, Γ.row.active⟩
/-- All random oracles: the stages of the folding, the view, and the others. -/
abbrev Ora (Γ : Family) := Folding.Call Γ.shape F
abbrev Ora.Ans : Ora Γ → Type := Folding.Ans Γ.shape F
/-- The random oracle model. -/
def rom (Γ : Family) : Env (Ora Γ) Ora.Ans := .random (Folding.answers (unif Dig) (unif F) Other.law)

/-! ## Tapes and coins -/
/-- The integer masks: of `κ` in a turn, of the leaf in a block, and of the later entries of a proof. -/
inductive Masked (Γ : Family)
  | kappa (pid : Dig) (n : Place Γ) (i : Party Γ) (t : Fin 128)
  | leaf (pid : Dig) (b : Serial) (i : Party Γ) (e : Leaf)
  | later (ct : Dig) (k : Serial) (i : Party Γ) (e : Later)
  deriving Fintype
def Masked.size : Masked Γ → ℕ | kappa .. => Relation.kappaSize | leaf _ _ _ e => e.size | later _ _ _ e => e.size
/-- The values in the field: the 19 masks of a folding, the toss, and the key, blind and pad toward a keeper. -/
inductive Elem (Γ : Family)
  | fold (ct : Dig) (k : Serial) (i : Party Γ) (m : Option (Fin 9 × Bool))
  | toss (lst : Dig) | key (vw : Dig) (i : Party Γ) | blind (vw : Dig) (i : Party Γ) | pad (vw : Dig) (i : Party Γ)
  deriving Fintype
/-- The cells on the tape of a group. -/
inductive Cell (Γ : Family)
  | bit (pid : Dig) (b k : Serial) (p : Place Γ) (l : Fin 13) | piece (x : Masked Γ) | elem (x : Elem Γ)
  | gate (ct : Dig) (j i : Party Γ) | mask (vw : Dig)
  deriving Fintype
abbrev Cell.Ans : Cell Γ → Type
  | bit .. => Bool | piece _ => Fin 256 → Bool | elem _ => F | gate .. => Salt | mask _ => Vec 5 Fq
instance (c : Cell Γ) : Fintype c.Ans := by cases c <;> infer_instance
instance (c : Cell Γ) : Inhabited c.Ans := by cases c <;> infer_instance
/-- The tapes of all groups. -/
abbrev Tapes (Γ : Family) := Finset (Party Γ) → (c : Cell Γ) → c.Ans
/-- The group that holds the seed of the set `U`. -/
def Layout.group (L : Layout Γ) (U : Sets Γ.row.T Γ.row.f) : Finset (Party Γ) := Seeds.group L.S.toEmbedding U
/-- The fair bits of all coins. -/
abbrev Fair (Γ : Family) := Dig → Serial → Serial → CoinBits Γ.row.nE
instance : Fintype (Fair Γ) := @Pi.instFintype _ _ _ _ fun _ => inferInstanceAs (Fintype (Serial → Serial → _))
/-- The state of the ideal resources: the tapes, the fair bits of all coins, who has started on a name, and who has passed,
with which digest. -/
structure Ideal (Γ : Family) where
  (tapes : Tapes Γ) (fair : Fair Γ)
  (started : Dig → Layout Γ → Party Γ → Prop) (passed : Dig → Layout Γ → Party Γ → Option Dig)
/-- The masked coins of a name: each coin plus the masks of the active signers. -/
def Ideal.coins (z : Ideal Γ) (pid : Dig) (L : Layout Γ) : Coins := fun b k => if b < L.blocks ∧ k < L.size then
  Coin.masked (Γ.row.coin (z.fair pid b k)) (Γ.actives b) fun j =>
    (Coin.mask j fun l U => z.tapes (L.group U) (.bit pid b k j l) : ℕ) else 0
/-- What a party or the adversary asks of the resources. -/
inductive Ask (Γ : Family)
  | read (G : Finset (Party Γ)) (c : Cell Γ) | start (pid : Dig) (L : Layout Γ) | result (pid : Dig) (L : Layout Γ)
  | peek (pid : Dig) (L : Layout Γ) | pass (pid : Dig) (L : Layout Γ) (i : Party Γ) (dig : Dig)
abbrev Ask.Ans : Ask Γ → Type
  | read _ c => c.Ans | start .. => Unit | result .. => Option (Coins × Dig) | peek .. => Option Coins | pass .. => Unit
/-- The resources. A member reads the tape of its group, and others get a fixed value. The adversary sees the masked coins once
an honest signer has started, and it lets a signer pass, once, if all honest signers of the set have started. -/
def Ideal.answer (bad : Party Γ → Prop) (who : Option (Party Γ)) : (x : Ask Γ) → Ideal Γ → x.Ans × Ideal Γ
  | .read G c, z => (if ∃ i ∈ who, i ∈ G then z.tapes G c else default, z)
  | .start pid L, z => ((), { z with started := fun p M i => z.started p M i ∨ p = pid ∧ M = L ∧ i ∈ who ∧ ¬ bad i })
  | .result pid L, z => (who.bind fun i => (z.passed pid L i).map (z.coins pid L, ·), z)
  | .peek pid L, z => (if ∃ i, z.started pid L i then some (z.coins pid L) else none, z)
  | .pass pid L i dig, z => ((), if who = none ∧ (∀ j, ¬ bad (L.S j) → z.started pid L (L.S j)) ∧ z.passed pid L i = none then
      { z with passed := fun p M l => if p = pid ∧ M = L ∧ l = i then some dig else z.passed p M l } else z)

/-! ## Code -/
/-- The code of a party calls oracles and resources. -/
abbrev Code (Γ : Family) := Prog (Ora Γ ⊕ Ask Γ) (Two Ora.Ans Ask.Ans)
def ora (z : Other Γ) : Code Γ z.Ans := call (R := Two Ora.Ans Ask.Ans) (.inl (.other z))
def ask (x : Ask Γ) : Code Γ x.Ans := call (R := Two Ora.Ans Ask.Ans) (.inr x)
def H (p : Point Γ) : Code Γ Dig := ora (.digest p)
/-- One action for each index of a finite type. -/
def every {ι : Type} [Fintype ι] (f : ι → Prog Q R β) : Prog Q R (ι → β) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)
/-- One action for each number below `n`, and the value `z` past them. -/
def below (n : Serial) (z : β) (f : Serial → Prog Q R β) : Prog Q R (Serial → β) :=
  (fun v k => if h : k.val < n.val then v ⟨k, h⟩ else z) <$> each n.val fun k => f (k.castLE n.2.le)
/-- The formatted message of pure ML-DSA, from a context string and a message. -/
def format (m : Bytes × Bytes) : Bytes := 0 :: Fin.ofNat 256 m.1.length :: m.1 ++ m.2

section Steps
variable (L : Layout Γ) (j : Place Γ)
/-- The cell `c` on the tapes of all sets, as signer `j` reads them. -/
def cells (c : Cell Γ) : Code Γ (Sets Γ.row.T Γ.row.f → c.Ans) := every fun U => ask (.read (L.group U) c)
/-- The pieces of an integer mask. -/
def pieces (x : Masked Γ) : Code Γ (Sets Γ.row.T Γ.row.f → ℤ) :=
  (fun v U => Masks.read (x.size + 43) (Masks.fill (v U)) 0) <$> cells L (.piece x)
/-- The cell `c` on the tape of the pair with each other signer. -/
def pairs (c : Cell Γ) : Code Γ (Place Γ → c.Ans) := every fun l => ask (.read {L.S j, L.S l} c)
/-- The table of pads that signer `j` reads: the entry of a pair is the value of its other end. -/
def across {Y : Type} (v : Place Γ → Y) (l l' : Place Γ) : Y := if l = j then v l' else v l
/-- The bits behind the mask of the score of place `p`. -/
def bits (pid : Dig) (b k : Serial) (p : Place Γ) : Code Γ (Fin 13 → Sets Γ.row.T Γ.row.f → Bool) :=
  every fun l => cells L (.bit pid b k p l)
/-- The pieces of all masks and bit sums of a proof by place `p`. -/
def masksOf (n : Name Γ) (turn p : Place Γ) : Code Γ (Shared (Sets Γ.row.T Γ.row.f → ℤ)) := do
  let κ ← every fun t => pieces L (.kappa n.pid turn n.i t); let x ← every fun e => pieces L (.leaf n.pid n.b n.i e)
  let y ← every fun e => pieces L (.later n.ct n.k n.i e); let s ← bits L n.pid n.b n.k p
  pure ⟨κ, x, y, fun l U => (s l U).toNat⟩
/-- The pieces of the 19 masks of its folding. -/
def foldsOf (n : Name Γ) : Code Γ (Option (Fin 9 × Bool) → Sets Γ.row.T Γ.row.f → F) :=
  every fun m => cells L (.elem (.fold n.ct n.k n.i m))
/-- The turn of a block, as a place. -/
def turnOf (b : Serial) : Place Γ := ⟨b % Γ.turns % Γ.row.T, Nat.mod_lt _ j.pos⟩

/-- The subtree of height `d` at the position `p`. -/
def tree (node : ℕ → Dig → Dig → Prog Q R Dig) (leaf : ℕ → Dig) : (d p : ℕ) → Prog Q R Dig
  | 0, p => pure (leaf p)
  | d + 1, p => do node p (← tree node leaf d (2 * p)) (← tree node leaf d (2 * p + 1))
/-- The siblings of the position `p` at the height `d`, for `n` levels up. -/
def path (node : ℕ → Dig → Dig → Prog Q R Dig) (leaf : ℕ → Dig) : (n d p : ℕ) → Prog Q R (List Dig)
  | 0, _, _ => pure []
  | n + 1, d, p => do pure ((← tree node leaf d (p ^^^ 1)) :: (← path node leaf n (d + 1) (p / 2)))
/-- The root that a path gives, from the value `x` at the position `p`. -/
def climb (node : ℕ → Dig → Dig → Prog Q R Dig) : (p : ℕ) → Dig → List Dig → Prog Q R Dig
  | _, x, [] => pure x
  | p, x, y :: l => do climb node (p / 2) (← if p % 2 = 0 then node (p / 2) x y else node (p / 2) y x) l
/-- The leaves by position: leaf `k` at `2^depth + k`, and zero past the last. -/
def placed (leaf : Serial → Dig) (p : ℕ) : Dig :=
  if h : p - 2 ^ L.depth < L.size then leaf ⟨_, h.trans L.size.2⟩ else 0

/-- A vector of 512 places as a sequence. -/
def seq (x : Fin 512 → F) (i : ℕ) : F := if h : i < 512 then x ⟨i, h⟩ else 0
/-- The claim on values or points `s`, with the last place `x`, under the weights `γ`. -/
def claim (P : Relation.Public) (s : Shared F) (x : F) (w : Fin 37 → F) : Folding.Triple F :=
  let γ (ρ : Rule) := w (.ofNat _ ρ.index)
  ⟨seq (Relation.X P s x), seq (Relation.Y P s γ), Relation.Z Γ.row P s γ⟩
/-- The masks of the nine levels. -/
def levels (μ : Option (Fin 9 × Bool) → F) (l : Fin 9) : F × F := (μ (some (l, false)), μ (some (l, true)))
/-- What a checker reads of the proof by place `p`: its name, the public values, the masked `κ`, the proof and its coins. -/
structure Item (Γ : Family) where
  (name : Name Γ) (P : Relation.Public) (p : Place Γ) (κ : Fin 128 → ℤ) (π : Proof) (coins : Folding.Coins Γ.shape F)
/-- The point of signer `j` of the check value of one proof. -/
def Item.point (x : Item Γ) : Code Γ F := do
  let r ← masksOf L x.name (turnOf j x.name.b) x.p; let u ← foldsOf L x.name
  let μ m := Γ.places.point (without x.p (u m)) j
  pure (Folding.point 9 x.π.pairs x.coins.s x.π.last x.coins.γ (levels μ)
    (claim (Γ := Γ) x.P (Relation.points Γ.places x.p r ⟨x.κ, x.π.leaf, x.π.later⟩ j) (μ none) x.coins.w))
end Steps

/-! ## The vault: all that reads a secret -/
/-- The secrets of one attempt. -/
structure Secret (Γ : Family) where (leaf : Leaf → ℤ) (salt : Salt) (held : Γ.draws.Held) (nonce : Nonce := 0) (score : ℤ := 0)
/-- The secrets of one pool: those of each attempt, and `sd` for each block. -/
structure Vault (Γ : Family) where (att : Serial → Serial → Option (Secret Γ)) (sd : Serial → Sd)
def Vault.put (v : Vault Γ) (b k : Serial) (x : Secret Γ) : Vault Γ := { v with att := update v.att b (update (v.att b) k (some x)) }
/-- What the public steps ask of the vault. -/
inductive Act (Γ : Family)
  | fresh | start (pid : Dig) | result (pid : Dig) | kappa (pid : Dig) (n : Place Γ) | leaf (pid : Dig) (b k : Serial)
  | point (lst : Dig) | commit (pid : Dig) (b : Serial) | cells (pid : Dig) (b k : Serial) (w : Γ.tw.W)
  | gate (ct : Dig) (i : Party Γ) | reply (ct : Dig) (b : Serial) | score (pid : Dig) (b k : Serial) (c : Challenge)
  | prove (n : Name Γ) (P : Relation.Public)
  | answer (vw ct : Dig) (b k : Serial) (c : Challenge) (γ : Slot Γ → F) (x : Slot Γ → Item Γ)
abbrev Act.Ans : Act Γ → Type
  | fresh => Salt | start _ => Unit | result _ => Option (Coins × Dig) | kappa .. => Fin 128 → ℤ | leaf .. => Dig
  | point _ => F | commit .. => Dig | cells .. => Pad 10 | gate .. => Salt | reply .. => Sd | score .. => Score
  | prove .. => Option Proof | answer .. => (Slot Γ → Option F) × Option (Vec 5 Fq)

section Vault
variable (A : Mat) (part : Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ)
/-- Step 8 on the secrets `a`: the entries, their masks and lengths, and the folding. The path is added later. -/
def prove (n : Name Γ) (P : Relation.Public) (a : Secret Γ) : Code Γ (Option Proof) := do
  let ϱ ← sample (Γ.draws.radius a.held)
  let r := Relation.masks j (← masksOf L n (turnOf j n.b) j); let κ := (part (L.team n.b)).kappa
  ((⟨κ, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩ : Squares.Secrets).entries Γ.row P).elim (pure none) fun val => do
    let v := val.masked r
    if v.Lengths Γ.row then
      let h : Dig × (Fin 37 → F) ← onOracles (call (R := Ora.Ans) (.first ⟨n, P.sent, v.leaf, v.later⟩))
      let u ← foldsOf L n; let μ m := value (without j (u m))
      let g := claim (Γ := Γ) P (val.map Int.cast) (μ none) h.2
      let (t, _) ← onOracles ((Folding.fold 9 g.X g.Y (levels μ)).serve (Folding.chain (S := Γ.shape)) (0, h.1))
      pure (some ⟨a.salt, [], v.leaf, v.later, t.v, t.x⟩)
    else pure none
/-- How the vault of signer `j` in a pool with the layout `L` answers. -/
def Vault.answer : (x : Act Γ) → Vault Γ → Code Γ (x.Ans × Vault Γ)
  | .fresh, v => (·, v) <$> sample (unif Salt)
  | .start pid, v => (·, v) <$> ask (.start pid L)
  | .result pid, v => (·, v) <$> ask (.result pid L)
  | .kappa pid n, v => (fun r => (fun t => (part (L.team n)).kappa t + value (without j (r t)), v)) <$>
      every fun t => pieces L (.kappa pid n (L.S j) t)
  | .leaf pid b k, v => do
    let r ← every fun e => pieces L (.leaf pid b (L.S j) e)
    let (a, h) ← sample Γ.draws.fix; let salt ← sample (unif Salt)
    (·, v.put b k { leaf := a, salt, held := h }) <$>
      H (.leaf pid b k (L.S j) salt fun e => a e - e.centre + value (without j (r e)))
  | .point lst, v => (fun r => (Γ.places.point r j, v)) <$> cells L (.elem (.toss lst))
  | .commit pid b, v => do
    let sd ← sample (unif Sd)
    (·, { v with sd := update v.sd b sd }) <$> H (.commit pid b (L.S j) sd)
  | .cells pid b k w, v => (v.att b k).elim (pure (0, v)) fun a => do
    let (y, h) ← sample (Γ.draws.commit A (part (L.team b)) w a.leaf a.held)
    pure (JointTest.cells (image A (JointTest.parts y)) + (← ora (.pad pid b (L.S j) (v.sd b) k)),
      v.put b k { a with nonce := y, held := h })
  | .gate ct i, v => (·, v) <$> ask (.read {L.S j, i} (.gate ct (L.S j) i))
  | .reply ct b, v => (fun u => (v.sd b + ∑ p, u p, v)) <$> every fun p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then do
      ora (.cover ct (L.S p) (L.S j) (← ask (.read {L.S p, L.S j} (.gate ct (L.S p) (L.S j))))) else pure 0
  | .score pid b k c, v => (v.att b k).elim (pure (0, v)) fun a => do
    let (n, h) ← sample (Γ.draws.score (part (L.team b)) c a.held)
    pure (Coin.shown n (Coin.mask j (← bits L pid b k j)), v.put b k { a with held := h, score := n })
  | .prove n P, v => (·, v) <$> (v.att n.b n.k).elim (pure none) (prove part L j n P)
  | .answer vw _ b k c γ x, v => do
    let z ← if Γ.Active b j then do
      let mask ← pairs L j (.mask vw)
      let lock ← if j ∈ Γ.keepers b then do
        ora (.lock vw (L.S j) (value (without j (← cells L (.elem (.key vw (L.S j))))))) else pure 0
      pure (some (Seeds.response (Γ.actives b) (Γ.keepers b) (across j mask) lock
        (modq (JointTest.parts ((v.att b k).elim 0 (·.nonce))).1 + scale c (part (L.team b)).share) j))
    else pure none
    let Δ ← every fun p => (x p).point L j
    (fun y => ((y, z), v)) <$> every fun p => if Keeps p then do
      let i := Γ.seat j b p
      let key ← cells L (.elem (.key vw (L.S i))); let blind ← cells L (.elem (.blind vw (L.S i)))
      let pad ← pairs L j (.elem (.pad vw (L.S i)))
      pure (some (Seeds.part Γ.places i key blind (across j pad) j (Folding.total γ Δ)))
    else pure none
end Vault

/-! ## The public steps -/
/-- The public steps call oracles and the vault. -/
abbrev Acts (Γ : Family) := Prog (Ora Γ ⊕ Act Γ) (Two Ora.Ans Act.Ans)
def act (x : Act Γ) : Acts Γ x.Ans := call (R := Two Ora.Ans Act.Ans) (.inr x)
def hash (z : Other Γ) : Acts Γ z.Ans := call (R := Two Ora.Ans Act.Ans) (.inl (.other z))
def dig (p : Point Γ) : Acts Γ Dig := hash (.digest p)
def fips (p : P α) : Acts Γ α := p.via fun y => hash (.fips y)
def nodeOf (pid : Dig) (b : Serial) (i : Party Γ) (p : ℕ) (x y : Dig) : Acts Γ Dig := dig (.node pid b i p x y)
/-- The picks of the attempts that are not void, with the scores sent. -/
abbrev Picks := Serial → Option (Pick × Score)
/-- The state of a block. An active signer keeps the digests of its leaves up to Prove. -/
inductive Block (Γ : Family)
  | idle | approved (ct : Dig) | rooted (x : Serial → Dig) | committed (x : Serial → Dig) (cm : Dig)
  | bound (x : Serial → Dig) (ct : Dig) (mu : Bytes) (cm : Slot Γ → Dig) (sum : Cells) | scored (x : Serial → Dig) (ct : Dig) (y : Picks)
  | proved (ct : Dig) (k : Serial) (c : Pick) (o : Score) (π : Proof) | used
/-- What a pool holds from its roots on. -/
structure Pool (Γ : Family) where (pid dig : Dig) (coins : Coins) (block : Serial → Block Γ)
/-- The stage of a pool. -/
inductive Stage (Γ : Family)
  | named (fresh : Salt) | started (pid : Dig) | rooted (x : Pool Γ) (own : Roots Γ)
  | tossed (x : Pool Γ) (m : Place Γ → Roots Γ) (lst : Dig) (y : F) | ready (x : Pool Γ) (m : Place Γ → Roots Γ) (tr : Dig)
  | ended
/-- What the coordinator sends. In Reveal, `n` names the run in which the application approved the message. -/
inductive In (Γ : Family)
  | coins (list : Place Γ → Salt) | roots | toss (m : Place Γ → Roots Γ) | ready (a : Fin (Γ.row.f + 1) → F)
  | commit (b : Serial) | reveal (n : ℕ) (b : Serial) (cm : Slot Γ → Dig) (sum : Cells ⊕ Dig) | score (b : Serial) (sd : Slot Γ → Sd)
  | prove (b k : Serial) (o : Slot Γ → Score) | answer (b k : Serial) (pick : Seed) (o : Slot Γ → Score) (π : Slot Γ → Proof)
/-- What a signer sends. -/
inductive Said (Γ : Family)
  | fresh (x : Salt) | done | roots (m : Roots Γ) | point (y : F) | commit (cm : Dig) (x : Cells) | sd (x : Sd)
  | gates (x : Slot Γ → Option Salt) | scores (o : Serial → Score) | proof (π : Proof)
  | answer (parts : Slot Γ → Option F) (z : Option (Vec 5 Fq))

section Steps
variable (key : KeyOnly.Public) (L : Layout Γ) (j : Place Γ)
/-- Step 3. It sends nothing if a masked `κ` does not fit. The lengths of the leaves are not tested here. -/
def roots (pid g : Dig) (d : Coins) : Acts Γ (Option (Said Γ) × Stage Γ) := do
  let κ ← every fun n => if L.Uses n ∧ Γ.Active n j then some <$> act (.kappa pid n) else pure none
  let y ← below L.blocks (none, Block.used) fun b => if Γ.Active b j then do
      let x ← below L.size 0 fun k => act (.leaf pid b k)
      pure (some (← tree (nodeOf pid b (L.S j)) (placed L x) L.depth 1), Block.rooted x)
    else pure (none, Block.idle)
  let m : Roots Γ := ⟨κ, fun b => (y b).1⟩
  pure (if m.Shaped L j then (some (.roots m), .rooted ⟨pid, g, d, fun b => (y b).2⟩ m) else (none, .ended))
/-- Steps 2 to 4. A step that fails or comes out of turn ends the pool. -/
def pooling : In Γ → Stage Γ → Acts Γ (Option (Said Γ) × Stage Γ)
  | .coins list, .named x => if list j = x then do
      let pid ← dig (.pool L list); act (.start pid); pure (some .done, .started pid)
    else pure (none, .ended)
  | .roots, .started pid => do (← act (.result pid)).elim (pure (none, .ended)) fun r => roots L j pid r.2 r.1
  | .toss m, .rooted x own => if m j = own ∧ ∀ p, (m p).Shaped L p then do
      let lst ← dig (.list x.pid m); let y ← act (.point lst)
      pure (some (.point y), .tossed x m lst y)
    else pure (none, .ended)
  | .ready a, .tossed x m lst y => if Seeds.Passes Γ.places a j y then do
      pure (some .done, .ready x m (← dig (.turn lst x.dig x.coins a)))
    else pure (none, .ended)
  | _, _ => pure (none, .ended)

variable (x : Pool Γ) (m : Place Γ → Roots Γ) (tr : Dig) (b : Serial)
/-- Step 5. -/
def commit (y : Serial → Dig) : Acts Γ (Option (Said Γ) × Block Γ) := do
  let cm ← act (.commit x.pid b)
  let v ← below L.size 0 fun k => do act (.cells x.pid b k (← hash (.twist tr b k (L.S j))))
  pure (some (.commit cm v), .committed y cm)
/-- Step 6, on the digest `μ` of an approved message. -/
def reveal (mu : Bytes) (cm : Slot Γ → Dig) : Cells ⊕ Dig → Block Γ → Acts Γ (Option (Said Γ) × Block Γ)
  | .inr g, .idle => do
    let ct ← dig (.content tr b mu cm g)
    let v ← every fun a => if Keeps a then some <$> act (.gate ct (L.S (Γ.seat j b a))) else pure none
    pure (some (.gates v), .approved ct)
  | .inl sum, .committed y own => if (∀ a, Γ.seat j b a = j → cm a = own) ∧ ∀ k, L.size ≤ k → sum k = 0 then do
      let ct ← dig (.content tr b mu cm (← dig (.sum x.pid b sum)))
      pure (some (.sd (← act (.reply ct b))), .bound y ct mu cm sum)
    else pure (none, .used)
  | _, _ => pure (none, .used)
/-- Step 7. An attempt is void if it has no pick or the own rotation is void. -/
def score (sd : Slot Γ → Sd) (y : Serial → Dig) (ct : Dig) (mu : Bytes) (cm : Slot Γ → Dig) (sum : Cells) :
    Acts Γ (Option (Said Γ) × Block Γ) := do
  if (← every fun a => dig (.commit x.pid b (L.S (Γ.seat j b a)) (sd a))) = cm then
    let r : Picks ← below L.size none fun k => do
      let pad ← every fun p => hash (.pad x.pid b (L.S (Γ.seat j b p)) (sd p) k)
      let pick ← fips (steer Γ.rules key mu (sum k - ∑ p, pad p))
      let w ← hash (.twist tr b k (L.S j))
      (if Γ.tw.void w then none else pick).elim (pure none) fun c => (fun o => some (c, o)) <$> act (.score x.pid b k c.c)
    pure (some (.scores fun k => (r k).elim 0 (·.2)), .scored y ct r)
  else pure (none, .used)
/-- The listed scores and the masked coin sum to a value in the window. -/
def Passes (k : Serial) (o : Slot Γ → Score) : Prop := Γ.row.InWindow (Coin.total (x.coins b k) univ o)
/-- The public values of a proof under the string `w`. -/
def publicOf (c : Challenge) (w : Γ.tw.W) (o : Score) : Relation.Public := ⟨c, Γ.tw.matrix w, Γ.tw.shift w, o⟩
/-- Step 8, on the called attempt with its pick `c` and the score `own` that was sent. -/
def proving (k : Serial) (o : Slot Γ → Score) (y : Serial → Dig) (ct : Dig) (c : Pick) (own : Score) :
    Acts Γ (Option (Said Γ) × Block Γ) :=
  if (∀ p, Γ.seat j b p = j → o p = own) ∧ Passes x b k o then do
    let w ← hash (.twist tr b k (L.S j))
    (← act (.prove ⟨x.pid, b, L.S j, ct, k, c.ct⟩ (publicOf c.c w own))).elim (pure (none, .used)) fun π => do
      let π := { π with path := ← path (nodeOf x.pid b (L.S j)) (placed L y) L.depth 0 (2 ^ L.depth + k) }
      pure (some (.proof π), .proved ct k c own π)
  else pure (none, .used)
/-- The tests of step 9 on the proof of place `p`, and its coins. A path that is too long is refused, and is hashed no further than
the depth. -/
def checked (k : Serial) (ct : Dig) (c : Pick) (o : Score) (p : Place Γ) (π : Proof) : Acts Γ (Prop × Item Γ) := do
  let i := L.S p; let κ := ((m p).kappa (turnOf j b)).getD 0; let n : Name Γ := ⟨x.pid, b, i, ct, k, c.ct⟩
  let g ← climb (nodeOf x.pid b i) (2 ^ L.depth + k) (← dig (.leaf x.pid b k i π.salt π.leaf)) (π.path.take L.depth)
  let w ← hash (.twist tr b k i)
  let u ← onOracles (Folding.coins (S := Γ.shape) ⟨⟨n, o, π.leaf, π.later⟩, π.pairs, π.last⟩)
  pure ((⟨κ, π.leaf, π.later⟩ : Sent).Lengths Γ.row ∧ π.path.length = L.depth ∧ (m p).root b = some g ∧ ¬ Γ.tw.void w,
    ⟨n, publicOf c.c w o, p, κ, π, u⟩)
/-- Step 9. An active signer has found its call, pick, score and proof in the request, and adds its response. -/
def answer (k : Serial) (pick : Seed) (o : Slot Γ → Score) (π : Slot Γ → Proof) (ct : Dig) : Acts Γ (Option (Said Γ)) :=
  if k < L.size ∧ Passes x b k o then do
    let c : Pick := ⟨pick, sampleInBall (← hash (.fips (List.ofFn pick)))⟩
    let y ← every fun p => checked L j x m tr b k ct c (o p) (Γ.seat j b p) (π p)
    if ∀ p, (y p).1 then
      let v : Dig × (Slot Γ → F) ← onOracles (call (R := Ora.Ans) (.view ⟨ct, k, pick, o, π⟩))
      (fun a => some (.answer a.1 a.2)) <$> act (.answer v.1 ct b k c.c v.2 fun p => (y p).2)
    else pure none
  else pure none
/-- An approval: the signers, the context string and the message. -/
abbrev Approval (Γ : Family) := Finset (Party Γ) × Bytes × Bytes
/-- A step of block `b` on its state. A step that fails, or meets another state than it needs, uses the block up. -/
def blocking (ok : ℕ → Option (Approval Γ)) : In Γ → Block Γ → Acts Γ (Option (Said Γ) × Block Γ)
  | .commit _, .rooted y => commit L j x tr b y
  | .reveal n _ cm sum, y => (ok n).elim (pure (none, .used)) fun r => if r.1 = univ.map L.S.toEmbedding then do
      reveal L j x tr b (← fips (digest call key.pk (format r.2))) cm sum y
    else pure (none, .used)
  | .score _ sd, .bound y ct mu cm sum => score key L j x tr b sd y ct mu cm sum
  | .prove _ k o, .scored y ct r => (r k).elim (pure (none, .used)) fun a => proving L j x tr b k o y ct a.1 a.2
  | .answer _ k pick o π, .approved ct => (·, .used) <$> answer L j x m tr b k pick o π ct
  | .answer _ k pick o π, .proved ct k' c own π' =>
    if k = k' ∧ c.ct = pick ∧ ∀ p, Γ.seat j b p = j → o p = own ∧ π p = π' then
      (·, .used) <$> answer L j x m tr b k pick o π ct
    else pure (none, .used)
  | _, _ => pure (none, .used)
end Steps
/-- The block that a message names. -/
def In.block : In Γ → Option Serial
  | commit b | reveal _ b .. | score b _ | prove b .. | answer b .. => some b
  | _ => none
/-- A message to a pool. A step of a block is refused, with no change, unless the pool is ready and has the block. -/
def Stage.step (key : KeyOnly.Public) (ok : ℕ → Option (Approval Γ)) (L : Layout Γ) (j : Place Γ) (y : In Γ) (z : Stage Γ) :
    Acts Γ (Option (Said Γ) × Stage Γ) :=
  match y.block, z with
  | none, z => pooling L j y z
  | some b, .ready x m tr => if b < L.blocks then
      (fun a => (a.1, .ready { x with block := update x.block b a.2 } m tr)) <$> blocking key L j x m tr b ok y (x.block b)
    else pure (none, z)
  | some _, z => pure (none, z)

/-! ## The scheme -/
/-- A message is a context string and a string. The command to start a pool carries its layout, and an approval carries none. -/
abbrev types (Γ : Family) : Types where
  Id := Party Γ
  Card := Party Γ
  Pub := Public Γ.X
  Key := PK
  Msg := Bytes × Bytes
  Sig := Sig
  Label := Unit
  Aux := Option (Layout Γ)
/-- Any `T` of the `N` parties approve. -/
def holding (p : Public Γ.X) : Holding (types Γ) := ⟨p.key.pk, Γ.row.T, univ, ()⟩
/-- A run of a pool: its layout, the place of the signer, and its stage. -/
structure Run (Γ : Family) where (L : Layout Γ) (j : Place Γ) (stage : Stage Γ)
/-- The public state of a party: its pools and the approvals of its application, by the numbers of their runs. -/
structure Desk (Γ : Family) where (pool : ℕ → Option (Run Γ)) (approved : ℕ → Option (Approval Γ))
/-- The public part of a step of party `i` in run `n`: the layout and place for the vault, and the program. Step 1 tests that
the set holds the party and that the pool has 1 to `2^16` attempts. -/
def Desk.step (p : Public Γ.X) (i : Party Γ) (n : ℕ) (s : Desk Γ) :
    Command (types Γ) ⊕ In Γ → Desk Γ ⊕ Layout Γ × Place Γ × Acts Γ (Option (Said Γ) × Stage Γ)
  | .inl (.other (some L)) => if h : (∃ j, L.S j = i) ∧ 0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16 then
      .inr (L, h.1.choose, (fun x => (some (.fresh x), .named x)) <$> act .fresh) else .inl s
  | .inl (.sign r) => .inl (if r.share = holding p ∧ r.aux = none ∧ r.msg.1.length < 256 then
      { s with approved := update s.approved n (some (r.signers, r.msg)) } else s)
  | .inr y => (s.pool n).elim (.inl s) fun r => .inr (r.L, r.j, r.stage.step p.key s.approved r.L r.j y)
  | _ => .inl s
/-- The desk after a step of a pool. -/
def Desk.after (s : Desk Γ) (n : ℕ) (L : Layout Γ) (j : Place Γ) (z : Stage Γ) : Desk Γ :=
  { s with pool := update s.pool n (some ⟨L, j, z⟩) }
/-- The state of a party: the store, the desk, and a vault for each pool. -/
structure State (Γ : Family) where (pub : Public Γ.X) (part : Finset (Party Γ) → Part) (desk : Desk Γ) (vault : ℕ → Vault Γ)
/-- How the calls of the public steps are answered. -/
def Vault.serve (A : Mat) (part : Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ) :
    (x : Ora Γ ⊕ Act Γ) → Vault Γ → Code Γ (Two Ora.Ans Act.Ans x × Vault Γ)
  | .inl z, v => (·, v) <$> onOracles (call z)
  | .inr x, v => v.answer A part L j x
def State.step (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) (s : State Γ) : Code Γ (Option (Said Γ) × State Γ) :=
  match s.desk.step s.pub i n x with
  | .inl d => pure (none, { s with desk := d })
  | .inr (L, j, p) => (fun a => (a.1.1, { s with desk := s.desk.after n L j a.1.2, vault := update s.vault n a.2 })) <$>
      p.serve (Vault.serve s.pub.key.1.2 s.part L j) (s.vault n)

/-- The scheme. -/
abbrev scheme (Γ : Family) : Scheme (types Γ) (Ora Γ) Ora.Ans where
  In := In Γ
  Out := Option (Said Γ)
  State := State Γ
  Shared := Ideal Γ
  Ask := Ask Γ
  Ans := Ask.Ans
  setup := do
    let a ← sample (unif (Rho × Mat)); let d ← sample Γ.deal; let p : Public Γ.X := ⟨(a, image a.2 d.1), d.2.1⟩
    pure (p, fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩,
      ⟨← sample (unif _), ← sample (unif _), fun _ _ _ => False, fun _ _ _ => none⟩)
  card _ i := i
  given p h := h = holding p
  coins := .pure ()
  step i n x _ s := (fun a => ((a.1, []), a.2)) <$> s.step i n x
  ideal bad who x z := pure (z.answer bad who x)
  verify _ k m s := (fun y => m.1.length < 256 ∧ y) <$>
    accepts (fun y => call (R := Ora.Ans) (.other (.fips y))) 55 k (format m) s
end Pingo
