import Refine.GlazeProof.Statement
import Glaze.Game.Statement.Argument
/-! # From the verifier to the argument of Glaze's game

Glaze.Game proves Lemma P for a model of the argument at 192 bits, with typed oracles. Here each typed value gets the
bytes or the list that the crate hashes, and a hash H answers the typed oracles. The constraints are the model's rules and
laws, and the model's check passes wherever the verifier accepts.

The model differs from the crate in these places.
* **Paths.** The crate sends each node once. The model's proof has one path for each position. Shows builds these paths from
  the nodes and the rebuilt leaves, with calls that the verifier makes too.
* **Work and positions** are two streams after one transcript. The model reads both in one call.
* **Challenges.** The model has one for each row. The 43 rows with no rule get zero here.
* **Typed inputs.** The table hashes their byte forms. Where a draw by rejection does not end, it answers zero. The model's
  nonce is any number, and the crate's has 64 bits.

What the claims leave open:
* **The bound of Lemma P.** The table of a random H does not have the laws of the model's oracles, because of the 43 zeros,
  the answers where a draw does not end, and byte forms that are not one to one outside tame statements and one-to-one names. No claim
  repairs this or counts calls, so the bound is not carried over.
* **One direction.** No claim here goes from the model's check to the crate's verdict. Statement/Exact has it for proofs
  that are rebuilt from bytes, and for proofs on one full tree.
* **The pool's tree.** Lemma P speaks of Opening.check. No claim here reads the oracles entries and tree.
* **Other statements.** The crate also accepts proofs at 228 bits and for values of B outside the model's rows. They have no
  typed value and are not covered. Refine.Glaze.plays shows that the crate glaze forms its statements as inputOf does.
* **Witnesses.** No witness shows an accepted proof at cSHAKE256 on a typed statement. -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-! ## Typed values as lists -/

/-- A matrix on the model's places. -/
def onSpots (w : Place → F) : Spot → Score := fun c => w (c.1, c.2)
/-- The values at the listed places, with zero where the function has none. -/
def listed {P : Spot → Prop} (x : {c // P c} → Score) (places : List Place) : List F :=
  places.map fun p => if h : P (spot (16 * p.1 + p.2)) then x ⟨_, h⟩ else 0
/-- A table, row by row. -/
def flat {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) : List α := (List.ofFn fun i => List.ofFn (x i)).flatten
/-- The bytes that name a party and a block, and the hash of the pool's tree, which the crate glaze fixes. -/
structure Naming (Γ : Setting) where
  party : Party Γ.ρ → Bytes
  context : Name Γ → Bytes
  tree : Dig → Dig → Dig
/-- The crate's statement for the model's. -/
def inputOf (K : Naming Γ) (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) : Input :=
  let (n, ct, c, O, δ, δ', lam, o, ℓ) := s
  { party := K.party b.2.1, content := .ofFn ct, attempt := n, challenge := .ofFn c, rotation := flat O, shifts := [δ.val, δ'.val]
    low := (List.range 63).map fun t => (lowEnd t).toNat, high := (List.range 63).map fun t => (highEnd t).toNat
    lambda := .ofFn lam, sent := o, links := .ofFn ℓ, b := Γ.ρ.b.toNat, halfB2 := Γ.ρ.half, m0 := Γ.ρ.m₀
    context := K.context b, block := .ofFn d, opened := listed x leafPlaces }
/-- The place of a law among the global constraints. -/
def lawPlace : Law → ℕ
  | .kappa t => t | .norm => 128 | .one false => 129 | .index false => 130 | .one true => 131 | .index true => 132
  | .split => 133 | .ends false => 134 | .ends true => 135 | .product t => 136 + t | .pad => 392 | .room false => 393
  | .room true => 394 | .rotate t => 395 + t | .cut => 652 | .quotient => 653 | .score => 654 | .link j => 655 + j
/-- The challenges of one repetition. The rows with a rule are 0 to 67 and 77 to 111. -/
def mixOf (γ : List F) : Mix
  | .inl r => if r.val < 68 then γ.getD r 0 else if 77 ≤ r.val ∧ r.val < 112 then γ.getD (r - 9) 0 else 0
  | .inr l => γ.getD (103 + lawPlace l) 0

/-! ## The table of a hash -/

section
variable (H : Hash) (K : Naming Γ)
/-- The transcript at its three stages. -/
def atMix (t : Start Γ) : Bytes :=
  let (b, s, d, x, root, test, later) := t
  statement level192 (inputOf K b s d x) ++ tagged "root" (.ofFn root) ++ taggedF "test" (flat test) ++
    taggedF "post" (listed later laterPlaces)
def atPoints (t : Start Γ) (q : Quotients) : Bytes :=
  atMix K t ++ ((List.ofFn fun j => List.ofFn (q.1 j)) ++ List.ofFn fun j => List.ofFn (q.2 j)).flatMap (taggedF "q")
def atFinish (t : Start Γ) (q : Quotients) (v : Values) (nonce : ℕ) : Bytes :=
  atPoints K t q ++ taggedF "evaluations" (flat v.1) ++
    taggedF "masked evaluations" (List.ofFn fun i => flat (v.2 i)).flatten ++ taggedN "nonce" nonce
/-- The answers of H to the model's oracles. -/
def table : (z : Ora₃ Γ) → z.Ans
  | .leaf b p x salt => fix 48 (digest H level192 "glaze-proof/leaf"
      (encodeString (K.context b) ++ le 4 p ++ elements (flat x.1 ++ .ofFn x.2) ++ .ofFn salt))
  | .node l r => fix 48 (digest H level192 "glaze-proof/node" (.ofFn l ++ .ofFn r))
  | .degree b root => fun j k r => (((matrix (challenges H "glaze-proof/block"
      (tagged "context" (K.context b) ++ tagged "root" (.ofFn root)) "degree test") 20 88).getD []).getD j []).getD (22 * k + r) 0
  | .block b root t => fix 48 (digest H level192 "glaze-proof/block-commitment"
      (encodeString (K.context b) ++ .ofFn root ++ elements (flat t)))
  | .entries b k x salt => fix 48 (leafDigest H level192 (K.context b) k (listed x leafPlaces) (.ofFn salt))
  | .tree l r => K.tree l r
  | .mix t => fun j => mixOf
      (((matrix (challenges H "glaze-proof/transcript" (atMix K t) "combination") 5 762).getD []).getD j [])
  | .points t q => fun i => ((distinct (sample (challenges H "glaze-proof/transcript" (atPoints K t q) "points"))
      (2 ^ 20 ≤ ·.val) 6).getD []).getD i 0
  | .finish t q v nonce =>
    let draw := challenges H "glaze-proof/transcript" (atFinish K t q v nonce)
    (Fin.ofNat _ (number (Mldsa.read (draw "grind") 0 8)),
      Finset.univ.filter fun p => p.val ∈ (distinct (position (draw "positions")) (fun _ => True) 27).getD [])
end

/-- The model's proof π holds the values of the message m, apart from the opened columns. -/
def Carries (π : Glaze.Game.Proof) (m : Message) : Prop :=
  m.root = .ofFn π.root ∧ m.test = flat π.test ∧ m.later = listed π.later laterPlaces ∧
  m.q1 = (List.ofFn fun j => List.ofFn (π.q.1 j)) ∧ m.q2 = (List.ofFn fun j => List.ofFn (π.q.2 j)) ∧ m.v = flat π.v.1 ∧
  m.vbar = (List.ofFn fun i => flat (π.v.2 i)).flatten ∧ m.nonce = π.nonce

/-- For each known place of one level, the digest beside it. -/
def beside : List (ℕ × Bytes) → List Bytes → List (ℕ × Bytes)
  | [], _ => []
  | [(i, _)], ns => [(i, ns.headD [])]
  | (i, d) :: (j, d') :: rest, ns =>
    if i % 2 = 0 ∧ j = i + 1 then (i, d') :: (j, d) :: beside rest ns else (i, ns.headD []) :: beside ((j, d') :: rest) ns.tail
/-- The siblings on the way from the root to place p, through k levels, from the known nodes and the sent ones. -/
def pathOf (node : Bytes → Bytes → Bytes) : ℕ → List (ℕ × Bytes) × List Bytes → ℕ → List Bytes
  | 0, _, _ => []
  | k + 1, s, p => pathOf node k ((climb node s.1 s.2).getD ([], [])) (p / 2) ++ [((beside s.1 s.2).lookup p).getD []]
/-- On the table g, the proof π shows the columns and salts of the message m at the drawn positions, in rising order, with
the paths that its nodes give, and nothing elsewhere. -/
def Shows (g : (z : Ora₃ Γ) → z.Ans) (π : Glaze.Game.Proof) (m : Message) (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) :
    Prop :=
  let t : Start Γ := (b, s, d, x, π.root, π.test, π.later)
  let places := (List.finRange 8192).filter (· ∈ (g (.finish t π.q π.v π.nonce)).2)
  let top (n : ℕ) (k : Fin 4) (r : Fin 16) : Score := m.cols.getD ((n * 4 + k) * 16 + r) 0
  let salt (n : ℕ) : B24 := fix 24 (part m.salts (n * 24) 24)
  let leaves := places.zipIdx.map fun (p, n) => (p.val, List.ofFn (g (.leaf b p
    (Glaze.Game.leafValues (g (.degree b π.root)) π.test (g (.points t π.q)) π.v p (top n)) (salt n))))
  let path (p : ℕ) := pathOf (fun l r => .ofFn (g (.node (fix 48 l) (fix 48 r)))) 13 (leaves, m.nodes) p
  ∀ p, π.shown p = if p ∈ places then some (top (places.idxOf p), salt (places.idxOf p), (path p).map (fix 48)) else none

/-! ## Claims -/

/-- **One relation.** The crate's constraints are the model's rules and laws. -/
def SameRelation : Prop := ∀ (Γ : Setting) (K : Naming Γ) b s d x (w : Place → F),
  Meets (inputOf K b s d x) w ↔ Solves Γ.ρ s (onSpots w)
/-- **A witness proves the model's claim**, at a row of the model, for a tame matrix and a well-formed statement. -/
def Proved : Prop := ∀ (Γ : Setting) (K : Naming Γ) b (c : FullClaim Γ) d x (w : Place → F), Γ.ρ ∈ rows → Tame c.w.rounded →
  WellFormed (inputOf K b c.shown d x) → Meets (inputOf K b c.shown d x) w →
  (leafOf (onSpots w)).Proves c (w (vecK 257)).val
/-- **The model's check passes where the verifier accepts.** The statement may carry more bytes after the 48 of the digest.
The model's proof is fixed by the decoded message and the table. -/
def Checked : Prop := ∀ (Γ : Setting) (H : Hash) (K : Naming Γ) b s (d : Seed) x (more B : Bytes),
  verify H level192 { inputOf K b s d x with block := .ofFn d ++ more } B = some (.Ok ()) →
  ∃ m ∈ decode level192 B, ∃ π, Carries π m ∧ Shows (table H K) π m b s d x ∧
    fixed (table H K) (π.check b s d x) = PMF.pure True
/-- **The same for the code.** If the crate's verify returns Ok on a statement that has a typed value, the model's check
passes on the table of cSHAKE256. -/
def CodeChecked : Prop := System.Platform.numBits = 64 → ∀ (Γ : Setting) (K : Naming Γ) b s (d : Seed) x (more : Bytes) p st
  (pr : Aeneas.Std.Slice Aeneas.Std.U8), ParamsIs p level192 → InputOk st → pr.length < 2 ^ 32 →
  input st = { inputOf K b s d x with block := .ofFn d ++ more } → glaze_proof.proof.verify p st pr = .ok (.Ok ()) →
  ∃ m ∈ decode level192 (bytes pr.val), ∃ π, Carries π m ∧ Shows (table cshake K) π m b s d x ∧
    fixed (table cshake K) (π.check b s d x) = PMF.pure True
def Bridge : Prop := SameRelation ∧ Proved ∧ Checked ∧ CodeChecked
/-- Witness: at each row of the model, under some hash, the verifier accepts a proof for a statement that has a typed value. -/
def Typed : Prop := ∀ Γ : Setting, Γ.ρ ∈ rows → ∃ (H : Hash) (K : Naming Γ), ∃ b s d x more B,
  verify H level192 { inputOf K b s d x with block := .ofFn d ++ more } B = some (.Ok ())
/-- Witness: at each row, under some rotation, the premises of Proved hold together. -/
def ProvedMet : Prop := ∀ ρ ∈ rows, ∃ R, ∀ Δ rules heavy, let Γ : Setting := ⟨ρ, R, Δ, rules, heavy⟩
  ∃ (K : Naming Γ) (b : Name Γ) (c : FullClaim Γ) (d : Seed) (x : Opened) (w : Place → F), Tame c.w.rounded ∧
    WellFormed (inputOf K b c.shown d x) ∧ Meets (inputOf K b c.shown d x) w
/-- Witness: at each row, some statement of the crate has a typed value. -/
def CodeTyped : Prop := ∀ Γ : Setting, Γ.ρ ∈ rows → ∃ (K : Naming Γ) (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) (more : Bytes)
  (st : glaze_proof.relation.Statement), InputOk st ∧ input st = { inputOf K b s d x with block := .ofFn d ++ more }

end Refine.Glaze.Argument
