import Refine.GlazeProof.Statement
import Refine.GlazeNamed.Statement.Forms
/-! # From the verifier to the argument of the game with lists

A copy of Refine.GlazeProof.Statement.Game for the model with a list of rows. Each typed value of the model's argument at 192 bits gets the
bytes or the list that the crate hashes. A statement names its row, and the numbers b, half b^2 and m_0 are those of that row. -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

/-! ## Typed values as lists -/

/-- A matrix on the model's places. -/
def onSpots (w : Place → F) : Spot → Score := fun c => w (c.1, c.2)
/-- The bytes that name a party and a block, and the hash of the pool's tree, which the crate glaze fixes. -/
structure Naming (Γ : Glaze.Game.Setting) where
  party : Party Γ.ρ → Bytes
  context : Name Γ → Bytes
  tree : Dig → Dig → Dig
/-- The crate's statement for the model's. -/
def inputOf (K : Naming Γ) (b : Name Γ) (s : Shown) (d : Common.Seed) (x : Opened) : Input :=
  let (n, ct, c, O, δ, δ', lam, o, ℓ, _) := s
  { party := K.party b.2.1, content := .ofFn ct, attempt := n, challenge := .ofFn c, rotation := flat O, shifts := [δ.val, δ'.val]
    low := (List.range 63).map fun t => (lowEnd t).toNat, high := (List.range 63).map fun t => (highEnd t).toNat
    lambda := .ofFn lam, sent := o, links := .ofFn ℓ, b := (Γ.row (Shown.size s)).b.toNat, halfB2 := (Γ.row (Shown.size s)).half, m0 := (Γ.row (Shown.size s)).m₀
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

/-! ## The transcript -/

section
variable (K : Naming Γ)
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

end Refine.Glaze.Argument
