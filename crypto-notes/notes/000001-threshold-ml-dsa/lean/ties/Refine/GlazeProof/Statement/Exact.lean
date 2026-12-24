import Refine.GlazeProof.Statement.Game
/-! # The verdict of the verifier, in the oracles of Glaze's game

Statement/Game builds a table from a hash H. Here a table g is any one that holds what the verifier reads from H, with free values
at the 43 rows with no rule. A program over the game's oracles reads the crate's bytes and rebuilds the game's proof, and the
verifier accepts just where that proof passes the game's check. An encoder writes a proof of the game in the crate's bytes.
Draws must end at each point with a byte form, which is not known of cSHAKE256. On such a table the verifier accepts
the proofs of the game's prover in these bytes. No claim joins the crate's prover to the game's. -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed Dig fixed each)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-! ## Tables that read a hash -/

/-- The start of a transcript has a byte form: block and attempt have 16 and 64 bits, the challenge has coefficients in
{-1, 0, 1}, and the matrix has entries of 16 bits. -/
def FormedStart (t : Start Γ) : Prop :=
  t.1.2.2 < 2 ^ 16 ∧ t.2.1.1 < 2 ^ 64 ∧ (∀ k, |t.2.1.2.2.1 k| ≤ 1) ∧ ∀ i j, |t.2.1.2.2.2.1 i j| < 2 ^ 15
/-- The point has a byte form. -/
def Formed : Ora₃ Γ → Prop
  | .leaf b .. | .degree b _ | .block b .. => b.2.2 < 2 ^ 16
  | .entries b k .. => b.2.2 < 2 ^ 16 ∧ k < 2 ^ 16
  | .node .. => True
  | .tree .. => False
  | .mix t | .points t _ => FormedStart t
  | .finish t _ _ nonce => FormedStart t ∧ nonce < 2 ^ 64
/-- The labels and inputs of the streams of a point. -/
def streamsOf (K : Naming Γ) : Ora₃ Γ → List (String × Bytes) :=
  let after (l : String) (T : Bytes) (t : String) : String × Bytes := (l, T ++ strings [label "challenge", label t])
  fun
  | .leaf b p x salt => [("glaze-proof/leaf", encodeString (K.context b) ++ le 4 p ++ elements (flat x.1 ++ .ofFn x.2) ++ .ofFn salt)]
  | .node l r => [("glaze-proof/node", .ofFn l ++ .ofFn r)]
  | .degree b root => [after "glaze-proof/block" (tagged "context" (K.context b) ++ tagged "root" (.ofFn root)) "degree test"]
  | .block b root t => [("glaze-proof/block-commitment", encodeString (K.context b) ++ .ofFn root ++ elements (flat t))]
  | .entries b k x salt => [("glaze-proof/attempt-leaf",
      encodeString (K.context b) ++ leftEncode k ++ leftEncode 1035 ++ elements (listed x leafPlaces) ++ encodeString (.ofFn salt))]
  | .tree .. => []
  | .mix t => [after "glaze-proof/transcript" (atMix K t) "combination"]
  | .points t q => [after "glaze-proof/transcript" (atPoints K t q) "points"]
  | .finish t q v nonce => ["grind", "positions"].map (after "glaze-proof/transcript" (atFinish K t q v nonce))
/-- The places of challenges that the verifier draws. -/
def Ruled : Fin 146 ⊕ Law → Prop | .inl r => r.val < 68 ∨ 77 ≤ r.val ∧ r.val < 112 | .inr _ => True
/-- The streams f and f' give the value v at a point, and each draw ends. Only finish reads the second stream. -/
def Streamed (f f' : Flow) : (z : Ora₃ Γ) → z.Ans → Prop
  | .leaf .., v | .node .., v | .block .., v | .entries .., v => List.ofFn v = Mldsa.read f 0 48
  | .degree .., v => matrix f 20 88 = some (.ofFn fun j => flat (v j))
  | .tree .., _ => True
  | .mix _, v => ∃ γ ∈ matrix f 5 762, ∀ j i, Ruled i → v j i = mixOf (γ.getD j []) i
  | .points .., v => distinct (sample f) (2 ^ 20 ≤ ·.val) 6 = some (.ofFn v)
  | .finish .., v => v.1.val = number (Mldsa.read f 0 8) % 2 ^ 12 ∧
      ∃ l ∈ distinct (position f') (fun _ => True) 27, v.2 = Finset.univ.filter (·.val ∈ l)
def Answers (H : Hash) (K : Naming Γ) (z : Ora₃ Γ) (v : z.Ans) : Prop :=
  let f (n : ℕ) := let y := (streamsOf K z).getD n default; H y.1 y.2
  Streamed (f 0) (f 1) z v
/-- The table holds what H gives at each point with a byte form. -/
def ReadsArgument (H : Hash) (K : Naming Γ) (g : (z : Ora₃ Γ) → z.Ans) : Prop := ∀ z, Formed z → Answers H K z (g z)

/-! ## From bytes to the game's proof -/

/-- The typed values of a message, with no position shown. -/
def carriedBy (m : Message) : Glaze.Game.Proof :=
  ⟨fix 48 m.root, fun j r => m.test.getD (j * 83 + r) 0, fun c => m.later.getD (laterPlaces.idxOf (c.1.1.val, c.1.2.val)) 0,
    (fun j r => (m.q1.getD j []).getD r 0, fun j r => (m.q2.getD j []).getD r 0),
    (fun i g => m.v.getD (i * 221 + g) 0, fun i k u => m.vbar.getD ((i * 4 + k) * 27 + u) 0), m.nonce, fun _ => none⟩
def joined (l r : Bytes) : Code₃ Γ Bytes := List.ofFn <$> ora₃ (.node (fix 48 l) (fix 48 r))
def beneath (i : ℕ) (d s : Bytes) : Code₃ Γ Bytes := if i % 2 = 0 then joined d s else joined s d
/-- climb, with calls. -/
def climbing : List (ℕ × Bytes) → List Bytes → Code₃ Γ (Option (List (ℕ × Bytes) × List Bytes))
  | [], ns => pure (some ([], ns))
  | [_], [] => pure none
  | [(i, d)], s :: ns => (fun y => some ([(i / 2, y)], ns)) <$> beneath i d s
  | (i, d) :: (j, d') :: rest, ns =>
    if i % 2 = 0 ∧ j = i + 1 then do let y ← joined d d'; (·.map fun r => ((i / 2, y) :: r.1, r.2)) <$> climbing rest ns
    else match ns with
      | [] => pure none
      | s :: ns => do let y ← beneath i d s; (·.map fun r => ((i / 2, y) :: r.1, r.2)) <$> climbing ((j, d') :: rest) ns
/-- k levels up: what is known then, and the path of each place. -/
def rising : ℕ → List (ℕ × Bytes) × List Bytes → Code₃ Γ (Option ((List (ℕ × Bytes) × List Bytes) × (ℕ → List Bytes)))
  | 0, s => pure (some (s, fun _ => []))
  | k + 1, s => do
    (← climbing s.1 s.2).elim (pure none) fun u =>
      (·.map fun r => (r.1, fun p => r.2 (p / 2) ++ [((beside s.1 s.2).lookup p).getD []])) <$> rising k u
/-- The game's proof for the bytes B, if they decode, 27 positions are drawn, and the leaves with all nodes lead to the root. -/
def rebuilt (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) (B : Bytes) : Code₃ Γ (Option Glaze.Game.Proof) :=
  (decode level192 B).elim (pure none) fun m => do
    let π := carriedBy m; let t : Start Γ := (b, s, d, x, π.root, π.test, π.later)
    let γ ← ora₃ (.degree b π.root); let e ← ora₃ (.points t π.q); let w ← ora₃ (.finish t π.q π.v π.nonce)
    let places := (List.finRange 8192).filter (· ∈ w.2)
    let top (n : ℕ) (k : Fin 4) (r : Fin 16) : Score := m.cols.getD ((n * 4 + k) * 16 + r) 0
    let salt (n : ℕ) : B24 := fix 24 (part m.salts (n * 24) 24)
    if places.length ≠ 27 then pure none else do
    let leaves ← each 27 fun n => let p := places.getD n 0
      ora₃ (.leaf b p (Glaze.Game.leafValues γ π.test e π.v p (top n)) (salt n))
    let r ← rising 13 (.ofFn fun n : Fin 27 => ((places.getD n 0).val, .ofFn (leaves n)), m.nodes)
    pure (r.bind fun r => if r.1 = ([(0, m.root)], []) then some { π with
      shown := fun p => if p ∈ places then some (top (places.idxOf p), salt (places.idxOf p), (r.2 p).map (fix 48)) else none } else none)

/-! ## From the game's proof to bytes -/

/-- One level of places with their paths: the siblings that are sent, and the places above. -/
def lonely : List (ℕ × List Seed) → List Seed × List (ℕ × List Seed)
  | [] => ([], [])
  | [(i, s)] => ([s.getLastD 0], [(i / 2, s.dropLast)])
  | (i, s) :: (j, s') :: rest =>
    if i % 2 = 0 ∧ j = i + 1 then ((lonely rest).1, (i / 2, s.dropLast) :: (lonely rest).2)
    else (s.getLastD 0 :: (lonely ((j, s') :: rest)).1, (i / 2, s.dropLast) :: (lonely ((j, s') :: rest)).2)
def sent : ℕ → List (ℕ × List Seed) → List Seed
  | 0, _ => []
  | k + 1, l => (lonely l).1 ++ sent k (lonely l).2
def messageOf (π : Glaze.Game.Proof) : Message :=
  let shown := (List.finRange 8192).filterMap fun p => (π.shown p).map (p.val, ·)
  ⟨.ofFn π.root, flat π.test, listed π.later laterPlaces, .ofFn fun j => .ofFn (π.q.1 j), .ofFn fun j => .ofFn (π.q.2 j), flat π.v.1,
    (List.ofFn fun i => flat (π.v.2 i)).flatten, π.nonce, shown.flatMap (flat ·.2.1), shown.flatMap (.ofFn ·.2.2.1),
    (sent 13 (shown.map fun y => (y.1, y.2.2.2))).map .ofFn⟩
/-- The fields of a message, each a width in bits and a number. -/
def fields (m : Message) : List (ℕ × ℕ) :=
  let octets (x : Bytes) : List (ℕ × ℕ) := x.map fun y => (8, y.val); let elems (x : List F) : List (ℕ × ℕ) := x.map fun y => (44, y.val)
  octets m.root ++ elems m.test ++ elems m.later ++ elems m.q1.flatten ++ elems m.q2.flatten ++ elems m.v ++ elems m.vbar ++
    [(64, m.nonce)] ++ elems m.cols ++ octets m.salts ++ [(16, m.nodes.length)] ++ octets m.nodes.flatten
/-- The fields one after the other, lowest bit first. -/
def packed (l : List (ℕ × ℕ)) : Bytes := le (((l.map (·.1)).sum + 7) / 8) (l.foldr (fun y r => y.2 % 2 ^ y.1 + 2 ^ y.1 * r) 0)
def crateBytes (π : Glaze.Game.Proof) : Bytes := packed (fields (messageOf π))

/-! ## Claims -/

/-- **The verifier accepts just where the rebuilt proof passes the game's check**, and it has a verdict in each case. -/
def Verdict : Prop := ∀ (Γ : Setting) (H : Hash) (K : Naming Γ) g b (s : Shown) (d : Seed) x (more B : Bytes), Γ.ρ ∈ rows → ReadsArgument H K g →
  b.2.2 < 2 ^ 16 → s.1 < 2 ^ 64 → (∀ i j, |s.2.2.2.1 i j| < 2 ^ 15) →
  accepts H level192 { inputOf K b s d x with block := .ofFn d ++ more } B =
    some (decide (∃ π, fixed g (rebuilt b s d x B) = .pure (some π) ∧ fixed g (π.check b s d x) = .pure True))
/-- rebuilt draws nothing and makes at most 381 calls, on all answers. -/
def Cheap : Prop := ∀ (Γ : Setting) (b : Name Γ) s d x B, Common.NoDraw (rebuilt b s d x B) ∧ (rebuilt b s d x B).Calls (fun _ => true) 381
/-- **The bytes of a proof give the proof back**, if its nonce has 64 bits and it shows the 27 drawn positions alone, with the leaves
and paths of one full tree under its root. The bytes of each proof are short. -/
def Recovers : Prop := (∀ π, (crateBytes π).length < 2 ^ 24) ∧
  ∀ (Γ : Setting) g (b : Name Γ) s d x (π : Glaze.Game.Proof) leaves T, let t : Start Γ := (b, s, d, x, π.root, π.test, π.later)
  let w := g (.finish t π.q π.v π.nonce)
  fixed g (HashTree.grow (fun l r => ora₃ (.node l r)) 13 leaves) = .pure T → T.top = π.root → π.nonce < 2 ^ 64 → w.2.card = 27 →
  (∀ p, (π.shown p).isSome ↔ p ∈ w.2) → (∀ p, ∀ y ∈ π.shown p, y.2.2 = T.path 13 p ∧
    g (.leaf b p (Glaze.Game.leafValues (g (.degree b π.root)) π.test (g (.points t π.q)) π.v p y.1) y.2.1) = leaves p) →
  fixed g (rebuilt b s d x (crateBytes π)) = .pure (some π)
def Exact : Prop := Verdict ∧ Cheap ∧ Recovers
/-- The game's prover commits to z on the table g and proves s for the leaf x, and its work ends with positions shown. The table
gives values of the oracles, z holds the kappa of x, and the witness meets the constraints. -/
structure Honestly (g : (z : Ora₃ Γ) → z.Ans) (b : Name Γ) (s : Shown) (x : Leaf) (y : Later) (z : Sealed) (f : Front)
    (π : Glaze.Game.Proof) : Prop where
  row : Γ.ρ ∈ rows
  drawn : ∀ o, g o ∈ o.law.support
  formed : b.2.2 < 2 ^ 16 ∧ s.1 < 2 ^ 64 ∧ (∀ k, |s.2.2.1 k| ≤ 1) ∧ ∀ i j, |s.2.2.2.1 i j| < 2 ^ 15
  solves : Fair x.1.κ z.col ∧ Solves Γ.ρ s (x.witness y)
  commits : f ∈ (fixed g (z.commit b)).support
  proves : π ∈ (fixed g (z.prove f b s (fun c => x.entries c - held z.col c) (x.witness y))).support ∧ ∃ p, π.shown p ≠ none
/-- **The verifier accepts the game's prover**, in the crate's bytes, under Honestly and on each table that reads its hash. -/
def Welcomes : Prop := ∀ (Γ : Setting) (H : Hash) (K : Naming Γ) g b s x y z f π (more : Bytes), Honestly g b s x y z f π → ReadsArgument H K g →
  accepts H level192 { inputOf K b s f.digest (fun c => x.entries c - held z.col c) with block := .ofFn f.digest ++ more } (crateBytes π) = some true
/-- Witness: the premises of Welcomes hold together at each row. -/
def WelcomesMet : Prop := ∀ Γ : Setting, Γ.ρ ∈ rows → ∃ (H : Hash) (K : Naming Γ), ∃ g b s x y z f π, Honestly g b s x y z f π ∧ ReadsArgument H K g
/-- Witness: each table of values that the oracles can give reads some hash, if names are short and tell blocks apart. -/
def Readable : Prop := ∀ (Γ : Setting) (K : Naming Γ) (g : (z : Ora₃ Γ) → z.Ans), (∀ z, g z ∈ z.law.support) →
  (∀ i, (K.party i).length < 2 ^ 61) → (∀ b, (K.context b).length < 2 ^ 61) →
  (∀ b b' : Name Γ, b.2.2 < 2 ^ 16 → b'.2.2 < 2 ^ 16 → K.context b = K.context b' → b = b') → ∃ H, ReadsArgument H K g

end Refine.Glaze.Argument
