import ExactSeeds.Statement.Rounds
import ExactSeeds.Statement.Approvals
import ExactSeeds.Statement.Completes
import ExactSeeds.Statement.Whole
import Common.Tools.Same
/-! # Batches in rounds: views, approvals and many keys

`Statement.Rounds` compares the chance to forge under one key. Here the simulation is stated on views. For each program of the
adversary, its result, the record of the batches, and the state of the parties and functionalities with the wires that the engine
holds have one joint distribution, with batches in rounds and with the simulator over the ideal preparation. The same holds for many
runs of key generation. So the claims on approvals, on many keys and on counts of oracle calls pass to batches in rounds.

The model is that of `Statement.Rounds`. Gates are true, and residues of lines and hidden summands of gates are drawn uniform by the
model, whatever the corrupt set is. Key generation, the steps after the message, checks and approvals stay ideal. The simulator
adds no oracle call. No claim bounds the cost of its tests and draws, or of the conditional draw, which the reduction makes at each
spoil and for each batch under the keys that it makes itself.
`Prog.Same` says that two programs give one joint distribution of their result and of the last state of the oracles, under each
host that answers the oracles and from each of its states. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Common Common.Regularity Protocol
open Keys (KeyAsk KeyAnswer KeyRec)
open Approvals (votes Budget long longUnder)
open scoped BigOperators

/-- The profile is valid, and the program is sound and has the slots and the number of leaders of the profile. -/
def Suits (Γ : Profile) (G : Program Γ.N) : Prop := Γ.Valid ∧ G.Sound ∧ G.slots = Γ.σ ∧ G.f = Γ.f

section Games
variable (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ) {α : Type}

/-! ## One key -/

/-- A program of the adversary under one key, with any result. -/
abbrev Player := Prog (W.Q ⊕ Move Δ) (Two W.R fun _ => Shown Δ)
/-- The first states, with batches in rounds and in the simulator. -/
def firstReal : Desk Δ × State Γ.N (Store Δ) :=
  (⟨[], fun _ => false, fun _ => none⟩, State.start (Held.empty _, fun _ => none, fun _ => none))
def firstSim : Desk Δ × (ℕ → Option Opened) := (⟨[], fun _ => false, fun _ => none⟩, fun _ => none)
/-- The state of the parties and functionalities with the wires that the engine holds. It leaves out the bits of `w₁`, and the
residues and rests of batches that have begun and not gone on. Those of a batch that has gone on stay in what a spoil would show. -/
def wires (st : State Γ.N (Store Δ)) : State Γ.N (Held Δ.rule) := { st with values := st.values.1 }
/-- The view of a run with batches in rounds, under the public key `pk` and the key `s`. -/
def inRounds (pk : Online.Key) (s : Pair) (B : Player W Γ Δ α) : W.Prog (α × Desk Δ × State Γ.N (Held Δ.rule)) :=
  (fun r => (r.1, r.2.1, wires Γ Δ r.2.2)) <$> B.serve (steps pk.1.2 (circuits W Γ Δ C cap pk s)) (firstReal Γ Δ)
/-- The view of a run with the simulator over the ideal preparation. -/
def overIdeal (pk : Online.Key) (s : Pair) (B : Player W Γ Δ α) : W.Prog (α × Desk Δ × State Γ.N (Held Δ.rule)) :=
  (fun r => (r.1.1, r.1.2.1, r.2)) <$> (B.serve (steps pk.1.2 (simulator W Γ Δ)) (firstSim Γ Δ)).serve
    (host Γ Δ.rule C cap (fun y => call y) W.hash pk (trueValues Γ.N Δ.rule Γ.σ pk.1.2 s)) (State.start (Held.empty _))
/-- The forger wins with a signature that the stock verifier accepts, on a message that fewer than `k` honest holders approved. -/
def oneKey (k : ℕ) (B : Forger W Γ Δ) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), _, st) ← inRounds W Γ Δ C cap (a, image a.2 s) s (B (a, image a.2 s))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ votes Γ Δ.rule C st m < k)

/-! ## Many keys -/

/-- A new run of key generation, a spoil, the first store of key `k`, or a move under key `k`. -/
inductive KeyMove | generate | spoil (k : ℕ) | store (k : ℕ) | under (k : ℕ) (x : Move Δ)
abbrev KeyPlayer := Prog (W.Q ⊕ KeyMove Γ Δ) (Two W.R fun _ => KeyAnswer Δ.rule ⊕ Shown Δ)
/-- A run of key generation as in `Statement.Keys`, with its batches in rounds. -/
structure KeyRun where (a : Rho × Mat) (s : Pair) (fate : Option Bool) (now : Desk Δ × State Γ.N (Store Δ))
/-- The answers of `Keys.own`, with the steps of batches under each stored key. -/
def holders : (x : W.Q ⊕ KeyMove Γ Δ) → List (KeyRun Γ Δ) →
    W.Prog (Two W.R (fun _ => KeyAnswer Δ.rule ⊕ Shown Δ) x × List (KeyRun Γ Δ))
  | .inl y, ks => (·, ks) <$> call y
  | .inr .generate, ks => do
    let a ← W.matrix; let s ← sample Stock.key
    pure (.inl (.key (a, image a.2 s)), ks ++ [⟨a, s, none, firstReal Γ Δ⟩])
  | .inr (.spoil k), ks => match ks[k]? with
    | some ⟨a, s, none, u⟩ => pure (.inl (.secret s), ks.set k ⟨a, s, some false, u⟩)
    | _ => pure (.inl .refused, ks)
  | .inr (.store k), ks => match ks[k]? with
    | some ⟨a, s, none, u⟩ => pure (.inl .done, ks.set k ⟨a, s, some true, u⟩)
    | _ => pure (.inl .refused, ks)
  | .inr (.under k x), ks => match ks[k]? with
    | some ⟨a, s, some true, u⟩ => do
      let (y, u) ← steps a.2 (circuits W Γ Δ C cap (a, image a.2 s) s) (.inr x) u
      pure (.inr y, ks.set k ⟨a, s, some true, u⟩)
    | _ => pure (.inl .refused, ks)
/-- What the simulator keeps for a key: its matrix, whether it is stored, and the state of the simulator for one key. -/
structure Seat where (A : Mat) (stored : Bool) (now : Desk Δ × (ℕ → Option Opened))
/-- One ask to the game of `Statement.Keys`. -/
def askKeys (x : KeyAsk Γ Δ.rule) : Prog (W.Q ⊕ KeyAsk Γ Δ.rule) (Two W.R fun _ => KeyAnswer Δ.rule) (KeyAnswer Δ.rule) :=
  call (R := Two W.R fun _ => KeyAnswer Δ.rule) (.inr x)
/-- The simulator for many keys. It passes the steps of key generation on, and runs the simulator for one key under each stored key. -/
def keySimulator : (x : W.Q ⊕ KeyMove Γ Δ) → List (Seat Γ Δ) → Prog (W.Q ⊕ KeyAsk Γ Δ.rule) (Two W.R fun _ => KeyAnswer Δ.rule)
    (Two W.R (fun _ => KeyAnswer Δ.rule ⊕ Shown Δ) x × List (Seat Γ Δ))
  | .inl y, l => (·, l) <$> call (R := Two W.R fun _ => KeyAnswer Δ.rule) (.inl y)
  | .inr .generate, l => (fun y => (.inl y, match y with | .key pk => l ++ [⟨pk.1.2, false, firstSim Γ Δ⟩] | _ => l)) <$>
    askKeys W Γ Δ .generate
  | .inr (.spoil k), l => (.inl ·, l) <$> askKeys W Γ Δ (.spoil k)
  | .inr (.store k), l => (fun y => (.inl y, if y = .done then l.modify k ({ · with stored := true }) else l)) <$>
    askKeys W Γ Δ (.store k)
  | .inr (.under k x), l => match l[k]? with
    | some ⟨A, true, u⟩ => (fun y => (.inr y.1, l.set k ⟨A, true, y.2⟩)) <$> (steps A (simulator W Γ Δ) (.inr x) u).via fun
      | .inl y => call (R := Two W.R fun _ => KeyAnswer Δ.rule) (.inl y)
      | .inr y => (fun | .inner a => a | _ => .refused) <$> askKeys W Γ Δ (.under k y)
    | _ => pure (.inl .refused, l)
/-- The views on many keys: the result, the records of batches, and the keys with the states of their parties. -/
def keysInRounds (B : KeyPlayer W Γ Δ α) : W.Prog (α × List (Desk Δ) × List (KeyRec Γ Δ.rule)) :=
  (fun r => (r.1, r.2.map (·.now.1), r.2.map fun y => ⟨y.a, y.s, y.fate, wires Γ Δ y.now.2⟩)) <$> B.serve (holders W Γ Δ C cap) []
def keysOverIdeal (B : KeyPlayer W Γ Δ α) : W.Prog (α × List (Desk Δ) × List (KeyRec Γ Δ.rule)) :=
  (fun r => (r.1.1, r.1.2.map (·.now.1), r.2)) <$> (B.serve (keySimulator W Γ Δ) []).serve (Keys.own W Γ Δ.rule C cap) []
abbrev KeyForger := KeyPlayer W Γ Δ (ℕ × Bytes × Sig)
/-- The forger starts at most `n` runs of key generation. -/
def Generates (B : KeyForger W Γ Δ) (n : ℕ) : Prop := B.Calls (fun | .inr .generate => true | _ => false) n
/-- The forger against the ideal preparation. It runs the forger once. -/
def keysToIdeal (B : KeyForger W Γ Δ) : Keys.Forger W Γ Δ.rule := Prod.fst <$> B.serve (keySimulator W Γ Δ) []
/-- The forger names a key that was stored, and wins with a signature that the stock verifier accepts under it and that meets
`new` in the last state of the parties of this key. -/
def keysWin (new : State Γ.N (Held Δ.rule) → Bytes → Sig → Prop) (B : KeyForger W Γ Δ) : W.Prog Prop := do
  let ((k, m, σ), _, ks) ← keysInRounds W Γ Δ C cap B
  match ks[k]? with
  | some ⟨a, s, some true, st⟩ => pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ new st m σ)
  | _ => pure False
/-- The games of `Statement.Keys` and of `Statement.Approvals`, with batches in rounds. -/
def keysGame (strong : Bool) : KeyForger W Γ Δ → W.Prog Prop :=
  keysWin W Γ Δ C cap fun st m σ => if strong then (m, σ) ∉ st.given else m ∉ st.signed
def manyKeys (k : ℕ) : KeyForger W Γ Δ → W.Prog Prop := keysWin W Γ Δ C cap fun st m _ => votes Γ Δ.rule C st m < k
end Games

/-! ## The claims on views -/

/-- **The simulation on views.** In each world, for each corrupt set, public key, key, type of result and program, the views agree. -/
def Views : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (pk : Online.Key) (s : Pair) (α : Type) (B : Player W Γ Δ α), Suits Γ G →
  (inRounds W Γ Δ C cap pk s B).Same (overIdeal W Γ Δ C cap pk s B)
/-- **The same for many keys,** with no bound on their number. -/
def KeysViews : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (α : Type) (B : KeyPlayer W Γ Δ α), Suits Γ G → (keysInRounds W Γ Δ C cap B).Same (keysOverIdeal W Γ Δ C cap B)
/-- In each world, the games on approvals and on many keys are won exactly as often as over the ideal preparation, and the
simulator starts no more runs of key generation than the forger. -/
def GamesSimulated : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ),
  Suits Γ G → (∀ k B, W.Pr (oneKey W Γ Δ C cap k B) = W.Pr (Approvals.oneKey W Γ Δ.rule C cap k (toIdeal W Γ Δ B))) ∧
    ∀ B, let B' := keysToIdeal W Γ Δ B
      (∀ strong, W.Pr (keysGame W Γ Δ C cap strong B) = W.Pr (Keys.game W Γ Δ.rule C cap strong B')) ∧
      (∀ k, W.Pr (manyKeys W Γ Δ C cap k B) = W.Pr (Approvals.manyKeys W Γ Δ.rule C cap k B')) ∧
      ∀ n, Generates W Γ Δ B n → Keys.Generates W Γ Δ.rule B' n

/-! ## The claims on approvals -/

/-- Each signed message was approved by all honest members of a set of approvers, so by at least one honest holder. -/
def Backed {Γ : Profile} {τ : Type} (C : Finset (Fin Γ.N)) (st : State Γ.N τ) : Prop := ∀ m ∈ st.signed,
  ∃ S : Finset (Fin Γ.N), #S = Γ.approvers ∧ (∀ j ∈ S, j ∉ C → m ∈ (st.party j).approves) ∧ ∃ j ∈ S, j ∉ C
/-- **Signed messages were approved,** under one key and under each of many keys. -/
def Approved : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (cap : ℕ) (α : Type), Γ.Valid → #C ≤ Γ.f →
  let W : World := .plain H expandA
  (∀ pk s (B : Player W Γ Δ α), Leaves (fun r => Backed C r.2.2) (inRounds W Γ Δ C cap pk s B)) ∧
    ∀ B : KeyPlayer W Γ Δ α, Leaves (fun r => ∀ y ∈ r.2.2, Backed C y.st) (keysInRounds W Γ Δ C cap B)
/-- **Too few approvals.** A forgery on a message that fewer than `k` honest holders approved wins the ordinary game with batches in
rounds, under one key or many, if `k` and the corrupt holders together do not pass the number of approvers. -/
def FewVotes : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (cap k : ℕ), Suits Γ G → k + #C ≤ Γ.approvers →
  let W : World := .plain H expandA
  (∀ B, W.Pr (oneKey W Γ Δ C cap k B) ≤ W.Pr (game W Γ Δ C cap false B)) ∧
    ∀ B, W.Pr (manyKeys W Γ Δ C cap k B) ≤ W.Pr (keysGame W Γ Δ C cap false B)

/-! ## The bounds -/

/-- **Unforgeability for many keys.** The bounds of `Keys.Unforgeable` and `Approvals.Unforgeable` hold with batches in rounds. -/
def KeysUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (Q n L : ℕ) (B : KeyForger (.plain H expandA) Γ Δ), Suits Γ G → #C ≤ Γ.f → Γ.σ.delta < 1 →
    Generates _ Γ Δ B (n + 1) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ Δ.rule C Q (Keys.guess W Γ Δ.rule C Q n (keysToIdeal W Γ Δ B)))
  let plain := (n + 1) * (S.theta ^ Q * (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299))
  W.Pr (keysGame W Γ Δ C Q false B) ≤ plain ∧ W.Pr (manyKeys W Γ Δ C Q (Γ.approvers - Γ.f) B) ≤ plain ∧
  W.Pr (keysGame W Γ Δ C Q true B) ≤ (n + 1) * (S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299))
open Online Fips204 Further in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **Down to FIPS 204 as written.** The bound of `Further.Whole` holds with batches in rounds. -/
def Whole : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N))
    (strong : Bool) (Q n L M : ℕ) (B : KeyForger (plain X b) Γ Δ) (pre : Bytes) (solver : LowBits.Solver), Suits Γ G → #C ≤ Γ.f →
    Γ.σ.delta < 1 → Generates _ Γ Δ B (n + 1) → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let B' := toOnline W Γ Δ.rule C Q (Keys.guess W Γ Δ.rule C Q n (keysToIdeal W Γ Δ B))
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B'))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (keysGame W Γ Δ C Q strong B) ≤ (n + 1) * (S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
open Online Fips204 Further in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **At the design.** The bound of `Further.AtDesign` holds with batches in rounds. `Q` counts all attempts of batches that go on, also
those that give no output. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (strong : Bool) (Q n : ℕ)
    (B : KeyForger (plain X .least) Γ Δ) (pre : Bytes) (solver : LowBits.Solver), Suits Γ G → #C ≤ Γ.f → Γ.σ = design → Γ.f ≤ 12 →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 → Generates _ Γ Δ B (n + 1) →
  let W := plain X .least
  let S := Γ.setting
  let B' := toOnline W Γ Δ.rule C Q (Keys.guess W Γ Δ.rule C Q n (keysToIdeal W Γ Δ B))
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (keysGame W Γ Δ C Q strong B) ≤ 1.07 * (n + 1) * (hard + premises + 1 / 2 ^ 123)

/-! ## Calls -/

/-- The move names a request for a run with more than `k` attempts. -/
def longMove {N : ℕ} {G : Program N} {Δ : Dealing G} (k : ℕ) : Move Δ → Bool | .outer x => long k x | _ => false
def longKeyMove {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} (k : ℕ) : KeyMove Γ Δ → Bool
  | .under _ x => longMove k x
  | _ => false
/-- The simulators add no oracle call, and make at most two asks for a move. -/
def SimulatorCalls : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (h n k : ℕ),
  (∀ (B : Forger W Γ Δ) pk, Budget (longMove k) (B pk) h n → Budget (long k) (toIdeal W Γ Δ B pk) h (2 * n)) ∧
    ∀ B : KeyForger W Γ Δ, Budget (longKeyMove k) B h n → Budget (longUnder k) (keysToIdeal W Γ Δ B) h (2 * n)
/-- The oracle calls of the whole reduction, from many keys with batches in rounds to the stock signer, where a hash value and a
matrix cost one call each. Under a fixed hash, where the bounds are stated, no call is counted. -/
def Hashes : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (Q runs L h n k : ℕ)
    (B : KeyForger W Γ Δ) pk, (∀ x, (W.hash x).Calls (fun _ => true) 1) → W.matrix.Calls (fun _ => true) 1 →
  Budget (longKeyMove k) B h n →
  (Online.toStock W Γ.setting L (toOnline W Γ Δ.rule C Q (Keys.guess W Γ Δ.rule C Q runs (keysToIdeal W Γ Δ B))) pk).Calls
    Sum.isLeft ((600 * L + 1442) * Q + (h + 4 * n * (2 + 2 * k)))
end ExactSeeds.Batch
