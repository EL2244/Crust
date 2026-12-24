import ExactSeeds.SlotRuns.Statement.Simulator
/-! # Runs on slots: parties that hold some sharings only

In `Statement.Parties` each wire has a sharing in each slot. Here a batch gives out only the sharings that its request names, and key
generation only those of a fixed list. At all other addresses a party has no true point, and finds any fixed function of its number and
its points. Rule (L2) is a test as the run starts: a party refuses a request unless it holds all sharings that the run may read. This game
is the game of `Statement.Parties` for a forger that plays these refusals itself, so the claims on forgers carry over with the same terms.
Sets of sharings may be any predicates, which parties and reduction both decide, so a reading as cheap needs finite tables. A party that
tests later, round by round, is not covered. -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open Protocol (State)

namespace Engine
variable {Γ : Profile} (G : Engine Γ) (ρ : Rule)
/-- A set of sharings, each by its wire and slot. -/
abbrev Sharings := (c : Rg) → Wire c → G.Sl → Prop
/-- What the adversary asks. The name of a batch comes with the sharings that it gives out. -/
inductive Addressed | name (r : BatchReq Γ.N) (gives : G.Sharings) | other (x : G.Ask ρ)
/-- The batches so far, each with the sharings that it gives out. -/
abbrev Ledger := List (BatchReq Γ.N × G.Sharings)
variable {G ρ} (key : G.Sharings) (books : G.Ledger)
/-- The sharing was given out, by key generation or by the batch of its wire. -/
def Given : G.Sharings := fun c w s => (Wire.batch c w).elim (key c w s) fun b => ∃ y ∈ books[b]?, y.2 c w s
/-- The test (L2) on a request. It reads the requests of batches, and no digest. -/
def Fitting (r : RunReq Γ.N) (l : G.Plan) : Prop :=
  ∀ c w s, (Mem.first { Mem.start G ρ with reqs := books.map (·.1) } r l (Classical.arbitrary _)).Needs c w s → Given key books c w s
/-- The ask that passes on, if any, and the list of batches after it. -/
def passOn : G.Addressed ρ → Option (G.Ask ρ) × G.Ledger
  | .name r y => (some (.plain (.name r)), books ++ [(r, y)])
  | .other (.plain (.name _)) => (none, books)
  | .other (.start i r l) => (if Fitting (ρ := ρ) key books r l then some (.start i r l) else none, books)
  | .other x => (some x, books)

section Game
variable (G ρ) (W : World) (C : Finset G.H) (cap : ℕ) (key : G.Sharings)
/-- A program that calls the oracles, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Addresser := Prog ((W.Q ⊕ G.Hash) ⊕ G.Addressed ρ) (Two (Two W.R Hash.Ans) fun _ => G.Answer ρ)
variable {G}
/-- The honest parties of `parties`, where holder `j` with the points `w` has only `w` on given sharings, and `junk j w` elsewhere. -/
def lacking {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
    (junk : G.H → G.Wires → G.Wires) (books : G.Ledger) : G.Side ρ Q R (State Γ.N (Held ρ)) :=
  let t (m : G.Mem ρ) := hid.mix C m.streams
  let own (m : G.Mem ρ) (st : State Γ.N (Held ρ)) (j : G.H) : G.Wires :=
    let w := wires (Wire.value a.2 s st.values) m.named (some j)
    fun c x n => if Given key books c x n then w c x n else junk j w c x n
  { parties ρ C cap hash a s hid with
    passes m i u y st := pure (∀ c, u.Tests (image a.2 s) c → y c + toward a.2 (image a.2 s) (own m st i) (t m) u i i c = 0, st)
    sends m j u _ st := pure (message a.2 (image a.2 s) (own m st j) (t m) u j, st) }
/-- A program against these parties, under the key `s`. -/
def onAddresses (junk : G.H → G.Wires → G.Wires) {α : Type} (a : Rho × Mat) (s : Pair) (B : G.Addresser ρ W α) : W.Prog (Ends α) := do
  let hid ← sample (unif G.Streams)
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  let acts (books : G.Ledger) := front up (fun z => call (R := Two W.R Hash.Ans) (Sum.inr z)) hash (a, image a.2 s)
    (lacking ρ C cap key hash a s hid junk books)
  aside G.uniform ((fun y => (y.1, y.2.2.2.signed, y.2.2.2.given)) <$> B.serve (fun
    | .inl z, (books, x) => (fun y => (y.1, books, y.2)) <$> acts books (.inl z) x
    | .inr z, (books, x) => let (z, books) := passOn key books z
      z.elim (pure (.refused, books, x)) fun z => (fun y => (y.1, books, y.2)) <$> acts books (.inr z) x)
    (([] : G.Ledger), Mem.start G ρ, State.start (Held.empty ρ)))
/-- The same program, which keeps the list of batches and plays the refusals itself. -/
def refusing {α : Type} (B : G.Addresser ρ W α) : G.Caller ρ W α :=
  let go := call (R := Two (Two W.R (Hash.Ans (G := G))) fun _ => G.Answer ρ)
  Prod.fst <$> B.serve (fun
    | .inl z, books => (·, books) <$> go (.inl z)
    | .inr z, books => let (z, books) := passOn key books z
      z.elim (pure (.refused, books)) fun z => (·, books) <$> go (.inr z)) ([] : G.Ledger)
/-- The game of `Statement.Parties` against these parties. -/
def gameAt (junk : G.H → G.Wires → G.Wires) (strong : Bool) (B : Online.Key → G.Addresser ρ W (Bytes × Sig)) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), signed, given) ← onAddresses ρ W C cap key junk a s (B (a, image a.2 s))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ given else m ∉ signed)
end Game
/-- The program keeps to the counts. -/
def Counts.Bounds (n : Counts) {W : World} {α : Type} (B : G.Addresser ρ W α) : Prop :=
  B.Calls (fun | .inl (.inr _) => true | _ => false) n.hashes ∧
  B.Calls (fun | .inr (.other (.start ..)) | .inr (.other (.reply ..)) => true | _ => false) n.steps ∧
  B.Calls (fun | .inr (.other (.offer _)) => true | _ => false) n.offers ∧
  B.Calls (fun | .inr (.other (.reply _ _ _ (some _))) => true | _ => false) n.tests ∧
  B.Calls (fun | .inr (.other (.approved ..)) => true | _ => false) n.approvals
end Engine
open Engine

/-- **The test on addresses serves.** Whatever `junk` puts at addresses that a party does not hold, a program gets from parties that test (L2)
what it gets from parties with all sharings when it plays the refusals itself, and it keeps its counts. -/
def Addresses : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap k : ℕ)
    (key : G.Sharings) (junk : G.H → G.Wires → G.Wires) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : G.Addresser ρ (.plain H expandA) α), G.Fits C k →
  let W : World := .plain H expandA
  W.env.law (onAddresses ρ W C cap key junk a s B) = W.env.law (G.onShares ρ W C cap a s (refusing ρ W key B)) ∧
    ∀ n : Counts, n.Bounds B → n.Bound (refusing ρ W key B)
/-- **So a forger wins as often** as the forger that plays the refusals wins the game with all sharings. -/
def WinsAddressed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (cap k : ℕ) (key : G.Sharings) (junk : G.H → G.Wires → G.Wires) (strong : Bool)
    (B : Online.Key → G.Addresser ρ (.plain H expandA) (Bytes × Sig)), G.Fits C k →
  let W : World := .plain H expandA
  W.Pr (gameAt ρ W C cap key junk strong B) = W.Pr (G.game ρ W C cap strong fun pk => refusing ρ W key (B pk))
/-- **Theorem 2 on runs, for this signer, with the test on addresses as a run starts.** -/
def RealizesAddressed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (cap k : ℕ) (key : G.Sharings) (junk : G.H → G.Wires → G.Wires) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : G.Addresser ρ (.plain H expandA) α) (n : Counts), G.Fits C k → n.Bounds B →
  let W : World := .plain H expandA
  statDist (W.env.law (onAddresses ρ W C cap key junk a s B))
    (W.env.law (onValues ρ W C cap a s (G.simulated ρ W C (a, image a.2 s) (refusing ρ W key B)))) ≤ G.bound n k
end ExactSeeds.SlotRuns
