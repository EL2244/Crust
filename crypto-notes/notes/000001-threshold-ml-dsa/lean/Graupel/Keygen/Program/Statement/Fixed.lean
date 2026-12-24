import Graupel.Keygen.Program.Statement.Joined
/-! # Real messages with no dealing

The network of MoulinUnaided.Statement.EngineWhole with one change. At the start, seed number 0 of the committee L.first names the
fixed escrow matrices. So a task that deals nothing and opens three tosses can run on them, as specs/graupel-keygen.md asks. The model codes this task as a
batch, which cites a number. The adversary may also run it on any T
parties of the committee, at a cost in n and with no hand-over, and it may start tasks that deal. This only widens the game.

*Keys.* Two honest parties share one uniform key for each number, and both sides always hold the same key. The number is
fixed when a run starts, and it enters the name of the session. The specification makes the keys in round 1 from ciphertexts
that the coordinator hands over, so it can split a pair's key. No claim of this file makes the keys, and no term for the KEM appears.
A coordinator that groups runs only after they start is outside this model. Links.Statement.Made covers it.
*One committee* reads the fixed matrices. In the specification all committees read them, and this file states no guess among them.
*Ideal or left out:* nonces, coins, the reference string, the passing of seeds and the hand-over of all honest rows at the pass
of the least honest party. G is a random oracle, openings go bare, and the ranges of C3 are left out. The term for collisions reads whole replies, so on the specified digest an adversary that varies a field with no bytes puts it at 1; OnCalls/Statement bounds it for messages in form. The limits on the later
protocol and on the terms are those of Joined. The definitions below repeat those of EngineParts and EngineWhole from the new
start, and they call the same wiring, lines and compiler. -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Finset Common Common.Channels MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs soundnessError factor)
open MoulinUnaided.Engine (Rest Draw)
open MoulinUnaided.Engine.Shared (game trapdoorTerms hidingTerms simulator)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α)

/-- The start, for the fixed matrices W. -/
def desk (W : Moulin.Engine.Party G → MoulinUnaided.EngineWire.Matrix) : Desk G := ⟨fun _ => none, fun _ => {}, fun _ => [], fun x =>
  if x = (L.first, 0) then some fun k => if h : ∃ j ∈ G.on L.first, G.point j = k + 1 then W h.choose else 0 else none⟩
def wiredParts (A : Asker F Γ α) (x : F.I × Crs G) : Prog _ (Asked F Γ) α :=
  Prod.fst <$> (A x).serve (wiring L x.2.W) (desk L x.2.W)
def openParts (A : Asker F Γ α) : Open K Γ Prop := parted do
  let s ← constants
  let (i, k) ← toBase (K.init.via fun y => .ask (.inl y) .ret)
  let (a, z) ← (wiredParts L A (i, s)).serve (belowParts ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)
def compileParts (A : Asker F Γ α) (x : F.I × Crs (naming L G).N) : Net F α := parted <|
  Prod.fst <$> (wiredParts L A (x.1, (naming L G).str x.2 ⟨.make L.first⟩)).serve (compilingParts L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
def start (s : Crs G) : MoulinUnaided.EngineWire.Whole Γ := (.init, desk L s.W, (MoulinUnaided.EngineWire.Whole.init (Γ := Γ)).2.2)
def wholeGame (A : Asker F Γ α) : Wide K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (fun x (t : MoulinUnaided.EngineWire.Whole Γ × K.σ) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2) (start L s, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
def wholeChance (A : Asker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (wholeGame Φ ρ L K A).serve (underKeys Φ.F) fun _ => none)
def wholeCost (A : Asker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (wholeGame Φ ρ L K A) +
  Common.collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openParts ρ L K (drawingParts Φ A))) + guesses Γ n q
/-- **An adversary on this network gives one in the engine's network with shared names and early tosses**, for layouts that fit, a
later protocol that is blind to points of other parties, and n ≤ R messages. -/
def Compiles : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Asker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → let P := K.after ρ.lay
  wholeChance Φ ρ L P A ≤ (game (naming L G) ρ P).chance (compileParts L (drawingParts Φ A)) + wholeCost Φ ρ L P A n q

variable (H : Whole.Host α) (T N : ℕ) (C : Finset Party) (R : ℕ)
/-- The adversary over the ideal engine. -/
def reduce (n : ℕ) {Γ : Suite (setup T N C R)} (Φ : Wider Γ) (L : Limits) (A : Asker (rest H T N C R).face Γ α) : H.Adversary :=
  translate H T N C R ((simulator (F := (rest H T N C R).face) (naming L (setup T N C R)) (rules T N C R n)).run
    (compileParts L (drawingParts Φ A)))
/-- **Game 3 on real messages in rounds 0 to 22**, with a part of Game 1 and the trapdoors of Game 2, for n runs of single parties,
m ≤ R messages to honest parties and q calls of G. It has content for L.first = 0. At L = ⟨0, 0⟩ the least honest party starts
no task that deals. There are then 8,192 trapdoor terms, of which half never read their challenge, and each run costs 256
terms of module-LWE, 6 of ring-LWE and 2 ^ -130.6. These figures come near those of proofs/graupel-keygen.md only at n = 1, and one session of
128 honest parties has 41,728 terms and 2 ^ -123.6. A call for one part counts as one in q, so a block of cSHAKE256 counts as
544 calls (see Asks). At 2 ^ 180 blocks the guesses cost 2 ^ -131.2, where that file has 2 ^ -146. All these figures are
computed. The term for the PRF is one advantage under up to 127 n keys. -/
def OnWire : Prop := ∀ (α : Type) (H : Whole.Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest H T N C R).face Γ α) m q, Sized T N C → Asks A m q →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := compileParts L (drawingParts Φ A)
  wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + everyChance H N C (reduce H T N C R n Φ L A)) + wholeCost Φ ρ L K A m q
/-- **Calls of this reduction**, as in Program.Counted. -/
def Counted : Prop := ∀ (α : Type) (H : Whole.Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest H T N C R).face Γ α) (c : H.Q → Bool) (b : Bool) k,
  (∀ i, Law.Calls (wireMark c b) (A i) k) → ∀ i, Law.Calls (Sum.elim c fun _ => b) (reduce H T N C R n Φ L A i) k
end Graupel.Keygen.Program.Fixed
