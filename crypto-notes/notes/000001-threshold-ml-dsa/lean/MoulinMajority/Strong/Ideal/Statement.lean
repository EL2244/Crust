import MoulinMajority.Strong.Reduction
import MoulinMajority.Model.Solvers
import MoulinMajority.Witness.IdealSigner.Spec
import Common.Hops.Statement.Growing
/-! # The count of releases at the ideal signer: the claims

The game and the two solvers are in `Strong/Reduction`. The game is the one-more form, counted on μ, with no win by a key: each release
that shows a response excuses one signature on its μ, whatever its c̃. `Strong/Marks` has the form by marks. The ideal signer is that of
majority Moulin, with the second form of Open, one accepting outcome, the stock key and one conversion for each key. H, ExpandA and the
hash of the weights are random oracles, and key-only forgery shows all of t.

In the bound, 2.55 pays for the hidden verdict. The factor 1.07 covers 1.04 for the rejection step, which also costs the power 511/512 and
the term 2^-133, then 1.024 for the masks of key generation, and 1.001 as room for the protocol's samplers. Before MSIS the masks keep
their power 4095/4096, and 1.03 covers 1.0011. These figures are those of 2^64 attempts, for each caller and each key, with no cap on keys.

Calls are counted, and work is not. Each solver makes at most 2^15 calls of its own for each message, and three more in its last step for each signature (`own`),
so under 2^86 at 2^64 attempts and 2^70 messages, and 2^115 at the cap of 2^100 messages. The solver for MSIS
compares the list in pairs, where sorting by points would do. The public chance `rate` is a sum of at most 120 geometric sums. Both
solvers draw exact Gaussians and coins, whose finite samplers are not charged here. Against a quantum caller they keep written points in
quantum-accessible memory, and their private oracles assume a quantum-secure pseudorandom function, for which no bound has a term. -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Ideal
open Classical Finset MoulinMajority.Reduction
open Moulin.Proof.Box (Caps Ora KeyState)
open IdealSigner (Call)
open Shared.Gauss (Key)

/-- The sum over keys, where e pays for an input of H that begins with its own value. -/
def bound (C : Caps) (B : Caller) (e : ℝ) : ℝ := ∑ κ ∈ range C.keys,
  keyLoss (World.rom.nma65 true (forger C ((oneKey C κ).run B)) + e) (World.rom.msis65 (twin C ((oneKey C κ).run B)))
/-- No conversion beyond that of key generation, 2^67 blocks and 2^64 attempts for each key, and 2^100 messages. -/
def Sizes (C : Caps) (M : ℕ) : Prop := C.resharings = 0 ∧ C.blocks ≤ 2 ^ 67 ∧ C.opens ≤ 2 ^ 64 ∧ M ≤ 2 ^ 100
/-- A classical caller with n oracle calls and M other calls. -/
def Classical : Prop := ∀ C B n M, Sizes C M → n ≤ 2 ^ 260 → (∀ i, Law.Calls Call.isOra (B i) n) → Common.Sends Call.isOra B M →
  (idealGame C).chance B ≤ bound C B ((n + 2 ^ 68 * (M + 8)) / 2 ^ 512)
/-- A caller with n calls in superposition, in d layers, and h classical calls. `Algorithms` makes the solvers quantum algorithms. -/
def Quantum : Prop := ∀ C (B : Quantum.Attacker Unit Call Call.Reply (ℕ × Many)) n d h M, Sizes C M → n + d + h ≤ 2 ^ 260 →
  B.Caps Call.isOra 1 n d h → Common.Sends Call.isOra B.shadow M →
  (idealGame C).chance B.shadow ≤ bound C B.shadow ((Gains.quantum n d h).search 1 (2 ^ 68 * (M + 8)) (1 / 2 ^ 512))

/-- The game answers an oracle call by one call, with no draw and no change of state. -/
def Forwarded : Prop := ∀ C z σ, (idealGame C).host (.ora z) σ = .ask (.inr z) fun o => .ret (o, σ)

/-! ## The solvers as algorithms -/
/-- The layer with no key, with coins drawn among those that give the problem's ρ, and the solver on an instance that holds ρ. -/
def keyFreeFor (C : Caps) : Layer Unit Call.Reply (ℕ × Many) (Key × Mat) Reduction.Ask.Reply Many :=
  { keyFree C with first := fun i => (fun ω => ((), i.2, ω, none)) <$> sample (given (unif Omega) (rhoOf · = i.1)) }
def solverFor (C : Caps) : Layer (Key × Mat) Reduction.Ask.Reply Many ((Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) :=
  { solver C with first := fun i => pure (i.1, .start i.1.2 i.2) }
def forging (C : Caps) (κ : ℕ) := (oneKey C κ).comp ((keyFreeFor C).comp (solverFor C))
def twinning (C : Caps) (κ : ℕ) := (oneKey C κ).comp ((keyFree C).comp (twinSolver C))
/-- The calls of its own that a solver makes around N messages: at most w in each step, for the search or the pick, and three more in the
last step for each signature of the cut list. -/
def own (C : Caps) (w N : ℕ) : ℕ := w * (N + 2) + 3 * (C.opens + 1)
/-- Each solver answers an oracle call by a value or by one call. The forger has written at most one point for each attempt, and the
solver for MSIS writes none. So around a quantum caller each is a quantum algorithm. At 2^64 attempts and 2^70 messages each makes under 2^86 calls of its own. -/
def Algorithms : Prop := ∀ C κ,
  (∃ ans, Hop.Growing (forging C κ) Call.isOra (fun _ => true) (fun B => forger C ((oneKey C κ).run B))
    (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.set)) (fun _ d => {y | d.2.2 y ≠ none}.encard ≤ C.opens) ans KeyOnly.kinds 1 (own C (2 ^ 15)) 1) ∧
  (∃ ans, Hop.Growing (twinning C κ) Call.isOra (fun _ => true) (fun B => twin C ((oneKey C κ).run B))
    (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.2.set)) (fun _ d => d.2.2 = fun _ => none) ans KeyOnly.kinds 1 (own C (2 ^ 15)) 1) ∧
  (C.opens ≤ 2 ^ 64 → ∀ N ≤ 2 ^ 70, own C (2 ^ 15) N < 2 ^ 86)
/-- A uniform answer of H gives a challenge that fails the filter with chance at most 0.9401, so a search among 4,096 fresh values, from
an empty table, fails with chance at most 2^-360. -/
def FilterPasses : Prop := (unif Out).toOuterMeasure {o | ¬ Moulin.Proof.Filter (sampleInBall o)} ≤ .ofReal 0.9401 ∧
  Pr ((· = none) <$> seek (fun _ => none) 4096) ≤ 1 / 2 ^ 360

/-! ## What the game counts -/
/-- A forgery as a list of one signature. -/
def single (o : Box.Output) : ℕ × Many := o.forgery.elim (0, [], []) fun f => (f.1, f.2.1, [f.2.2])
/-- Each forgery of the first game with at most 55 hints, by a caller that guesses no key, wins here. -/
def Stronger : Prop := ∀ C (B : IdealSigner.Caller), (∀ i, Leaves (fun o => o.guesses = [] ∧ ∀ f ∈ o.forgery, KeyOnly.weight f.2.2.h ≤ 55) (B i)) →
  (IdealSigner.idealGame C).chance B ≤ (idealGame C).chance fun i => single <$> B i
/-- The caller of `Witness/IdealSigner`, which signs one message in one attempt, and then names the signatures f σ. -/
def holding (cls : Moulin.Proof.Class) (a : Both Moulin.Fp) (m : Bytes) (f : Sig → List Sig) : Caller :=
  fun _ => (fun o => o.elim (0, [], []) fun o => (0, o.1, f o.2)) <$> (honest cls a m).run
/-- At caps with one more conversion than `Sizes` allows: the released signature verifies with a positive chance and never wins. Two
signatures after this one release can win, and the released one does not win the first game. Both chances are luck at A = 0 with a
constant hash, where any short response verifies. -/
def Counts : Prop := ∀ cls m, ∃ a, 0 < (loose Chain.few).chance (handed (honest cls a m)) ∧
  (idealGame Chain.few).chance (holding cls a m fun σ => [σ]) = 0 ∧
  0 < (idealGame Chain.few).chance (holding cls a m fun σ => [{ σ with z := 0 }, { σ with z := 1 }]) ∧
  (IdealSigner.idealGame Chain.few).chance (handed (honest cls a m)) = 0
/-- Within `Sizes` the premises can be met with a positive chance of a win, by luck at A = 0 with a constant hash: by a classical caller, by one
with at most one call in superposition, and with two signatures in a run whose list holds one release. -/
def Met : Prop := let C : Caps := ⟨1, 0, 1, 1⟩
  (∃ B n M, Sizes C M ∧ n ≤ 2 ^ 260 ∧ (∀ i, Law.Calls Call.isOra (B i) n) ∧ Common.Sends Call.isOra B M ∧ 0 < (idealGame C).chance B) ∧
  (∃ (B : Quantum.Attacker Unit Call Call.Reply (ℕ × Many)) (h M : ℕ), Sizes C M ∧ 1 + 1 + h ≤ 100 ∧ B.Caps Call.isOra 1 1 1 h ∧
    Common.Sends Call.isOra B.shadow M ∧ 0 < (idealGame C).chance B.shadow) ∧
  ∃ B : Caller, (∀ i, Leaves (·.2.2.length = 2) (B i)) ∧ 0 < (Game.on Ora.law (pure ((), [], []))
    (fun x (σ : List KeyState × List (ℕ × Bytes)) => (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer C (IdealSigner.step C) x σ.1)
    fun o σ => (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k =>
      (· && decide (σ.2.length = 1)) <$> outnumber (fun y => call (Ora.h y)) k.1 (fun mu => σ.2.count (o.1, mu)) o.2).chance B
end MoulinMajority.Strong.Ideal
