import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Model.Coordinator
import MoulinMajority.Model.Solvers
/-! # The nested bound in numbers, the solvers on bytes, and one batch beside the coordinator

Limits of the nested bound. Y bounds classical programs around the adversary's shadow, in the two-call form of SelfTargetMSIS of
Moulin/Model/Problems. No claim here names their circuits, the quantum step to the published form is proved apart beside a strong quantum PRP
(Quantum.Lift.oneOracle, and section 5.10 of proofs/quantum-lift.md), is not joined to this bound and is void from 2^127 calls, and private oracles assume a
quantum-secure pseudorandom function with no term. The term for each key never falls under
2^-134 (2^-110.9 at 2^23 keys), and the term for runs charges the setup's cap. On a new message the bound adds e, which is never
under 2^-120 and is claimed for the four rows of Up.Ranged alone. Work is not counted, and these solvers draw streams for all pairs
of parties of the game, where those over the light simulator do not.

Limits of the claim on one batch. It bounds preprocessing alone: from a ready batch on, the event cannot arise.
OneBatch/Statement claims that the finding is sound, and has a witness that runs this coordinator. -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Further
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Common (Sends)
open Shared.Gauss (selfTarget)
variable {G : Setup}

/-- The nested bound in numbers, with the term for each run. Y bounds the sum of the advantages in MLWE and SelfTargetMSIS
for each key, and e the chance of two messages with one mu. -/
def NestedBound : Prop := ∀ G : Setup, G.Ok → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 64 →
  ∀ (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ) (Y : ℝ), A.Caps Move.isOra 1 n d h →
  Sends Move.isOra A.shadow M → n + d + h ≤ 2 ^ 258 → M ≤ 2 ^ 90 →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run A.shadow))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  let x := checkError G + 1.001 * G.maxKeys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
  (game (adversaryWins true)).chance A.shadow ≤ x ∧
    ∀ e, Up.Ranged Move.isOra A.shadow n d h e → (game (adversaryWins false)).chance A.shadow ≤ x + e

/-- The key-only forger and the finder behind the wire layer. Each is the run of named layers around the adversary, with
two calls for each call of an oracle and a count of calls for each message. The private oracles of the wire's
reduction are not all uniform and its data have no cap, so this names no algorithm of the usual model. -/
def KeyOnlyCalls : Prop := ∀ (G : Setup) (k : Kit G) all κ, k.Ok → let C := G.caps
  Solver ((ByteMove.reducer k Win).comp (KeyOnly.forging G all κ)) ByteMove.isOra (fun _ => true)
    (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
    (fun s => (ByteMove.storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2) 2 (2 ^ 40 + (2 ^ 30 + 1) * 4522) False ∧
  Solver ((ByteMove.reducer k Win).comp (KeyOnly.finding G all κ)) ByteMove.isOra (fun _ => true)
    (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
    (fun s => (ByteMove.storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2) 2 (2 ^ 40 + (2 ^ 30 + 1) * 4522) False
/-- Both games answer a call of an oracle with no draw, and each solver on bytes is a program around the adversary with
counted calls. -/
def Solvers : Prop := OraclesForwarded ∧ ByteMove.OraclesForwarded ∧ ByteMove.SolverCalls ∧ KeyOnlyCalls

/-- After any first moves of the cheaters, the coordinator runs one batch, chosen by c from their words, with up to n
online phases. -/
def once (B : Cheaters G) (c : CorruptReply G → List (Party G) × Party G × Size) (n : ℕ) : Adversary G (Option (Finding G)) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; batch (c a).1 (c a).2.1 a.key (c a).2.2 n
  (·.1.1.1) <$> (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
/-- The set holds an honest party, the coordinator follows the steps of one of its signers, and a packed batch opens no
more squares than the rule of selection allows. -/
def Chosen (key : KeyInfo) (x : List (Party G) × Party G × Size) : Prop := let t : Task G := .batch x.1.toFinset key x.2.2
  (∃ j ∈ x.1, j ∉ G.corrupt) ∧ x.2.1 ∈ t.signers ∧ (t.Ok → t.slots ≤ 63 → t.slots * Packed.roots t ≤ 2125260)
/-- One batch ends in an empty finding with chance at most 2^-22.88. The term does not grow with its online phases. A
phase that ends with no signature and no finding is no failure here, so the event can arise only before the commit point. That
the finding is sound is claimed in OneBatch. -/
def OneBatch : Prop := ∀ (G : Setup) (B : Cheaters G) c n, G.Ok → (∀ a, Chosen a.key (c a)) →
  (game fun y _ => pure (decide (∃ f ∈ y, ¬ f.Nonempty))).chance (once B c n) ≤ 1 / 2 ^ (22.88 : ℝ)

/-- For some key, the stored shares lie on no polynomials of degree f through one value. -/
def Apart (s : State G) : Prop := ∃ of, ¬ ∃ v : Vals, ∀ x ∈ s.stored, x.2.1.keyNo = of → ∃ c : ℕ → Vals, c 0 = v ∧
  ∀ j ∈ G.members x.2.1.committee \ G.corrupt, ∀ y, (j, x.2.1, y) ∈ s.stored → y = curve (G.f x.2.1.committee) c (G.point j)
/-- All stored shares of a key, reported or not, lie on polynomials through one value, record by record. The claim does
not say that the parties stored the same public key, and a record with at most f shares binds nothing. -/
def Stored : Prop := ∀ (G : Setup) (A : Adversary G Unit), G.Ok → (game fun _ s => pure (decide (Apart s))).chance A ≤ G.maxRuns / 2 ^ 329
end MoulinMajority.Further
