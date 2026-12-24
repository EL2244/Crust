import MoulinMajority.Sealed.Identify.Progress
/-! # Identification under the sealed layer: other forms of the claims on batches and misses

The claims of `Identify/Batch` for a classical and for a quantum adversary, and those on the coordinator's log for cheaters that are one program, as in `Identify/Alone`.
The limits are those of `Identify/Batch` and `Identify/Progress`. The set-up is classical. The quantum bound for any adversary is about 2^-187 at 2^128 calls in 2^64 layers beside 2^64 classical calls (computed). The quantum bound of `EndsFollowAlone` has the collision on 48 bytes, so it is void where
`Identify/Forms` says. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V α : Type} {D : Form G V}

/-- The chance that a batch stands and does not follow the program, within the budget. -/
def strayed (A : Threshold.Adversary (layered D) α) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => let q (i : Party G) := (g.state i).2
  pure ((∃ t c, Stands g.log.pub.1 q t c ∧ ¬ Follows q t c) ∧ Budget g.log)) A
/-- The bound for a classical adversary with q calls. -/
def BatchTrueClassical : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M q, G.Ok → Room D.driver n₀ M₀ S₀ M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) q) → Common.Sends Threshold.Move.isOracle A M → strayed A ≤ checkError G + addedTerm (.counted q) G (n₀ + own G M) M
/-- The bound for q calls in superposition, in d layers, and h classical calls. -/
def BatchTrueQuantum : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply α) n₀ M₀ S₀ M q d h,
  G.Ok → Room D.driver n₀ M₀ S₀ M → A.Caps Threshold.Move.isOracle 1 q d h → Common.Sends Threshold.Move.isOracle A.shadow M →
  let v := Gains.quantum q d h; let c := n₀ + own G M
  Near (strayed A.shadow) (checkError G) (rootTerm v G c M) (addedTerm v G c M)
/-- One program under the coordinator with the log. -/
abbrev underKept (dec : Reader G) (n : ℕ) (A : Rogue D) := (coordinating call (fun _ => sample (unif Dig)) (keptCode dec n)).run A
/-- Each phase with no finding runs on values of the form that the program gives, for cheaters that are one classical or quantum program. -/
def EndsFollowAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) n₀ M₀ S₀ m v, let M := m + coordMoves G n
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Capped A m v → let c := n₀ + own G M + coordCalls G n
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun y g =>
    pure ((∃ x ∈ y.1.2, ¬ x.Formed g.log.pub.1 fun i => (g.state i).2) ∧ Budget g.log)) (underKept dec n A))
    (checkError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The bound on misses, for cheaters that are one classical program with q calls and m moves. -/
def ProgressAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (A : Rogue D) msg n k j q n₀ M₀ S₀ r m (ρ ε : ℝ), let M := m + coordMoves G n
  G.Ok → j ≤ k → Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reads D dec → Reported D → 0 < ρ → 0 ≤ ε → Live.FailsFit (.ofReal ρ) (.ofReal ε) →
  (∀ z, Law.Calls Turn.isOracle (A z) q) → Common.Sends Turn.isOracle A m →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => (fun l => k ≤ l.countP (decide ·) ∧ Budget g.log) <$>
    (y.1.2.mapM (Outcome.misses (fun i => (g.state i).2) msg)).via fun z => .ask (.inl z) .ret) (underKept dec n A) ≤
    progressError G n k j (q + coordCalls G n) n₀ M₀ S₀ r M ρ ε
/-- Values at 128 machines, 2^56 steps, 2^64 runs and a set-up with 2^40 calls: the classical error for any adversary, and that of the claim on the log. -/
def BatchFigures : Prop := ∀ G : Setup, G.n = 128 → G.maxRuns = 2 ^ 64 → let c := 2 ^ 40 + own G (2 ^ 56)
  let e (q : ℕ) := checkError G + addedTerm (.counted q) G c (2 ^ 56)
  let e' (q : ℕ) := e q + (Gains.counted q).collide 1 c (1 / 2 ^ 384) + (Gains.counted q).collide 1 c (1 / 2 ^ 512)
  (1 / 2 ^ 193 ≤ e (2 ^ 128) ∧ e (2 ^ 128) ≤ 1 / 2 ^ 192) ∧ 1 ≤ e (2 ^ 257) ∧ (1 / 2 ^ 129 ≤ e' (2 ^ 128) ∧ e' (2 ^ 128) ≤ 1 / 2 ^ 128) ∧ 1 ≤ e' (2 ^ 193)
end MoulinMajority.Sealed.Identify
