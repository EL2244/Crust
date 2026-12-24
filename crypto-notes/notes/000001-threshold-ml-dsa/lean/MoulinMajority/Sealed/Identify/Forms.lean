import MoulinMajority.Sealed.Identify.Alone
import MoulinMajority.Sealed.Identify.Values
import MoulinMajority.Sealed.Identify.Ends
/-! # Identification under the sealed layer: the two forms of cheaters

The cheaters of `Identify/Coordinator` answer each question from a state. Those of `Identify/Alone` are one program under the coordinator as a
layer. Each form gives the other, with the same chance for each event on the summary of the coordinator's life and the last state of the
game. So a claim on such events carries over to one program, classical or quantum, and the layer leaves out no cheaters with a state. `Covers`
charges each answer the largest count, so it does not give the least caps. The additive claims of `Identify/Tight` and the claims of
`Identify/Values` and `Identify/Ends` are carried over here. The last two have the collision on 48 bytes and no form with a search, so their
quantum bound is about 2^-60 at the figures of `Identify/Alone`, and void where that file says. The witnesses have four parties, or one layer of
one call, and none has the sizes of those figures. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The chance of an event for one program under the coordinator. -/
def chanceAlone (dec : Reader G) (n : ℕ) (A : Rogue D) (P : RunSummary G → Config (layered D) → Prop) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y.1 g)) ((coordinating call (fun _ => sample (unif Dig)) (coordCode dec n)).run A)
/-- The chance of an event for cheaters with a state. -/
def chanceJoined (dec : Reader G) (n : ℕ) (B : Cheaters D) (P : RunSummary G → Config (layered D) → Prop) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y.1 g)) (B.joined dec n)
/-- No answer of the program, and not its output, names party j as late, and the program gives j no order in run 0. -/
def Spares (j : Party G) : Prog (Turn D) Turn.Reply (Answer G) → Prop
  | .ret a => j ∉ a.mute
  | .draw _ k => ∀ b, Spares j (k b)
  | .ask x k => ((∀ a, x = .inr a → j ∉ a.mute) ∧ ∀ y, x ≠ .inl (.step j 0 (.inr y))) ∧ ∀ r, Spares j (k r)
/-- Cheaters with a state as one program that gives at most N answers and then ends with a. -/
def Cheaters.inOne (B : Cheaters D) (a : Answer G) : (N : ℕ) → B.σ → Option (Sight G V) → Prog (Turn D) Turn.Reply (Answer G)
  | N + 1, s, some u => ((B.act u s).via fun x => .ask (.inl x) .ret) >>= fun y => .ask (.inr y.1) (B.inOne a N y.2)
  | _, _, _ => pure a
/-- Each program with caps gives cheaters with a state that meet the premises of the earlier claims, at the gains under the coordinator's calls. -/
def Joins : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, Capped A m v → let w := v.under id (coordCalls G n); let M := m + coordMoves G n
  ∃ B : Cheaters D, (∀ P, chanceAlone dec n A P = chanceJoined dec n B P) ∧ Bounded dec B n M w ∧
    (w.Bounds Threshold.Move.isOracle (B.joined dec n) ∧ Common.Sends Threshold.Move.isOracle (B.joined dec n) M) ∧
    (w.Bounds marked (B.opened dec n) ∧ Common.Sends marked (B.opened dec n) M) ∧ (∀ j, (∀ z, Spares j (A z)) → B.Spare j) ∧
    ∀ q, (∀ z, Law.Calls Turn.isOracle (A z) q) → ∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) (q + coordCalls G n)
/-- Cheaters with a state give one program with the same chances, and with caps if each answer has caps. -/
def Covers : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (B : Cheaters D) a, let N := 5 * turns n
  let A : Rogue D := fun z => B.inOne a N (B.first z.1) z.2
  (∀ P, chanceAlone dec n A P = chanceJoined dec n B P) ∧ ∀ q m, (∀ x s, Law.Calls Threshold.Move.isOracle (B.act x s) q) →
    (∀ x s, Law.Calls (!·.isOracle) (B.act x s) m) → Capped A (N * (m + 1)) (.counted (N * q))
/-- Each honest party that the cheaters spare is late only if its first refusal had cause. -/
def LateWithCauseAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → Capped A m v →
  let c := own G (m + coordMoves G n) + coordCalls G n
  chanceAlone dec n A (fun y g => ∃ j ∉ G.corrupt, (∀ z, Spares j (A z)) ∧ Late y j ∧ ¬ Excused j (g.state j).1.1 g.log) ≤
    v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)
/-- The bound on failed sets, for cheaters that spare all honest parties outside X. -/
def TimelySetsBoundedAlone : Prop := ForAll fun G _ _ dec n A v c M => ∀ X : Finset (Party G), (∀ j ∉ G.corrupt ∪ X, ∀ z, Spares j (A z)) →
  Near (chanceAlone dec n A (Overrun X)) (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- For a classical program with q calls, the terms of the forms with a search add up. -/
def RareClassicalAlone (bad : (G : Setup) → RunSummary G → Prop) : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) n₀ M₀ S₀ m q,
  let M := m + coordMoves G n; G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Common.Sends Turn.isOracle A m →
  (∀ z, Law.Calls Turn.isOracle (A z) q) → oddsAlone dec n A true (bad G) ≤ blameError G + classicalTerm G (q + coordCalls G n) (n₀ + own G M) M
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def TrueFindingsClassicalAlone : Prop := RareClassicalAlone fun G (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
/-- The bound on sets that fail with a finding. -/
def FailedSetsClassicalAlone : Prop := RareClassicalAlone fun G (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)
/-- The same with no budget. -/
def SoundClassicalAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m q, G.Ok → Reads D dec → Common.Sends Turn.isOracle A m →
  (∀ z, Law.Calls Turn.isOracle (A z) q) → chanceAlone dec n A (fun y _ => ∃ x ∈ y.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1) ≤ soundTerm G (q + coordCalls G n) (m + coordMoves G n)
/-- The code of the coordinator with the log of Identify/Ends. -/
def keptCode (dec : Reader G) (n : ℕ) (z : Start D) : CoordCode D ((RunSummary G × List (Outcome G)) × List (Read G)) :=
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1, y.1.2.1.1, y.1.2.1.2, y.2.missed), y.1.2.2), y.2.read)) <$> p.run {}
/-- Without the log it is the code of Identify/Alone. -/
def SameAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (z : Start D),
  (fun y => (y.1.1, y.2)) <$> keptCode dec n z = (fun y => (y.1, y.2.read)) <$> coordCode dec n z
/-- Each load and each online phase with no finding has true values. -/
def EndsTrueAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → Capped A m v →
  let c := own G (m + coordMoves G n) + coordCalls G n
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => (fun l => ∃ P ∈ l, ¬ P) <$>
    (y.1.2.mapM (Outcome.right fun i => (g.state i).2)).via fun z => .ask (.inl z) .ret)
    ((coordinating call (fun _ => sample (unif Dig)) (keptCode dec n)).run A) ≤ v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)
/-- The premises of the claims on one program hold for 64 batches, 2^29 moves and answers and a set-up with no call, where the root of the bound with a
search is at most 2^-72 at 2^128 classical calls. The set-up can end with a key under which each honest party admits a batch. -/
def MetAlone : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (M₀ S₀ : ℕ) (o : (z : Oracle G) → Oracle.Ans G z), let M := 2 ^ 29 + coordMoves G 64
  G.Ok ∧ √(blameError G) + rest (.counted (2 ^ 128)) G 64 (own G M + coordCalls G 64) M ≤ 1 / 2 ^ 72 ∧ Room D.driver 0 M₀ S₀ M ∧ Reads D dec ∧ Reported D ∧
  ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1, 0 < G.f key.committee ∧ #(G.members key.committee ∩ G.corrupt) = G.f key.committee ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, Admits j (y.2.1 j).1.1 (.batch (G.members key.committee) key 4)
/-- One slot over two points, with answers of one bit. -/
def twoPoints : Quantum.Regs := ⟨Fin 2, ZMod 2, Unit, 1⟩
/-- A quantum adversary that calls the oracles at the points x in superposition, from the vector ψ, and ends with a. -/
def probe (x : Fin 2 → Oracle G) (g : (i : Fin 2) → Oracle.Ans G (x i) → ZMod 2) (a : Answer G) (ψ : twoPoints.Basis → ℂ) :
    Quantum.Attacker (Start D × Option (Sight G V)) (Turn D) Turn.Reply (Answer G) :=
  ⟨twoPoints, ψ, fun _ => .layer univ (fun i => .ask (.inl (.oracle (x i))) fun r => .ret (g i r)) (.ret a)⟩
/-- It meets the caps with one call in one layer. -/
def ProbeCapped : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) x g a ψ, Quantum.mass ψ = 1 → Capped (probe (D := D) x g a ψ).shadow 0 (.quantum 1 1 0)
end MoulinMajority.Sealed.Identify
