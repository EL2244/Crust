import MoulinMajority.Sealed.Identify.Complete
import MoulinMajority.Sealed.Identify.Tight
/-! # Identification under the sealed layer, with bounds on the cheaters alone

From the end of the set-up on, the cheaters are one program. It makes moves of the game and gives answers, and each answer returns what the
coordinator shows next. The coordinator of `Identify/Coordinator` is a layer around this program: its state is a place in the coordinator's
code. It passes each call of an oracle on, refuses each input to a process of the coordinator, and refuses all moves once the coordinator has
ended. The output of the cheaters is their answer to all later questions. `Identify/Forms` shows that these cheaters and those with a state
give each other, with equal chances.

So the claims of `Identify/Statement`, `Identify/Complete` and `Identify/Tight` hold for a classical program with q calls in all, and for a
quantum adversary with q calls in superposition, in d layers, and h classical calls. The cheaters' part in key generation lies in the set-up, a
classical program with n₀ calls of H, ExpandA and the hash of the tie weights alone, which count beside those of honest code. So do the calls of the coordinator, as
`coordCalls`, while its steps and questions enter M, as `coordMoves`. Both are linear in the number n of batches that it may lead, and charge each batch 32 phases
whatever the run does. At 128 machines caps of 2^60 and 2^64 attempts leave room for under 2^39 and 2^43 batches, and 2^64 runs for under 2^41.

Figures. Take 128 machines, 2^38 batches, 2^56 steps in all, n₀ = 2^64, q = 2^128 and d = h = 2^64. The steps need a cap of 2^61 attempts.
The term for the collision on 48 bytes lies
between 2^-60 and 2^-59. In the forms with a search all terms beside the error over ideal channels add at most 2^-91 to the root of the
chance, and the whole bound is 1.001 · 2^-146 with one key and 1.001 · 2^-123 with 2^23 keys. This is no margin of identification on bytes, since
pair keys are uniform here. With ML-KEM, Theorem C of proofs/resets-moulin-majority.md adds its advantage and the search for the secret of one
ciphertext, which is 2^-61 at these counts and 2^-126 at 2^128 classical calls.

Limits. For quantum adversaries a term for collisions at mass μ is at least 8 (d + h) (q + h)² μ, and at least c³ μ in the other calls c. So the
forms with the collision on 48 bytes are void at q = d = 2^127, at h = 2^127, at q = 2^158 with d = h = 2^64, and at n₀ = 2^128. In the forms with a
search the added root is at least 2^-63 at q = d = 2^128. At q = h and d = 2^32 it is at least 2^-62, 2^-14 and 1 for 2^128, 2^160 and 2^180 calls,
where the root of the term for collisions in Table 1 of proofs/resets-moulin-majority.md is 2^-109, 2^-77 and 2^-57. From the second row on this is weaker than
the term there for the secret of a ciphertext. These forms are void from about 2^169 classical calls or calls in a row (`LimitsAlone` states 2^170), and those
with a budget from n₀ = 2^171. The claim on failures counts
its terms n times, so at 2^20 batches it is void from 2^163 classical calls beside quantum ones. No control
shows a false finding. The claims are statistical, so no reduction to a hard problem occurs. The other limits are those of the three files. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {D : Form G V}

/-- A place in a program: the draws and the replies on the way to it. The state of a layer is a small type, so it holds a place and not a program. -/
def Place : Prog Q R α → Type
  | .ret _ => Unit
  | .draw (β := β) _ k => Option ((b : β) × Place (k b))
  | .ask x k => Option ((r : R x) × Place (k r))
def Place.top : (p : Prog Q R α) → Place p | .ret _ => () | .draw .. => none | .ask .. => none
/-- The rest of the program from this place on. -/
def Place.rest : (p : Prog Q R α) → Place p → Prog Q R α
  | .ret a, _ => .ret a
  | .draw q k, u => Option.elim u (.draw q k) fun y => rest (k y.1) y.2
  | .ask x k, u => Option.elim u (.ask x k) fun y => rest (k y.1) y.2
/-- A place in the rest, as a place in the whole. -/
def Place.join : (p : Prog Q R α) → (u : Place p) → Place (rest p u) → Place p
  | .ret _, _, _ => ()
  | .draw .., none, w => w
  | .draw _ k, some y, w => some ⟨y.1, join (k y.1) y.2 w⟩
  | .ask .., none, w => w
  | .ask _ k, some y, w => some ⟨y.1, join (k y.1) y.2 w⟩

/-- What the coordinator shows at a question. -/
abbrev Sight (G : Setup) (V : Type) := Held G × Seen G V
/-- Code that makes moves of the game and puts questions to the cheaters. -/
abbrev CoordCode (D : Form G V) := Prog (Threshold.Move (layered D) ⊕ Sight G V) (Two Threshold.Move.Reply fun _ => Answer G)
/-- The code of the coordinator for at most n batches. -/
def coordCode (dec : Reader G) (n : ℕ) (z : Start D) : CoordCode D (RunSummary G × Held G) :=
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => ((y.1.1, y.1.2.1, y.1.2.2, y.2.missed), y.2)) <$> p.run {}
/-- A move of the game, or an answer to the coordinator. -/
abbrev Turn (D : Form G V) := Threshold.Move (layered D) ⊕ Answer G
abbrev Turn.Reply : Turn D → Type := Two Threshold.Move.Reply fun _ => Option (Sight G V)
def Turn.isOracle : Turn D → Bool := Sum.elim Threshold.Move.isOracle fun _ => false
/-- The cheaters as one program, given the public value, the states of corrupt machines and the first question. -/
abbrev Rogue (D : Form G V) := Start D × Option (Sight G V) → Prog (Turn D) Turn.Reply (Answer G)
/-- The reply to a refused move. -/
def refusal : (x : Threshold.Move (layered D)) → x.Reply
  | .oracle z => (Oracle.law G z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
variable (mv : (x : Threshold.Move (layered D)) → Prog Q' R' x.Reply) (salt : Shot G → Prog Q' R' Dig)
/-- What the coordinator shows at its next question, if it has one. -/
def asks : CoordCode D α → Option (Sight G V) | .ask (.inr u) _ => some u | _ => none
/-- The coordinator runs up to its next question. -/
def upTo : (p : CoordCode D α) → Prog Q' R' (Place p)
  | .draw q k => .draw q fun b => (some ⟨b, ·⟩) <$> upTo (k b)
  | .ask (.inl x) k => mv x >>= fun r => (some ⟨r, ·⟩) <$> upTo (k r)
  | p => pure (.top p)
/-- A fresh salt takes its place in the answer. -/
def salting (u : Sight G V) (a : Answer G) : Prog Q' R' (Answer G) := u.2.salt.elim (pure a) fun x => ({ a with salt := · }) <$> salt x
/-- The coordinator takes an answer. -/
def resume (a : Answer G) : (p : CoordCode D α) → Prog Q' R' (Place p)
  | .ask (.inr u) k => salting salt u a >>= fun a => (some ⟨a, ·⟩) <$> upTo mv (k a)
  | p => pure (.top p)
/-- A move passes unless it gives an input to a process of the coordinator, or the coordinator has ended. -/
def forwards (u : Option (Sight G V)) (x : Threshold.Move (layered D)) : Prog Q' R' x.Reply :=
  if ∃ y ∈ u, ¬ y.1.Holds x then mv x else pure (refusal x)
/-- The coordinator with the code H around the cheaters, where mv makes a move and salt gives a salt. -/
def coordinating (H : Start D → CoordCode D α) : Common.Layer (Start D × Option (Sight G V)) (Turn.Reply (D := D)) (Answer G) (Start D) R' α :=
  let below {β : Type} (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun x => call (Sum.inl x)
  { σ := (z : Start D) × Place (H z), Z := Empty, V := Nothing, ν e := e.elim
    first z := below ((fun u => ((z, asks (u.rest _)), ⟨z, u⟩)) <$> upTo mv (H z))
    host
      | .inl x, s => (·, s) <$> below (forwards mv (asks (s.2.rest _)) x)
      | .inr a, s => below ((fun u => (if (asks (s.2.rest _)).isSome then asks (u.rest _) else none, ⟨s.1, s.2.join _ u⟩)) <$> resume mv salt a (s.2.rest _))
    last a s := below ((s.2.rest _).via fun | .inl x => mv x | .inr u => salting salt u a) }
/-- The chance that bad holds. If b is set, the key must also be a kept one and the run within the budget. -/
def oddsAlone (dec : Reader G) (n : ℕ) (A : Rogue D) (b : Bool) (bad : RunSummary G → Prop) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (bad y.1 ∧ (b → y.1.1 ∈ g.log.pub.1 ∧ Budget g.log)))
    ((coordinating call (fun _ => sample (unif Dig)) (coordCode dec n)).run A)
/-- A bound on the rounds of n batches. A phase that runs uses at least one of at most 32 attempts. -/
def turns (n : ℕ) : ℕ := 282 * n + 1
/-- The calls of oracles and the other moves of the coordinator. -/
def coordCalls (G : Setup) (n : ℕ) : ℕ := turns n * (4 * G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11)
def coordMoves (G : Setup) (n : ℕ) : ℕ := turns n * (2 * G.n + 5)

/-- The cheaters make m moves and answers, and are classical with q calls or quantum with caps. v are their gains. -/
def Capped (A : Rogue D) (m : ℕ) (v : Gains) : Prop := Common.Sends Turn.isOracle A m ∧
  ((∃ q, v = .counted q ∧ ∀ z, Law.Calls Turn.isOracle (A z) q) ∨ ∃ q d h, v = .quantum q d h ∧
    ∃ B : Quantum.Attacker _ (Turn D) Turn.Reply (Answer G), B.Caps Turn.isOracle 1 q d h ∧ A = B.shadow)
/-- A claim with the premises of Identify/Statement, for M steps in all and c calls of honest code, the set-up and the coordinator. -/
def ForAll (P : (G : Setup) → (V : Type) → (D : Form G V) → Reader G → ℕ → Rogue D → Gains → (c M : ℕ) → Prop) : Prop :=
  ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) n₀ M₀ S₀ m v, let M := m + coordMoves G n
    G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Capped A m v → P G V D dec n A v (n₀ + own G M + coordCalls G n) M
def RareAlone (bad : (G : Setup) → RunSummary G → Prop) : Prop := ForAll fun G _ _ dec n A v c M =>
  Near (oddsAlone dec n A true (bad G)) (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def NoHonestBlamedAlone : Prop := RareAlone fun G (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
/-- The bound on sets that fail with a finding. -/
def FailedSetsBoundedAlone : Prop := RareAlone fun G (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)
/-- With no budget and for any key, each finding but a list that does not fit is sound. -/
def SoundWithoutBudgetAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → Capped A m v →
  let c := own G (m + coordMoves G n) + coordCalls G n
  oddsAlone dec n A false (fun y => ∃ x ∈ y.2.2.1, ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1) ≤
    v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)
/-- A batch that fails before its commit point leaves a finding. -/
def FailureGivesFindingAlone : Prop := ForAll fun G _ _ dec n A v c M =>
  oddsAlone dec n A true Silent ≤ max 0 (v.search 1 c (1 / 2 ^ 513)) + n * ((√(sourceChance + addedTerm v G c M) + rootTerm v G c M) ^ 2 +
    (√(rowChance + v.freshE 1 c 1 (1 / 2 ^ 512)) + v.freshX 1 c 1 (1 / 2 ^ 512)) ^ 2)
/-- All terms of Identify/Tight but the error over ideal channels, as a sum of roots. -/
def rest (v : Gains) (G : Setup) (n c M : ℕ) : ℝ := let w := v.under id (coordCalls G n)
  √(v.collide 1 c (1 / 2 ^ 512) + addedTerm v G c M) + rootTerm v G c M + (√(sought w G M + (veiled w G M).2) + (veiled w G M).1)
def RareTightAlone (bad : (G : Setup) → RunSummary G → Prop) : Prop := ForAll fun G _ _ dec n A v c M =>
  √(oddsAlone dec n A true (bad G)) ≤ √(blameError G) + rest v G n c M
/-- The first claim, with a search in place of the collision on 48 bytes. -/
def NoHonestBlamedTightAlone : Prop := RareTightAlone fun G (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
/-- The second claim, with the search. -/
def FailedSetsBoundedTightAlone : Prop := RareTightAlone fun G (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)
/-- The claim with no budget, with the search. -/
def SoundWithoutBudgetTightAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → Capped A m v →
  let M := m + coordMoves G n; let w := v.under id (coordCalls G n)
  √(oddsAlone dec n A false fun y => ∃ x ∈ y.2.2.1, ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1) ≤
    √(v.collide 1 (own G M + coordCalls G n) (1 / 2 ^ 512)) + (√(sought w G M + (veiled w G M).2) + (veiled w G M).1)
/-- Among 128 machines, for 2^38 batches, 2^56 steps in all and a set-up with 2^64 calls: the counts of the coordinator, and the terms at 2^128
classical calls and at 2^128 calls in superposition in 2^64 layers beside 2^64 classical calls, where the collision on 48 bytes is far larger.
Last, the whole quantum bound at 2^64 runs, for one key and for 2^23 keys. -/
def FiguresAlone : Prop := ∀ G : Setup, G.n = 128 → let n := 2 ^ 38; let M := 2 ^ 56; let c := 2 ^ 64 + own G M + coordCalls G n
  let v := Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 64)
  coordCalls G n ≤ 2 ^ 64 ∧ coordMoves G n ≤ 2 ^ 55 ∧ rest (.counted (2 ^ 128)) G n c M ≤ 1 / 2 ^ 92 ∧ rest v G n c M ≤ 1 / 2 ^ 91 ∧
    1 / 2 ^ 60 ≤ v.collide 1 c (1 / 2 ^ 384) ∧ v.collide 1 c (1 / 2 ^ 384) ≤ 1 / 2 ^ 59 ∧
    ∀ x : ℝ, G.maxRuns ≤ 2 ^ 64 → √x ≤ √(blameError G) + rest v G n c M → (G.maxKeys = 1 → x ≤ 1.001 / 2 ^ 146) ∧ (G.maxKeys = 2 ^ 23 → x ≤ 1.001 / 2 ^ 123)
/-- Where the quantum bounds are weak or void, and how many batches the caps hold among 128 machines. -/
def LimitsAlone : Prop := (∀ G n c M, 1 / 2 ^ 62 ≤ rest (.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)) G n c M ∧ 1 / 2 ^ 14 ≤ rest (.quantum (2 ^ 160) (2 ^ 32) (2 ^ 160)) G n c M ∧
    1 ≤ rest (.quantum (2 ^ 180) (2 ^ 32) (2 ^ 180)) G n c M ∧ 1 ≤ rest (.quantum 1 1 (2 ^ 170)) G n c M ∧ 1 / 2 ^ 63 ≤ rest (.quantum (2 ^ 128) (2 ^ 128) 0) G n c M ∧
    1 ≤ rest (.quantum (2 ^ 170) (2 ^ 170) 0) G n c M ∧ ∀ q d h, 2 ^ 171 ≤ c → 1 ≤ rest (.quantum q d h) G n c M) ∧
  (∀ c, 1 ≤ (Gains.quantum (2 ^ 127) (2 ^ 127) 0).collide 1 c (1 / 2 ^ 384) ∧ 1 ≤ (Gains.quantum 1 1 (2 ^ 127)).collide 1 c (1 / 2 ^ 384) ∧
    1 ≤ (Gains.quantum (2 ^ 158) (2 ^ 64) (2 ^ 64)).collide 1 c (1 / 2 ^ 384) ∧ 1 ≤ 2 ^ 20 * (Gains.quantum 1 1 (2 ^ 163)).collide 1 c (1 / 2 ^ 512) ∧
    ∀ q d h, 2 ^ 128 ≤ c → 1 ≤ (Gains.quantum q d h).collide 1 c (1 / 2 ^ 384)) ∧
  ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ m n, G.n = 128 → Room D.driver n₀ M₀ S₀ (m + coordMoves G n) →
    (G.maxAttempts ≤ 2 ^ 60 → n < 2 ^ 39) ∧ (G.maxAttempts ≤ 2 ^ 64 → n < 2 ^ 43) ∧ (G.maxRuns ≤ 2 ^ 64 → n < 2 ^ 41)
/-- The layer answers a call of an oracle by at most one call, with no draw and no change of state. -/
def AnswersPointwise : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (α : Type) (H : Start D → CoordCode D α),
  Law.Pointwise Turn.isOracle (onBelow Threshold.Move.isOracle) 1 (coordinating call (fun _ => sample (unif Dig)) H).host
end MoulinMajority.Sealed.Identify
