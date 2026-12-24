import MoulinMajority.Sealed.Identify.Statement
/-! # Identification under the sealed layer, with a search in place of a collision

The claims of `Identify/Statement` charge a false sum of tags that opens 48 zero bytes as a collision of two streams. Here it costs a
search at 2^-384 a point: a transcript hash fixes its set of taggers, so each hash and party has one true sum and one target. This needs
that a hash fixes the keys behind the tags, which is built in, since one uniform key serves a pair for all sharings. Section 8 of
proofs/resets-moulin-majority.md argues it from the name of the sharing, and has two targets, 2^-383 a point.

The price, which the proof there does not pay, is `veiled`: keys, draws and secrets are hidden once more, on G.n + 1 times the steps, with
equal secrets, guessed tags and collisions on 64 bytes. Among 128 machines and 2^56 steps the guessed tags cost 2^-186 at any number of
calls, and they lead the price up to 2^163 classical calls. So the form with a collision is the smaller one below about 2^100 classical calls,
and in the root forms with a budget and one key up to about 2^109. The error over ideal channels, 2^-328 a
run and 2^-146 a key, is larger than all other classical terms at these sizes up to 2^180 calls (`WholeFigures`).

The gains v bound the joined program with one more log, the hashes that the coordinator forms for identifiers and views, which no step
reads. A batch logs at most 21 of them, and M must cover this count. The steps of a batch are far more: `Identify/Alone` charges 73,602 among
128 machines. For q calls in superposition in d layers and h classical calls, the coordinator's among them, the
search is (√((c + h) μ) + 2 √(d q μ))² at μ = 2^-384, where c is `own` at the widened count of steps. Each term for collisions on 64 bytes is
at least 8 (d + h) (q + h)² / 2^512, which is 2^-189 where `Figures` prints 2^-221 for the search, and 1 at q = h = 2^169. No quantum program
of this form is built. `Identify/Alone` states the claims with bounds on the cheaters alone, classical or quantum, and prints a whole quantum
bound. No control shows a false sum that opens. Limits are those of `Identify/Statement`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (types Room)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V}

/-- The entry of the log for a call of the coordinator and its answer. -/
def hashed : (x : Threshold.Move (layered D)) → x.Reply → List (Hashed G × Dig)
  | .oracle (.inr (.hash (.rid t u))), y => [(.rid t u, y)]
  | .oracle (.inr (.hash (.view th r l))), y => [(.view th r l, y)]
  | _, _ => []
/-- The program of `Cheaters.joined`, which also gives this log. -/
def Cheaters.traced (B : Cheaters D) (dec : Reader G) (n : ℕ) : Threshold.Adversary (layered D) ((RunSummary G × List (Read G)) × List (Hashed G × Dig)) := fun z =>
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed), y.1.2.read), y.2.2)) <$> (p.run {}).serve (fun
    | .inl x, s => .ask x fun y => .ret (y, s.1, hashed x y ++ s.2)
    | .inr x, s => do
      let y ← B.act x s.1
      x.2.salt.elim (pure (y.1, y.2, s.2)) fun _ => (fun v => ({ y.1 with salt := v }, y.2, s.2)) <$> sample (unif Dig)) (B.first z, [])
/-- The steps that the proof counts: those of the game, and one for each entry of the log of sums. -/
def widened (G : Setup) (M : ℕ) : ℕ := (G.n + 1) * M
/-- The root term and the added term for hiding pair keys, draws and secrets once more, with equal secrets, guessed tags and collisions of
hashes on 64 bytes. -/
def veiled (v : Gains) (G : Setup) (M : ℕ) : ℝ × ℝ := let m := widened G M
  (3 * v.hideX 1 (own G m) (secrets G m / 2 ^ 512),
    3 * v.hideE 1 (own G m) (secrets G m / 2 ^ 512) + 3 * secrets G m ^ 2 / 2 ^ 513 + m * G.n / 2 ^ 256 + v.collide 1 (own G m) (1 / 2 ^ 512))
/-- The premises on the cheaters and the gains. -/
structure Bounded (dec : Reader G) (B : Cheaters D) (n M : ℕ) (v : Gains) : Prop where
  (grows : Grows v) (bounds : v.Bounds Threshold.Move.isOracle (B.traced dec n)) (sends : Sends Threshold.Move.isOracle (B.traced dec n) M)
  (short : 21 * n ≤ M)
/-- The search for a false sum. -/
def sought (v : Gains) (G : Setup) (M : ℕ) : ℝ := max 0 (v.search 1 (own G (widened G M)) (1 / 2 ^ 384))
/-- The bound on the chance of bad: the root of the chance is at most the sum of two roots and the root terms. -/
def RareTight (bad : (G : Setup) → RunSummary G → Prop) : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Bounded dec B n M v → let c := n₀ + own G M
  √(odds dec B n (bad G)) ≤ √(blameError G + v.collide 1 c (1 / 2 ^ 512) + addedTerm v G c M) + rootTerm v G c M +
    (√(sought v G M + (veiled v G M).2) + (veiled v G M).1)
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def NoHonestBlamedTight : Prop := RareTight fun G (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
/-- The bound on sets that fail with a finding. -/
def FailedSetsBoundedTight : Prop := RareTight fun G (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)
/-- With no budget, each finding but a list that does not fit is sound. -/
def SoundWithoutBudgetTight : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec →
  Bounded dec B n M v →
  √((model D).adv (.random (Oracle.law G)) G.corrupt (fun y _ => pure (∃ x ∈ y.1.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1)) (B.joined dec n)) ≤
    √(v.collide 1 (own G M) (1 / 2 ^ 512)) + (√(sought v G M + (veiled v G M).2) + (veiled v G M).1)
/-- All terms but the error over ideal channels, for a classical program with q calls. -/
def classicalTerm (G : Setup) (q c M : ℕ) : ℝ := let v := Gains.counted q
  v.collide 1 c (1 / 2 ^ 512) + addedTerm v G c M + (sought v G M + (veiled v G M).2)
/-- The terms of the claim with no budget, for a classical program with q calls. -/
def soundTerm (G : Setup) (q M : ℕ) : ℝ := let v := Gains.counted q; v.collide 1 (own G M) (1 / 2 ^ 512) + (sought v G M + (veiled v G M).2)
/-- Against classical cheaters, where the joined program makes q calls and M steps, the terms add up. -/
def TrueFindingsClassical : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ q M, G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → (∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) q) →
  Sends Threshold.Move.isOracle (B.joined dec n) M → 21 * n ≤ M →
  odds dec B n (fun (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨ (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨
    ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ≤ blameError G + classicalTerm G q (n₀ + own G M) M
/-- The same for the bound on sets that fail with a finding. -/
def FailedSetsClassical : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ q M, G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → (∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) q) →
  Sends Threshold.Move.isOracle (B.joined dec n) M → 21 * n ≤ M →
  odds dec B n (fun (key, p, l, missed) =>
    let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
    K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ≤
    blameError G + classicalTerm G q (n₀ + own G M) M
/-- The same with no budget. -/
def SoundClassical : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n q M, G.Ok → Reads D dec →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) q) → Sends Threshold.Move.isOracle (B.joined dec n) M → 21 * n ≤ M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y _ => pure (∃ x ∈ y.1.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1)) (B.joined dec n) ≤ soundTerm G q M
/-- The program with the log is the joined one once the log is dropped, and counts on the joined one give the premises. -/
def DropsLog : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n, (∀ z, Prod.fst <$> B.traced dec n z = B.joined dec n z) ∧
  ∀ q M, (∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) q) → Sends Threshold.Move.isOracle (B.joined dec n) M → 21 * n ≤ M →
    Bounded dec B n M (.counted q)
/-- Among 128 machines and 2^56 steps: the floor from guessed tags, the crossing of the two forms between 2^99 and 2^100 classical calls, and
the whole classical bound at 2^180 calls beside as many calls of the set-up, for one key and for 2^23 keys, and the bound with no budget. Last, the least value of the quantum
term for collisions. -/
def WholeFigures : Prop := (∀ G : Setup, G.n = 128 → G.maxRuns ≤ 2 ^ 64 → let M := 2 ^ 56; let x := blameError G + classicalTerm G (2 ^ 180) (2 ^ 180 + own G M) M
  (∀ v, Grows v → 1 / 2 ^ 186 ≤ (veiled v G M).2) ∧ (Gains.counted (2 ^ 99)).collide 1 (own G M) (1 / 2 ^ 384) < 1 / 2 ^ 186 ∧
  sought (.counted (2 ^ 100)) G M + (veiled (.counted (2 ^ 100)) G M).2 < (Gains.counted (2 ^ 100)).collide 1 (own G M) (1 / 2 ^ 384) ∧
  (G.maxKeys = 1 → 1 / 2 ^ 146 ≤ blameError G ∧ x ≤ 1 / 2 ^ 145) ∧ (G.maxKeys = 2 ^ 23 → 1 / 2 ^ 123 ≤ blameError G ∧ x ≤ 1.001 / 2 ^ 123) ∧
  soundTerm G (2 ^ 160) M ≤ 1 / 2 ^ 185 ∧ soundTerm G (2 ^ 180) M ≤ 1.01 / 2 ^ 152) ∧
  ∀ (q d h c : ℕ) (μ : ℝ), 0 ≤ μ → 8 * ((d : ℝ) + h) * ((q : ℝ) + h) ^ 2 * μ ≤ (Gains.quantum q d h).collide 1 c μ
/-- Among 128 machines and 2^56 steps, with no calls of the set-up: the search and the classical terms but the error over ideal channels at
2^128, 2^160 and 2^180 calls, and the search alone at 2^128 calls in superposition in 2^32 layers beside 2^64 classical calls. -/
def Figures : Prop := ∀ G : Setup, G.n = 128 → let M := 2 ^ 56; let c := own G M
  (sought (.counted (2 ^ 128)) G M ≤ 1 / 2 ^ 255 ∧ classicalTerm G (2 ^ 128) c M ≤ 1 / 2 ^ 185) ∧
  (sought (.counted (2 ^ 160)) G M ≤ 1 / 2 ^ 223 ∧ classicalTerm G (2 ^ 160) c M ≤ 1 / 2 ^ 167) ∧
  (sought (.counted (2 ^ 180)) G M ≤ 1 / 2 ^ 203 ∧ classicalTerm G (2 ^ 180) c M ≤ 1 / 2 ^ 147) ∧
  sought (.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)) G M ≤ 1 / 2 ^ 221
end MoulinMajority.Sealed.Identify
