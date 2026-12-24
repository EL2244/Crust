import MoulinMajority.Sealed.Adaptive.Moves.Solver
import MoulinMajority.Sealed.Adaptive.Late.Statement
import MoulinMajority.Adaptive.OnBytes.Statement
/-! # Key runs on bytes under the sealed layer with falls and a real KEM: the claims on the process

The scheme, its budget and its goals are in `Moves/Process`, the reduction in `Moves/Reduction`, and the code of the solver against the KEM in `Moves/Solver`. The claims are those of `Sealed/Adaptive/Keys/Statement`, for the process that
reads bytes in any formats. The notes of that file on counts, on programmed oracles, on the terms of the KEM, on what voids or excuses and on work hold here, with these changes.
- There a new party starts on any named key at no cost. Here a start on a public part that no party had stored under the name in the task voids the claims on all keys.
- One ciphertext with two secrets that one machine made for one party is a win, also outside the budget and the caps.
- A fall also programs the late pads and the keys of the wide integers.
- Bytes add one search, for the key of the wide integers, and three terms: for equal hashes of committees or tasks, for a key that a fall shows and that equals a key in use, and for a ciphertext that one machine makes twice. The last is #P
  r^2 times the rate of equal ciphertexts.

The set P of ordered pairs and the number r are a premise on the adversary. No machine enforces it, and approvals would not give it under copies. `Moves/Statement` has the claims on bytes, where P holds all pairs, and all figures.
The KEM calls none of the oracles. For ML-KEM this is a heuristic. Its G is SHA3-512, as Hash is, its SampleNTT reads SHAKE128 on 34 bytes, as ExpandA does, and its J and PRF are SHAKE256, as H is, which the solvers program.

*Not counted.* `Counted` counts the acts of the reduction and its calls of H, ExpandA and the hash of the tie weights. `SolverCounted` counts calls of Encaps and Decaps. No claim here counts work, memory, or the private calls in steps and
at falls. The formats and the KEM are free code inside all solvers. No sampler is joined for the draws of streams that give a shown dither or shown wide integers. The solver against the KEM reports from its log of calls and drops the
verdict of the machines. As written this verdict searches all signing sets and lists of attempts with no bound. It need not be run, by reading, and no claim says so. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Common Common.Threshold Finset Moulin.Proof
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The moves and falls of the reduction in the game. -/
def moves (M : ℕ) : ℕ := 2 ^ 13 * M + 2
/-- The calls of oracles by honest code and by the reduction, for M steps and falls. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 14 * G.n + 2 ^ 23) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 12) * (M + 1)
/-- The root terms: nine searches for a secret of 64 bytes, new streams under seals, and a search for a sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  9 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions and guessed tags of 32 bytes. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  9 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    10 * secrets G M ^ 2 / 2 ^ 513 + 3 * v.collide 1 c (1 / 2 ^ 512) + M * G.n / 2 ^ 256
/-- The caps leave room for M steps. Those on keys and resharings stand in the goal. -/
def Room (G : Setup) (M : ℕ) : Prop := G.Fit ∧ min G.n 256 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
/-- The premises for n calls and M steps and falls. Ciphertexts have 1,568 bytes. -/
def Fits (W : Gear G) (n M : ℕ) : Prop :=
  Room G M ∧ Sized G (moves M) ∧ n + own G M ≤ 2 ^ 258 ∧ ∀ y m, (W.K.enc y m).1.length = 1568
variable {W : Gear G}
/-- The starts of key generations and resharings at machine i. -/
def keyStart (i : Party G) : Threshold.Move (layered W) → Bool
  | .step j _ (.inr (.start _ t ..)) => decide (j = i) && !(t matches .batch ..)
  | _ => false
/-- The starts that make a key for an ordered pair outside P. -/
def outside (P : Finset (Party G × Party G)) : Threshold.Move (layered W) → Bool
  | .step i _ (.inr (.start _ t ..)) => ∃ j ∈ mates i t, (i, j) ∉ P | _ => false
/-- At most M steps, falls and reads of the directory. Each machine starts at most r key runs, with partners in P. -/
def Paced (A : Threshold.Adversary (layered W) α) (M : ℕ) (P : Finset (Party G × Party G)) (r : ℕ) : Prop :=
  Sends Threshold.Move.isOracle A M ∧ ∀ y, (∀ i, Law.Calls (keyStart i) (A y) r) ∧ Law.Calls (outside P) (A y) 0
/-- The terms of the KEM at c calls: failed and repeated ciphertexts, and for each ordered pair of machines an advantage in IND-CCA2 with one key and
r challenges, and a guess of 32 bytes. -/
def kemTerm (fin : α → Seats W → X Bool) (P : Finset (Party G × Party G)) (r : ℕ) (A : Threshold.Adversary (layered W) α) (c : ℕ) : ℝ := let k := kit W P r
  Adaptive.OnBytes.placeTerms k + #P * r ^ 2 * W.K.clash + ∑ p ∈ P, (ManyKeys.cca W.K Unit r ((Adaptive.OnBytes.toKem k p).run ((upper W fin).run A)) + 4 * c / 2 ^ 256)

/-- A forgery, against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (W : Gear G) n M P r A, Fits W n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M P r →
  let c := n + own G M
  chance W forged A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer W (forging G)).run A)) + fixedPoint c (moves M)) +
    collision c (moves M) + addedTerm (.counted n) G (own G M) M + kemTerm judged P r A c
/-- The forger for key number κ around an adversary B in the game, which signs with a found key, and the chance that signing fails. -/
def resigned (G : Setup) (B : Attacker G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerFallsLate G κ B pre) + 1 / 2 ^ 171
/-- A key, or the share of a party that never fell. -/
def Secret : Prop := ∀ (G : Setup) (W : Gear G) n M P r pre A, Fits W n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M P r →
  let c := n + own G M
  chance W exposed A ≤ lossFalls G (fun κ => resigned G ((unlayer W (naming G)).run A) pre κ + fixedPoint c (moves M)) + addedTerm (.counted n) G (own G M) M + kemTerm sighted P r A c
/-- The reduction makes one call for each call of the adversary beside its own, and a bounded number of other acts. It answers a call of an oracle by
at most one call, of the game or of a private oracle, with no draw and no change of state. -/
def Counted : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (pick : Pick G α), let L := unlayer W pick
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Act.isOra fun _ => true) 1 L.host ∧ L.Profile Threshold.Move.isOracle Act.isOra (max · 1) ∧
  ∀ M A, G.Fit → Sends Threshold.Move.isOracle A M → L.Own Threshold.Move.isOracle (onBelow Act.isOra) A (own G M) ∧ Sends Act.isOra (L.run A) (moves M) ∧
    ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Act.isOra (L.run A i) (n + own G M)
/-- The solver makes a bounded number of calls of Encaps and Decaps, whatever the adversary asks of the oracles. -/
def SolverCounted : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) P r M A p y, G.Fit → Sends Threshold.Move.isOracle A M →
  Law.Calls (fun _ => true) ((Adaptive.OnBytes.toKem (kit W P r) p).run ((upper W fin).run A) y) (2 ^ 8 * M)
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (W : Gear G) x g, (model W).answer (.oracle x) g = .ask x fun y => .ret (y, g)
/-- At most f members of each committee have fallen, and in each session at most e parties that never fell and fork are among the signers of a batch, the parties of a key
generation, or the old parties of a resharing. -/
def Forked (w : Log (layered W)) (e : ℕ → ℕ) : Prop := G.Bears {j | w.Corrupt j} ∧ ∀ t rid, Ran w t rid →
  #{j ∈ t.signers | ¬ w.Corrupt j ∧ ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- With at most f falls and e such parties in each session, where f + e is below the threshold, the budget holds on each path. -/
def Borne : Prop := ∀ (G : Setup) (W : Gear G) (α : Type) (e : ℕ → ℕ) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α), G.Fit →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → ∀ y ∈ (fixed o ((model W).play ∅ A)).support, Forked y.2.log e → Budget y.2.log
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
