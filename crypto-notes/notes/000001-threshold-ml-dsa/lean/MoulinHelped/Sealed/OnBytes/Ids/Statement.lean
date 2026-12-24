import MoulinHelped.Sealed.OnBytes.Statement
/-! # The sealed game of helped Moulin on bytes, counted in identifiers

The claims of `OnBytes/Statement` charge each step one batch and 32 attempts, so the caps allow 2^59 steps, which honest use fills with about 2^52
signatures among 25 parties. Here a win counts while honest processes have stepped under at most S identifiers, over all keys. An identifier names one
batch, so the caps ask for room for S + 1 batches of 32 attempts, and for a run at each machine of the game in each. They allow 2^59 - 1 identifiers, and 2^78 steps.

*Limits.* No party counts identifiers, and nothing is claimed once S is passed. The network alone makes a new one in two steps at one honest party, a helper too: a start or
a copy, and a first reply. So about 2^60 steps void the claims for all keys. The term for runs is 2^-105.4 at 2^59 identifiers among 25 machines and 2^-103 among 128. The other terms grow
with the steps, and guessed verdicts lead among them, at 2^-111 for 2^71 steps. Work is not counted: as written it is cubic in the steps, whatever S is, since each step wraps
the processes of a machine in one more search of a list (`giving`, `Books.mended`), and it voids the key-only term from about 2^53 steps over 2^23 keys and 2^60 for one key (2^47 and 2^55 at
the quantum price), by hand. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from
about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. With no step the relay voids the sum from about 2^110 calls on
whole streams, or 2^92 in superposition. So above these counts the claims have content only for a reduction with indexed tables, which is not written. A command to move a
key, which no party acts on, can make it count as lost. The claims on forks, refused commands and the finder
alone stay at 2^59 steps. Those on circuits (`OnBytes/Algorithm`) hold at these counts. The game, the budget, the relay, the reductions, the terms and all other limits
are those of
`OnBytes/Game`, `Statement`, `Claims` and `SecretClaims`. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Ids
open Classical Common Common.Threshold Finset MoulinMajority
open MoulinHelped.Sessions (types Driver startsBatch)
variable {G : Setup} {V α : Type} {D : Form G V}

/-- The identifiers under which honest processes have stepped. -/
def ids (w : Log (layered D)) : Finset Dig :=
  (w.events.filterMap fun | .step _ _ _ (_, some (_, rid, _)) _ => some rid | _ => none).toFinset
/-- The goal is reached with at most S identifiers. -/
def fewIds (S : ℕ) (win : Goal (layered D) α) : Goal (layered D) α := fun a g => do pure ((← win a g) ∧ #(ids g.log) ≤ S)
/-- The set-up is as in Sessions.Room, and the caps leave room for S + 1 batches with a run at each machine of the game, also where these are more than 128. -/
def Room (E : Driver G V) (n₀ M₀ S₀ S : ℕ) : Prop := Law.Calls startsBatch E 0 ∧ Law.Calls Move.isOra E n₀ ∧ Law.Calls (!Move.isOra ·) E M₀ ∧
  Law.Calls (· matches .start ..) E S₀ ∧ S₀ + G.n * (S + 1) ≤ G.maxRuns ∧ S + 1 ≤ G.maxBatches ∧ 32 * (S + 1) ≤ G.maxAttempts
/-- The premises for S identifiers, n calls and M steps. -/
def Fits (D : Form G V) (n₀ M₀ S₀ S n M : ℕ) : Prop := G.Ok ∧ Room D.driver n₀ M₀ S₀ S ∧ Clean.Sizes G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258

/-- Forgery, against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ S n M (level : Fin 5) A, Fits N.form n₀ M₀ S₀ S (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  reach N (fewIds S ((model N.form).unapproved level)) A ≤
    loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run A))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ S n M pre A, Fits N.form n₀ M₀ S₀ S (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  reach N (fewIds S found) A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run A)) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000
/-- Forgery, for each program with the gains of n calls in superposition in d layers and h classical calls. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ S n d h M (level : Fin 5)
  (B : Threshold.Adversary (onBytes N) (Forgery (types G V))), Fits N.form n₀ M₀ S₀ S (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (reach N (fewIds S ((model N.form).unapproved level)) B) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run B))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ S n d h M pre
  (B : Threshold.Adversary (onBytes N) Guess), Fits N.form n₀ M₀ S₀ S (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (reach N (fewIds S found) B) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run B)) pre κ +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- Both reductions make one call for each call of the adversary beside their own, and a bounded number of other moves. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ S n M, G.Ok → Room D.driver n₀ M₀ S₀ S →
  (∀ A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
    (∀ i, Law.Calls Move.isOra ((unlayer D).run A i) (n + n₀ + own G M)) ∧ Sends Move.isOra ((unlayer D).run A) (moves M₀ M)) ∧
  ∀ A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
    (∀ i, Law.Calls Move.isOra ((exposing D).run A i) (n + n₀ + own G M)) ∧ Sends Move.isOra ((exposing D).run A) (moves M₀ M)
/-- The sizes leave room for 2^59 - 1 identifiers and 2^72 steps among 128 parties, and the terms for runs and keys and the added terms are then small. -/
def Roomy : Prop := ∃ (G : Setup) (N : Setting G Unit), #(G.members N.home) = 128 ∧ Fits N.form 0 0 0 (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 72) (2 ^ 72) ∧ N.Apart ∧
  loss G 0 ≤ 1 / 2 ^ 102 ∧ addedTerm (.counted (2 ^ 128 + 4 * 2 ^ 72)) G (own G (2 ^ 72)) 0 (2 ^ 72) + 1 / 2 ^ 2000 ≤ (1 / 2 ^ 109 : ℝ)
end MoulinHelped.Sealed.OnBytes.Ids
