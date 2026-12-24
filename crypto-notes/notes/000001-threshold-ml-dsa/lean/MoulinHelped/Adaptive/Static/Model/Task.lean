-- Counterpart under static corruption: `MoulinHelped.Model.Task`.
import Common.Laws
import MoulinMajority.Model.Fold
import MoulinHelped.Adaptive.Static.Model.Program
/-! # Committees, tasks and the dealing of random sharings

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

A committee fixes T and f with f ≤ T - 1 and 2 f + 1 ≤ N. A batch runs on at least max(T, 2 f + 1) parties, so it has
an honest majority, and it names T of them as signers. The other holders help: they take part in preprocessing,
deposit one message, and may go offline. The dealing is that of majority Moulin, with further kept values for one-time MACs. -/
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {α β O Q : Type} {R : Q → Type}

/-- The static part of the game: all parties of all committees, and caps on the number of runs. -/
structure Setup where
  /-- `n`: The number of parties over all committees. `maxRuns`: The cap on runs, counted at each honest party. `maxKeys`:
  The cap on key generations. `maxBatches`: The cap on batches. `maxReshares`: The cap on resharings. `maxAttempts`:
  The cap on signing attempts. -/
  (n maxRuns maxKeys maxBatches maxReshares maxAttempts : ℕ)
  /-- `committee`: The committee of each party. `point`: The evaluation point of each party in its committee's sharings. -/
  (committee point : Fin n → ℕ)
  /-- The threshold T of each committee. -/
  (threshold : ℕ → ℕ)
  /-- The parameter set of each committee. -/
  (params : ℕ → Proof.Class)
  /-- The most corrupt parties that each committee tolerates. -/
  (f : ℕ → ℕ)
variable {G : Setup}
/-- A party, by its number. -/
abbrev Party (G : Setup) := Fin G.n
/-- The parties that count as corrupt. -/
def Setup.corrupt [Bad] (G : Setup) : Finset (Party G) := {j | Bad.mem j.val}
variable [Bad]
/-- The members of committee ρ. -/
def Setup.members (G : Setup) (ρ : ℕ) : Finset (Party G) := {j | G.committee j = ρ}
/-- max(T, 2 f + 1), the least number of parties in a batch. -/
def Setup.minBatch (G : Setup) (ρ : ℕ) : ℕ := max (G.threshold ρ) (2 * G.f ρ + 1)
/-- Points lie in [1, 128] and rise with the parties of a committee. Each committee has 1 ≤ f < T, max(T, 2 f + 1) ≤ N,
the small parameter set, and at most f corrupt members. -/
def Setup.Ok (G : Setup) : Prop := (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) ∧ ∀ ρ, StrictMonoOn G.point (G.members ρ) ∧
  #(G.members ρ ∩ G.corrupt) ≤ G.f ρ ∧ (G.members ρ = ∅ ∨ (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ G.minBatch ρ ≤ #(G.members ρ) ∧ G.params ρ = .c32)
/-- The public part of a stored share: the number of the run that wrote it, the number of its key, its committee, the seed
ρ and the public vector t. -/
structure KeyInfo where (runNo keyNo committee : ℕ) (rho : Shared.Gauss.Key) (t : Vec 6 Fq)
/-- The number of attempts, in a packed batch the numbers of slots and of holders, and the points of the signers. -/
structure Size where (attempts : ℕ) (slots holderCount : ℕ := 0) (signers : Finset ℕ := ∅)
/-- A key generation of committee ρ, a batch among the parties S under a key, or a resharing from the parties S to
committee ρ. -/
inductive Task (G : Setup) | keygen (ρ : ℕ) | batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) | reshare (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)
variable (t : Task G)
/-- The committee that holds the key. -/
def Task.committee : ℕ := match t with | .keygen ρ => ρ | .batch _ k _ | .reshare _ k _ => k.committee
/-- The parties that run the task and hold, or make, the key. -/
def Task.parties : Finset (Party G) := match t with | .keygen ρ => G.members ρ | .batch S .. | .reshare S .. => S
/-- The parties that receive the key in a resharing. -/
def Task.receivers : Finset (Party G) := match t with | .reshare _ _ ρ => G.members ρ | _ => ∅
/-- The number of attempts of a batch. -/
def Task.attempts : ℕ := match t with | .batch _ _ K => K.attempts | _ => 0
/-- The number of slots of a packed batch, or 0. -/
def Task.slots : ℕ := match t with | .batch _ _ K => K.slots | _ => 0
/-- The T signers that a batch names. -/
def Task.signers : Finset (Party G) := match t with | .batch S _ K => {j ∈ S | G.point j ∈ K.signers} | _ => ∅
/-- The parties that keep the outputs of a batch: all of them in a plain batch, and in a packed batch the signers with the
least other parties. -/
def Task.holders : Finset (Party G) := match t with
  | .batch S _ ⟨_, _ + 1, w, _⟩ => t.signers ∪ (((S \ t.signers).sort (· ≤ ·)).take (w - #t.signers)).toFinset | _ => t.parties
/-- The task after the commit point, where a packed batch goes on as a plain batch among its holders. -/
def Task.afterCommit : Task G := match t with | .batch _ key ⟨K, _ + 1, _, T⟩ => .batch t.holders key ⟨K, 0, 0, T⟩ | _ => t
/-- The numbers of MAC keys and masks of a batch, mod P and mod q. -/
def Task.macCount : ℕ × ℕ := (4 + 1284 * t.attempts, 1536 + (8 + 8 * #t.signers) * t.attempts)
/-- The number of rounding candidates that the coordinator audits. -/
def Task.audits : ℕ := if t.slots = 0 then t.attempts else max 4 (t.attempts / 4)
/-- The number of rounding candidates: one for each attempt and one for each audit. -/
def Task.candidates : ℕ := t.attempts + t.audits
/-- The bound on corrupt parties of the task's committee. -/
def Task.f : ℕ := G.f t.committee
/-- The parameter set of that committee. -/
def Task.row : Row := (G.params t.committee).row
/-- A sampler whose f + 1 draws together reach the variance of the sampler d, with its last weight rounded up to ten leading bits. -/
def narrowChain (f : ℕ) (d : ℕ × ℕ) : ℕ × ℕ := let sq (d : ℕ × ℕ) := ((Sampler.weights d.1 d.2).map (· ^ 2)).sum
  let share := ceilDiv (sq d) (f + 1); let n := ((List.range' 1 20).filter fun k => sq (k, 0) ≤ share).getLastD 0
  let rest := share - sq (n, 0); let e := ((List.range 64).find? fun b => rest ≤ (2 ^ b - 1) ^ 2).getD 0 - 10
  (n, ((List.range 1025).find? fun a => rest ≤ (a * 2 ^ e) ^ 2).getD 0 * 2 ^ e)
/-- The parameters with the dither of one rounding party. -/
def Setup.roundingRow (G : Setup) (ρ : ℕ) : Row := let r := (G.params ρ).row
  { r with d1 := narrowChain (G.f ρ) r.d1, d2 := narrowChain (G.f ρ) r.d2 }
/-- That parameter set with the dither of one rounding party. -/
def Task.roundingRow : Row := G.roundingRow t.committee
/-- A key generation or batch has max(T, 2 f + 1) parties or more, a resharing has T or more, and a batch names T signers. -/
def Task.Enough : Prop := match t with
  | .keygen ρ => G.minBatch ρ ≤ #(G.members ρ) | .reshare S k _ => G.threshold k.committee ≤ #S
  | .batch S k K => G.minBatch k.committee ≤ #S ∧ #K.signers = G.threshold k.committee ∧ K.signers ⊆ S.image G.point
/-- The tests that a party makes on a task. A batch has 4 to 32 attempts, a multiple of 4, and a packed batch with k slots
needs 2 (f + k - 1) + 1 parties. -/
def Task.Ok : Prop := t.parties ⊆ G.members t.committee ∧ t.parties.Nonempty ∧ t.Enough ∧ match t with
  | .keygen _ => True
  | .batch S _ ⟨K, k, w, _⟩ => 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K ∧
      (k = 0 ∧ w = 0 ∨ 2 ≤ k ∧ 2 * (t.f + k - 1) + 1 ≤ #S ∧ G.minBatch t.committee ≤ w ∧ w ≤ #S)
  | .reshare _ k ρ => ρ ≠ k.committee ∧ G.params ρ = G.params k.committee ∧ (G.members ρ).Nonempty
/-- The dealers are the 2 f + 1 least holders. In key generation and in a plain batch only they deal. In a resharing all old parties deal. -/
def Task.dealers : List (Party G) := match t with | .reshare S .. => S.sort (· ≤ ·) | _ => (t.holders.sort (· ≤ ·)).take (2 * t.f + 1)
/-- The 2 f + 1 least holders round the nonce masks from mod P to mod q. -/
def Task.rounders : Finset (Party G) := ((t.holders.sort (· ≤ ·)).take (2 * t.f + 1)).toFinset
/-- The parties over which i's pad cancels after the commit point. -/
def Task.padSet (i : Party G) : Finset (Party G) := if i ∈ t.receivers then t.receivers else t.holders
/-- The Lagrange weight at 0 of party i among the parties s, and 0 for any other party. -/
def weightIn (s : Finset (Party G)) (i : Party G) : Twin := if i ∈ s then MoulinMajority.weight G.point s i 0 else 0

/-- A shared value of a program is an affine function of the plain (false) and kept (true) dealt values mod P. -/
abbrev Affine := (Bool → ℕ → Fp) →ᵃ[Fp] Fp
instance : One Affine := ⟨AffineMap.const _ _ 1⟩
/-- Dealt value number n of the plain (false) or kept (true) deal. -/
def cell (b : Bool) (n : ℕ) : Affine := (LinearMap.proj n ∘ₗ LinearMap.proj b : (Bool → ℕ → Fp) →ₗ[Fp] Fp).toAffineMap
/-- The sizes of a run and its program: the counts of signs, plain masks, kept values mod P and mod q, and products, the
place of the first kept mask, and the program, which reads the signs and the rounding candidates in use. -/
structure Plan where (signs masks kept keptModQ products firstKeptMask : ℕ) (program : (ℕ → Affine) → (ℕ → ℕ) → Program Affine (Outputs Affine))
/-- The plan of each task. -/
def Task.plan : Plan := match t with
  | .batch _ _ ⟨K, _, _, _⟩ => ⟨62716 * K, 3981 * K, 6130 * K + 2816 + t.macCount.1, 5632 * K + t.macCount.2, 72329 * K,
      5632 * K + 2816, fun e live => batchProgram t.row (cell true) e K live⟩
  | _ => ⟨30984, 6151, 13171, 2741, 44305, 5665, fun e _ => keygenProgram t.row (cell true) e⟩
variable (P : Plan)
/-- The number of pieces in the first fold of the check: the power of 2 that makes the two folds shortest. -/
def Plan.k1 : ℕ := 2 ^ (((List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j)).getD 0)
/-- The length of the vectors after the first fold. -/
def Plan.k2 : ℕ := ceilDiv P.products P.k1

/-- The parties that get points of the plain (false) or kept (true) deal. -/
def Task.dealtTo (b : Bool) : List (Party G) := if b then (if t.receivers = ∅ then t.parties else t.receivers).sort (· ≤ ·) else t.dealers
/-- The degree of that deal. -/
def Task.degree (b : Bool) : ℕ := match t, b with | .reshare _ _ ρ, true => G.f ρ | _, _ => t.f
/-- The number of values of that deal, mod P and mod q. -/
def Plan.count : Bool → ℕ × ℕ := match t with
  | .reshare .. => fun b => if b then (5976, 2736) else (0, 0)
  | _ => fun b => if b then (P.kept + 8, P.keptModQ + 16) else (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16)
/-- The number of uniform sharings extracted from one dealing of each dealer. -/
def Task.width : ℕ := t.dealers.length - t.f
/-- The parties whose points of dealer i's polynomials come from pairwise streams. -/
def Task.seeded (b : Bool) (i : Party G) : List (Party G) :=
  ((if i ∈ t.dealtTo b then t.dealers else t.dealtTo b).rotate (t.dealers.idxOf i + 1)).take (t.degree b + 1)
/-- Party j gets its point of dealer i's polynomials in a message. -/
def Task.Unseeded (b : Bool) (i j : Party G) : Prop := i ∈ t.dealers ∧ j ∈ t.dealtTo b ∧ j ≠ i ∧ j ∉ t.seeded b i
/-- The uses of pairwise streams: points and pads of the two deals, pads of the opening in a numbered round, pads of the
rounding, and pads after the commit point. -/
inductive Use | point (b : Bool) | deal (b : Bool) | opening (n : Fin 32) | rounding | online deriving DecidableEq, Fintype
/-- The streams of an ordered pair of parties. -/
abbrev PairStreams := Use → Fin (2 ^ 21) → Twin
/-- What party i holds before the commit point: its streams with each other party in both orders, what the coordinator
passed on to it, and its dither for each candidate. -/
structure PartyState (G : Setup) where (streams : Party G → PairStreams × PairStreams) (received : Bool → Party G → Vals) (dither : ℕ → Pair)
variable (i : Party G) (o : PartyState G) (b : Bool)
/-- Dealer i's polynomials, one for each dealing, at the point x. -/
def PartyState.curve (x : ℕ) : Vals := MoulinMajority.through G.point (t.seeded b i).toFinset (fun j => nth ((o.streams j).1 (.point b))) x
/-- What dealer i sends to party j: its points under a pad. -/
def Plan.entry (j : Party G) : Vals := if t.Unseeded b i j then
  cut (ceilDiv (P.count t b).1 t.width, ceilDiv (P.count t b).2 t.width) (o.curve t i b (G.point j) + nth ((o.streams j).1 (.deal b))) else 0
/-- The extraction: output number n is the sum over dealers j of (point of j) ^ (n mod width) times j's value in dealing n
/ width. -/
def Plan.outputs (s : List (Party G)) (got : Party G → Vals) : Vals :=
  cut (P.count t b) fun n => ∑ j ∈ s.toFinset, (G.point j : Twin) ^ (n % t.width) * got j (n / t.width)
/-- Party i's points of the dealt values. -/
def Plan.points : Vals := if i ∈ t.dealtTo b then P.outputs t b t.dealers fun j =>
    if j = i then o.curve t i b (G.point i)
    else if t.Unseeded b j i then o.received b j - nth ((o.streams j).2 (.deal b)) else nth ((o.streams j).2 (.point b))
  else 0
/-- Party i's point of a shared value. -/
def Plan.eval (x : Affine) : Fp := x fun b n => (P.points t i o b n).1
/-- Party i's pad over the parties s. The pads of all parties of s sum to 0 if both ends of each pair hold the same streams. -/
def padOver (s : Finset (Party G)) (keys : Party G → PairStreams × PairStreams) (u : Use) : Vals :=
  if i ∈ s then ∑ j ∈ s.erase i, if i < j then nth ((keys j).1 u) else -nth ((keys j).2 u) else 0
/-- A dealer's message in an opening: its Lagrange weight times the first n values of x, plus the pad of this round. -/
def PartyState.padded (roundNo n : ℕ) (x : ℕ → Fp) : Vals := let D := t.dealers.toFinset
  cut (n, 0) (weightIn D i • ofP x + padOver i D o.streams (.opening (.ofNat 32 roundNo)))

end MoulinHelped.Adaptive
