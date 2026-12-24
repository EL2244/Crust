import AllLive.Statement.Reductions
import AllLive.Statement.Rows
/-! # The all-live signer: unforgeability when all parties sign

All `N` parties sign, a dealer makes the key, and the adversary holds the coordinator, the network and fewer than `T`
parties, fixed ahead. `Claim` is Theorem 1 of proofs/all-live.md: no signature is made on a message unless all honest parties bound
one session on it, up to the advantages of written reductions against IND-CPA of the KEM, MLWE and SelfTargetMSIS. The
last is the instance of ML-DSA-65 in the form with two calls, and `Statement/Published` holds the step to the published
form. With stock pieces the MLWE instance is ML-DSA-65's too: `StockInstance` unfolds the term, and `PiecesSplit` is the step.

To read: `Functions`, `Protocol` and `Game` give the model, and `Rows` the parameters. `Rule`, `Simulator` and `Reductions` give the
right side of the bound. Lemma 3 of the proof is `SharpSum` in `Rule`, and the other lemmas stand below. Further claims
have files of their own: `Numbers` (one row with no premise on the table), `Published`, `KeyOnly`, `Adaptive`, and `Quantum` with
`Solvers`.

What the model takes as given or leaves out:
* Each label of cSHAKE256, ExpandA, ExpandS and the hash of FIPS 204 are independent random oracles on typed inputs, and
  calls are classical in this file. The proof in proofs/all-live.md has one oracle for SHAKE256, which ExpandS and ML-KEM call too. Here ExpandS is
  apart and gives a uniform key, ExpandA gives a uniform matrix, and the KEM is any fixed set of functions. No term pays
  for this split or for the caps on these loops. Encodings, constant time and faults are outside.
* Fresh bytes are uniform and unseen, no state is copied, each step runs whole, and one key is dealt. Each honest key
  reaches the dealer unchanged, and every honest party gets the dealer's record, so the tag of a parcel does no work here.
* The game judges ML-DSA.Verify on a context and a message of whole bytes. Forgeries for HashML-DSA, or on other inputs
  of the internal verifier, are not judged.
* The game refuses a Reveal beyond `qs` sessions of a party, signed or not. The protocol keeps no such count, so the caller
  must, and the bound grows fast beyond `2^64` sessions.
* `Qh` is an upper count: the adversary's calls and `work` calls for each of its requests, refused ones too. The cap on
  Commits is at most the number of requests, and the cap on sessions is at least 1.
* The conditions of `Figures` on the table are premises. All rows meet them, by coarse bounds on the tails that make the
  bound void. A bound under 1 needs the sizes of `Ξ`, `f_F` and `π`, which `Numbers` gives at one row alone. `Row.Ok` admits
  rows whose MLWE instance is easy.
* Running time is not modelled. The reductions draw exact Gaussians and coins of real bias, and `Cheap` counts their calls
  alone. They do the honest parties' work for all sessions, which an attack on the lattice problems must dwarf.
* The heads of messages, the tag on the record and the hash of the dealer's bytes, which specs/all-live.md adds, are not in the model.
* The strong form, false records, key generation by MPC, progress and correctness are not treated. -/
noncomputable section
namespace AllLive
open Classical Common Finset Real
open scoped ENNReal
open Rime.Lemmas.Sampler (ladder)

/-- What the proof reads of a row beside its table: at least two hidden pieces, cells of 10 or 11 bits, variances that
the sampler serves (its bound holds in this whole range), and pieces that fit four bits. -/
structure Row.Ok (r : Row) : Prop where
  size : 1 ≤ r.T ∧ r.T < r.N
  attempts : 1 ≤ r.K
  bits : r.bits = 10 ∨ r.bits = 11
  cells : 0 < r.m ∧ 0 < r.bnd
  width : V₀ < r.V ∧ 32 * r.V ≤ 496 * 4 ^ 12
  sampler : 2289 + 20 * (ladder (32 * r.V) 1).sum + 24 * (ladder r.V 1).sum ≤ 5440
  packs : r.weights.sum / 2 ≤ 7
/-- A bound on the calls of oracles that honest code makes for one request. -/
def Row.work (r : Row) : ℕ := 2 * (r.N + 10) * (r.K + r.N + 40)

/-! ## The bound -/
section Terms
variable (G : Setting) (S : Finset G.Party) (A : Adversary G) (Qh : ℕ) {α : ℝ} (F : Figures G.r #G.Cᶜ α)
/-- The attempts of the sessions that one party binds. -/
def Setting.qa : ℝ := G.qs * G.r.K
/-- Games 1 and 2: collisions, the parcels, and calls at secret inputs. -/
def ε₀ : ℝ := let g : ℝ := #G.Cᶜ
  G.qc ^ 2 / 2 ^ 385 + 7 * Qh ^ 2 / 2 ^ 513 + g * Qh / 2 ^ 256 + ∑ j ∈ G.Cᶜ, (advCpa A j + G.κ.fails) +
    (g ^ 2 + 3 * g) / 2 * Qh / 2 ^ 256 + (G.qc + 33 * G.r.N) * Qh / 2 ^ 512
/-- Game 4: the matrix does not smooth, or the table of SampleInBall is not balanced. -/
def εA : ℝ := 1 / 2 ^ 219 + 1 / 2 ^ 540
/-- Game 5: a call at a seed that was not sent yet. -/
def ε₁ : ℝ := G.qc * Qh / 2 ^ 384
/-- Game 6: the samplers of nonces, pads and masks, at the order `2^14`. -/
def Λs : ℝ := G.r.N * G.qa * (2819 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 91) +
  2 * G.qs * G.r.N ^ 2 * 1280 * 2 ^ (-105.1 : ℝ)
/-- Game 8: a challenge input is old. -/
def ε₂ : ℝ := G.qa * es * (Qh + 8 * G.qa) / 2 ^ 6095
/-- Game 9: two releases for each session, and the accept bits. -/
def Λ : ℝ := 2 * G.qs * F.release + #G.Cᶜ * G.qa * F.bit
/-- Game 10: the loop of trials runs out. -/
def ε₃ : ℝ := G.qa / 2 ^ 350
/-- The sum under the inner power is not negative, since it bounds a chance. -/
def εcore : ℝ := ε₂ G Qh +
  exp (Λ G F / α) * (es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + advKey S A + advTarget S A)) ^ (1 - 1 / α)
/-- The bound of Theorem 1. -/
def bound : ℝ := ε₀ G A Qh + (εA + ε₁ G Qh + exp (Λs G) * εcore G S A Qh F ^ (1 - 1 / 2 ^ 14 : ℝ)) / G.r.π ^ G.r.h
end Terms

/-- The adversary makes at most `q` calls of oracles and `M` requests. -/
def Counted {G : Setting} (A : Adversary G) (q M : ℕ) : Prop := (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ Sends Sum.isLeft A M

/-- **Theorem 1.** For each row, KEM, corrupt set of fewer than `T` parties, set `S` of `h` honest parties and order `α ≥ 2`. -/
def Claim : Prop := ∀ (G : Setting) (S : Finset G.Party) (α : ℝ) (F : Figures G.r #G.Cᶜ α) (A : Adversary G) (q M Qh : ℕ),
  G.r.Ok → #G.C < G.r.T → Disjoint S G.C → #S = G.r.h → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs →
  Counted A q M → G.qc ≤ M → q + G.r.work * (M + 2) ≤ Qh → (game G).chance A ≤ bound G S A Qh F
/-- With stock pieces the term for MLWE is an advantage against the instance of ML-DSA-65. -/
def StockInstance : Prop := ∀ (G : Setting) (S : Finset G.Party) (A : Adversary G), G.r.kind = .stock →
  advKey S A = World.rom.mlwe65 fun a b => (Inner.toKey G.C G.qs S).run ((outer G).run A) (a, b)
/-- The pieces of `h` parties sum to a secret of the MLWE instance plus an independent part that the reduction draws. -/
def PiecesSplit : Prop := ∀ (r : Row) (S : Finset r.Party), r.Ok → #S = r.h →
  (each r.N fun i => r.pieceLaw i).map (fun x => ∑ i ∈ S, x i) = conv r.secretLaw (r.spareLaw S)
/-- The cost of the reductions in calls. The two lattice reductions call the hash no more often than the adversary and
honest code do, beside nine calls for each of at most 2,701 trials an attempt. The layers answer a call of the adversary
by one call below or by two reads of their own tables at most, and a request by at most `work` such reads. A read of
pads by a digest gives the pads of all `K` attempts, and a trial costs about as many steps as one attempt of a signer. -/
def Cheap : Prop := ∀ (G : Setting) (S : Finset G.Party) (A : Adversary G) (q M : ℕ), Counted A q M → #G.C < G.r.N →
  let own := G.r.work * (M + 2); let n := q + own + 9 * 2701 * (G.qs * G.r.K)
  (∀ i, Law.Calls (fun _ => true) ((Inner.toKey G.C G.qs S).run ((outer G).run A) i) n ∧
    Law.Calls (fun _ => true) ((Inner.toTarget G.C G.qs S).run ((outer G).run A) i) n) ∧
  ((outer G).Profile Sum.isLeft Inner.Call.isOra (max · 2) ∧ (outer G).Own Sum.isLeft (onSide fun _ => true) A own) ∧
  ∀ j : G.Party, (toCpa j).Profile Sum.isLeft (fun _ => false) (fun _ => 1) ∧ (toCpa j).Own Sum.isLeft (onSide fun _ => true) A own

/-! ## The lemmas -/
/-- **Lemma 1.** A piece that passes has a short shift under each challenge that passes the filter. -/
def ShortShift : Prop := ∀ (r : Row) x o, r.Passes x → Filter (sampleInBall o) →
  10 ^ 8 * wt (shift (sampleInBall o) x) (shift (sampleInBall o) x) ≤ 32 * r.bnd ^ 2 * (r.V - V₀)
/-- The deviation of a pad. -/
def ς : ℝ := √(2 ^ 31 + 2 ^ 59 + 2 ^ 87)
/-- **Lemma 2 (a).** On a uniform coin, Accept returns 1 with the chance `W` at the score that the pad completes. -/
def RuleOnIntegers : Prop := ∀ (r : Row) x y c (g : Fin 3 → ℤ), 0 < r.m → 0 < r.bnd → 0 < r.V →
  let v := shift c x; let Z : ℝ := 32 * r.V; let pad : ℤ := g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2
  wt v v / Z ≤ r.B ^ 2 → (unif _).map (r.accept x y c g) true =
    .ofReal (r.W ((wt y v / Z + √(r.B ^ 2 - wt v v / Z) * pad / ς) / r.B))
/-- **Lemma 2 (b).** A pad from three exact Gaussians has at most `1 + 2^-91` times the masses of a rounded normal. -/
def PadNear : Prop := ∀ x : ℤ, (each 3 fun _ => gauss √(2 ^ 31)).map (fun g => g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2) x ≤
  .ofReal (1 + 1 / 2 ^ 91) * MomentMatching.γ1 {ξ | round (ς * ξ) = x}
/-- **Lemma 4**, at a uniform image: a given string is one of the eight candidates with chance at most `2^-6096`. There are at
most `4096 · 3073^3` choices of the offset and the three moves. -/
def InputMass : Prop := ∀ (r : Row) A off y, r.bits = 10 ∨ r.bits = 11 →
  (unif (Vec 6 Fq)).toOuterMeasure {w | ∃ j, (Inner.cellsAt (r := r) A off w).w1 j = y} ≤ 1 / 2 ^ 6096
/-- **Lemma 5**, first part. A uniform challenge passes the filter with chance at least 0.135499. -/
def FilterRate : Prop := 0.135499 * (#Ball : ℝ) ≤ #{c ∈ Ball | Filter c}
end AllLive
