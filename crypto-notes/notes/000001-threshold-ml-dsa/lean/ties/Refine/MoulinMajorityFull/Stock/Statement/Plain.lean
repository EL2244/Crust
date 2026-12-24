import Refine.MoulinMajorityFull.Stock.Statement.Verdict
import Refine.MoulinMajorityFull.Witness.Top.Spec
/-! # The bound on forgery in plain terms, its size, and witnesses

Plain writes out each term of the bound of OnCode. It holds for the whole verdict Defeated, for Forged, and for three cases
of Forged that count parties. ForgesUnbacked is the usual reading of a threshold signature: in each committee, the corrupt
parties and the parties that started a session on the message under this key are fewer than T together. No theorem ties it
to the games of Common.Threshold. The terms, premises and limits of Statement.Verdict hold, and Statement.Claim names the
translated code.

*The floor.* The bound is never below 2^-82. This number is a constant of the game on bytes, taken at its caps, so it stays
when M is small. Most of it is 5 n / 2^256, for an honest call that meets a guessed tag or a secret of 32 bytes, where
n = 2^171 is a loose count of the honest calls at these caps.

*Sizes.* Sizes gives values of the bounds, from above and from below, at stated values of Y and Z. These values are
conditions and not estimates, and no theorem says how well the solvers can do. Plain guessing already sets floors under
them. They follow the usual estimate, up to small factors, and are not proved:
- ML-DSA-65 has about 2^225 challenges. A guess of one puts Y near h / 2^225 or q d / 2^225, which is 2^-97 at 2^128 classical
  calls and 2^-65 at 2^128 quantum calls in depth 2^32. Lattice attacks lead this guess, with about 2^-57 and 2^-42 by the linear rule of security/margins.md, a
  heuristic that counts gates, so the stated values of Y lie below these estimates.
- ML-KEM encrypts 32 bytes, and the game allows 2^39 ciphertexts under one key. At the same work, which no cap here counts,
  a guess puts Z near h / 2^217 or q d / 2^217, which is 2^-89 and 2^-57. Against classical calls the lattice problem of ML-KEM-1024 leads, with about 2^-77 by the same rule, above the stated 2^-84.

So at these counts and 2^23 keys the bounds cannot fall below about 2^-74 for classical attackers and 2^-42 for quantum
ones. An assumption on the problems must cover the larger counts of the circuits of Stock.Circuits, where these floors are
about 2^-73 and 2^-38. The rows of Sizes take Y and Z some bits higher, so that they also lie above the estimate of
MoulinMajority.OnBytes.Values, which has four times the quantum rate. The values of Z take the game with many keys as the
assumption. A sum of 2^59 advantages from one key and one challenge would pass them. The values of Y are for SelfTargetMSIS with the verifier's two
calls of H, and the step to its published form would be void at these counts (Solvers.Statement). At 2^23 keys the estimates for lattice attacks put the bounds
near 2^-34 for classical attackers and 2^-19 for quantum ones.

*Witnesses.* WideMet shows that the premises on the setup hold together at two large committees, and IdleMet that an
attacker that does nothing meets the premise on the solvers there. ForgesHolds asks only for a chance above 0, so it shows
that the event can occur and excludes no program. ConsentMet shows that a valid signature can be excused, and
ConsentFires that the clause on consent makes a forgery where approvals are enough. Stock.Controls gives programs for which
the bounds fail. No witness runs the translated code to a stored share. The checked runs of ties/test/moulin-majority-full do so,
as tests. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Finset Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {P : Program G}

/-! ## The plain form -/
/-- The host of party j started a session on m among signers of committee ρ that include j, on a share of the key of r and
under an approval of m for that share that stood at the call. -/
def Backs (k : Kit G) {g : Tables} (w : World P g) (r : Saved) (m : Bytes) (ρ : ℕ) (j : Party G) : Prop :=
  ∃ s S, s.rho = r.rho ∧ s.t = r.t ∧ j ∈ S ∧ S ⊆ G.members ρ ∧ Starts k w (k.host j) s S m
/-- Verify of FIPS 204 accepts the signature under the public key of a share that a host stores. In each committee, the corrupt
parties and the parties that back the message under this key are fewer than T together. -/
def ForgesUnbacked (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop := ∃ r, Valid k g o w r ∧ ∀ ρ,
  (G.members ρ).Nonempty → #{j ∈ G.members ρ | j ∈ G.corrupt ∨ Backs k w r (formatted o.context o.message) ρ j} < G.threshold ρ
/-- The same with a count of approvals alone. In each committee that holds the key, the corrupt parties and the honest parties
whose hosts approved the context and the message, under any key and withdrawn or not, are fewer than T together. -/
def Forges (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop :=
  ∃ r, Valid k g o w r ∧ Underapproved k w r o.context o.message
/-- The case in which no host approved the context and the message. -/
def ForgesUnapproved (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop :=
  (∃ r, Valid k g o w r) ∧ ∀ h, ¬ Approved w h o.context o.message
/-- The loss to the lattice problems over R keys, where Y bounds MLWE and SelfTargetMSIS together for one key. -/
def latticeTerm (R Y : ℝ) : ℝ :=
  1.001 * R * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
/-- The price of classical calls of the oracles: h by the attacker, and at most 2^40 (M + 2) by the relay. -/
def classicalTerm (h M : ℝ) : ℝ := (h + 2 ^ 40 * (M + 2)) / 2 ^ 254
/-- The price of q calls in superposition, in depth d. -/
def quantumTerm (q d : ℝ) : ℝ := 2.001 * √(d * q / 2 ^ 254)
/-- The bound. Z is the advantage against ML-KEM with up to 2^20 keys and 2^39 ciphertexts. The numbers 2^-160 and 2^-82 are the terms
of the game on bytes that its caps fix. The number 2^-92 pays for the stops, for equal host keys and for a long
SampleInBall. -/
def plainBound (q d h M R Y Z : ℝ) : ℝ :=
  (quantumTerm q d + 1 / 2 ^ 160 + √(Z + classicalTerm h M + 1 / 2 ^ 82 + latticeTerm R Y)) ^ 2 + 1 / 2 ^ 92
/-- The chance that a call of the program panics, does not return or changes a file of its disk, or that the attacker wins,
is at most plainBound. It adds one premise: two uniform seeds give one host key with chance at most 2^-200. -/
def PlainFor (win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop) (N : ℕ)
    (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    OnBytes.Caps k (sent M) → Reach k M → keyClash k ≤ 1 / 2 ^ 200 → ∀ r Y Z,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M → Solved k N (reading A.shadow) Y Z →
    chance k N (P G) r (win k) A.shadow ≤ plainBound q d h M G.maxKeys Y Z) ∧
  ∀ (A : Attacker G (Forgery G)) (h : ℕ), (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    Solved k N (reading A) Y Z → chance k N (P G) r (win k) A ≤ plainBound 0 0 h M G.maxKeys Y Z
/-- The plain bound holds for Defeated, the whole verdict of OnCode, which also ties reports to stored shares. So it holds for
Forged, and for three cases of it that count parties. -/
structure Plain (N : ℕ) (P : (G : Setup) → Program G) : Prop where
  defeated : PlainFor Defeated N P
  forged : PlainFor Forged N P
  unbacked : PlainFor ForgesUnbacked N P
  underapproved : PlainFor Forges N P
  unapproved : PlainFor ForgesUnapproved N P

/-! ## Sizes -/
/-- Both bounds of OnCode and plainBound are at most x, for up to Q quantum calls in depth up to 2^32, up to H classical calls,
up to R keys, all Y up to y and all Z up to z. At Q = 0 this reads classical attackers. It holds at each M that the premises
allow. The right sides of CombinedOnCode lack the term longBall, so they are no larger. -/
def Below (Q H R : ℕ) (y z x : ℝ) : Prop := ∀ (G : Setup) (k : Kit G) (M q d h : ℕ) (Y Z : ℝ), OnBytes.Caps k (sent M) →
  Reach k M → keyClash k ≤ 1 / 2 ^ 200 → q ≤ Q → d ≤ 2 ^ 32 → h ≤ H → G.maxKeys ≤ R → 0 ≤ Y → Y ≤ y → Z ≤ z →
  bound k (Mix.mixed q d h) q d h M Y Z ≤ x ∧ bound k (Gains.counted h) 0 0 h M Y Z ≤ x ∧ plainBound q d h M G.maxKeys Y Z ≤ x
/-- The size of the bounds at R keys. The game's bound, which each of them holds as a term, is never below 2^-82 + Z + R Y, so
it says nothing once Y reaches 1 / R. Up to 2^128 calls of each kind they are at most 1.07 (2^-82 + z + 1.6 R y), where z
bounds Z and y is a power of 2 from 2^-128 to 1 that bounds Y. The five rows are values at stated Y and Z, for 2^23 keys
or for one. -/
structure Sizes : Prop where
  floor : ∀ q d h R Y Z : ℝ, 0 ≤ h → 0 ≤ R → 0 ≤ Y → Y ≤ 1 → 0 ≤ Z → 1 / 2 ^ 82 + Z + R * Y ≤ OnBytes.bound q d h R 0 Y Z
  ceiling : ∀ i ≤ 128, ∀ (R : ℕ) (z : ℝ), 0 ≤ z → Below (2 ^ 128) (2 ^ 128) R (1 / 2 ^ i) z (1.07 * (1 / 2 ^ 82 + z + 1.6 * R / 2 ^ i))
  calls64 : Below (2 ^ 64) (2 ^ 64) (2 ^ 23) (1 / 2 ^ 116) (1 / 2 ^ 96) (1.002 / 2 ^ 82)
  classical128 : Below 0 (2 ^ 128) (2 ^ 23) (1 / 2 ^ 92) (1 / 2 ^ 84) (1 / 2 ^ 68)
  classicalOneKey : Below 0 (2 ^ 128) 1 (1 / 2 ^ 92) (1 / 2 ^ 84) (1.26 / 2 ^ 82)
  quantum128 : Below (2 ^ 128) (2 ^ 128) (2 ^ 23) (1 / 2 ^ 56) (1 / 2 ^ 48) (1 / 2 ^ 32)
  quantumOneKey : Below (2 ^ 128) (2 ^ 128) 1 (1 / 2 ^ 56) (1 / 2 ^ 48) (1.01 / 2 ^ 48)

/-! ## Witnesses -/
/-- Two committees of 100 parties with threshold 67. The first 33 parties of each are corrupt. The caps on runs, keys,
batches and attempts are the largest that the game allows, and 2^20 resharings are a choice. -/
def wide : Setup := ⟨200, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 20, 2 ^ 60, {j | j.val % 100 < 33}, fun j => j.val / 100,
  fun j => j.val % 100 + 1, fun _ => 67, fun _ => .c32⟩
/-- Each party is its own host, under the stand-in for ML-KEM, which has its lengths and no security, with 2^39
ciphertexts. -/
def wideKit : Kit wide := ⟨TopWitness.kem2, id, 2 ^ 39⟩
/-- The premises on the setup hold together at 2^52 - 1 messages, with room for 2^128 calls of the oracles. -/
def WideMet : Prop :=
  (∀ ρ < 2, #(wide.members ρ) = 100 ∧ wide.threshold ρ = 67 ∧ #(wide.members ρ ∩ wide.corrupt) = 33) ∧ wideKit.Ok ∧
  wideKit.Takes ∧ OnBytes.Caps wideKit (sent (2 ^ 52 - 1)) ∧ Reach wideKit (2 ^ 52 - 1) ∧ keyClash wideKit ≤ 1 / 2 ^ 256 ∧
  2 ^ 128 + own (2 ^ 52 - 1) ≤ 2 ^ 180
/-- The attacker that makes no call and names o. -/
def idle (o : Forgery G) : Attacker G (Forgery G) := fun _ => pure o
/-- The premises of OnCode on the attacker hold together with Y = Z = 0, for the attacker that makes no call, and the bound
is then below 1. This shows only that small values can meet the premise on the solvers. -/
def IdleMet : Prop := ∀ (N : ℕ) (o : Forgery wide), (∀ i, Law.Calls Move.isOra (idle o i) 0) ∧ Sends Move.isOra (idle o) (2 ^ 40) ∧
  OnBytes.Caps wideKit (sent (2 ^ 40)) ∧ Reach wideKit (2 ^ 40) ∧ Solved wideKit N (reading (idle o)) 0 0 ∧
  bound wideKit (Gains.counted 0) 0 0 0 (2 ^ 40) 0 0 ≤ 1.002 / 2 ^ 82
/-- Some program loses by a forgery on a message that no host approved, with no call that fails, at a chance above 0.
The attacker makes one oracle call and three other moves, on the kit of Witness.Top.Spec. -/
def ForgesHolds : Prop := ∃ (P : Program TopWitness.big) (A : Attacker TopWitness.big (Forgery TopWitness.big)),
  (∀ i, Law.Calls Move.isOra (A i) 1) ∧ Sends Move.isOra A 3 ∧ ∀ r, 0 < upper fun d =>
    (play TopWitness.kitB 1 P (Tables.of TopWitness.kitB r d) A).toOuterMeasure
      {e | ¬ e.2.broke ∧ ForgesUnapproved TopWitness.kitB _ e.1 e.2}
/-- The exception of Forged can be met. At a world written by hand, on the same kit, a signature is valid under a stored share,
a set of signers consented, and the approvals are not too few. No play is shown to reach this world. -/
def ConsentMet : Prop := ∃ (P : Program TopWitness.big) (g : Tables) (w : World P g) (o : Forgery TopWitness.big) (r : Saved),
  Valid TopWitness.kitB g o w r ∧ Consented TopWitness.kitB w r (formatted o.context o.message) ∧
  ¬ Underapproved TopWitness.kitB w r o.context o.message
/-- Two committees of three parties with threshold 3. The first party of each is corrupt. -/
def twin : Setup := ⟨6, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 20, 2 ^ 60, {0, 3}, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3,
  fun _ => .c32⟩
/-- Two hosts serve the honest parties of both committees, under the stand-in for ML-KEM. -/
def twinKit : Kit twin := ⟨TopWitness.kem2, (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6), 2 ^ 20⟩
/-- The signature is valid under the stored share r and is a forgery, though the approvals are not too few. -/
def ApprovedForgery (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) (r : Saved) : Prop :=
  Valid k g o w r ∧ Forged k g o w ∧ ¬ Forges k g o w
open TopWitness (big kitB) in
/-- The clause on consent fires alone, at three kinds of worlds written by hand. In the first, a set of T signers consented on a
share of another key, which may differ in ρ alone or in t alone. In the second, they would have consented but for a withdrawal.
In the third, each party of a set of T - 1 signers started its session under a standing approval. No play is shown to reach these
worlds. -/
structure ConsentFires : Prop where
  otherKey : twinKit.Ok ∧ ∀ rho t, (rho, t) ≠ (0, 0) → ∃ (P : Program twin) (g : Tables) (w : World P g) (o : Forgery twin)
    (r r' : Saved), (r.rho, r.t) = (0, 0) ∧ (r'.rho, r'.t) = (rho, t) ∧ ApprovedForgery twinKit g o w r ∧
      Consented twinKit w r' (formatted o.context o.message)
  withdrawn : ∃ (P : Program big) (g : Tables) (w : World P g) (o : Forgery big) (r : Saved), ApprovedForgery kitB g o w r ∧
    Consented kitB { w with log := w.log.filter fun e => ∀ c m, e.call ≠ .withdraw c m } r (formatted o.context o.message)
  fewer : ∃ (P : Program big) (g : Tables) (w : World P g) (o : Forgery big) (r : Saved) (S : Finset (Party big)),
    ApprovedForgery kitB g o w r ∧ S ⊆ big.members 0 ∧ #S + 1 = big.threshold 0 ∧
      ∀ j ∈ S, Starts kitB w (kitB.host j) r S (formatted o.context o.message)
end Refine.MoulinMajorityFull.Stock
