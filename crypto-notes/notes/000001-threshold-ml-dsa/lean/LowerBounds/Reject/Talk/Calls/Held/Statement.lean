import LowerBounds.Reject.Talk.Calls.Statement
/-! # Calls that hold key parts or pieces

In `LowerBounds.Reject.Talk.Calls` a call only helps the test. Here a call may also hold a key part and a nonce piece of its
own, its *term*. The graph of calls is fixed. A coalition knows the term of each call among its own members. A pass
shows the whole response, so all parties but `j` together see `y + c u`, where `u` and `y` are the sums of the key parts
and pieces of `j` and of the calls that have `j` as a party. The condition on wide key parts and the key-free proof are
read with these sums, for each of the `T` parties. A party or a call may hold no term, if each party's sum of pieces has
positive variance on each polynomial. A party whose sum holds no key part makes the bound empty.

* `LowerBound`: each set `I` of parties with no edge inside obeys `Talk.LowerBound` with `|I|` in place of `T`, which is the
  form of `FixedGraphSize` for any split. With `J` challenges for one nonce the bound grows by the factor `J`.
* `AttemptsMldsa65`: so with one challenge and an opened commitment, at the reference widths or narrower, for hard sums of
  key parts and an error of `2^-64` for each accepted response, a set of size 9, 10, 13 or 17 gives 66, 137, 1,500 or
  60,000 attempts.
* `Fits`: the formula `fit` gives the distribution of the terms given their sums.

The reason: the sums of two members of `I` share no term, so they are independent and their fractions of the variance add
up to at most 1. Each term is a fixed multiple of its sum plus a rest that is independent of the sum. So `j` holds its
sums as its state and the rests as coins, and it runs its calls.

**The model.** The protocol is one of `LowerBounds.Reject.Talk.Calls`, in which the coins of a call begin with its term. So
`pass`, `Passes`, `Party` and `tapes` are those of that file, while `Ok`, `chance`, `KeyFree` and `NoEdge` are new. The
calls are finitely many. On a fixed graph this loses nothing, since calls with the same parties act as one (step 5 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`).
The sets of parties are named ahead and hold all who take part in some run. The log leaves out the step that opens the
response, so the naming is partly the reader's step: a call must name each party `j` such that the
parties other than `j` do not know its term. A helper that hides part of the
nonce from every coalition thus has all parties, and then no two parties are apart. A call's key part counts whole in
the sum of each of its parties, so a part that a call deals to one party must be booked as that party's own term (the same step).

**How far the bounds reach.** Computed at the reference numbers, sets of size 1, 2, 5 and 8 give 1.16, 1.5, 5.6 and 33
attempts. So the counts of `LowerBounds.Reject.Talk.Calls` on equal pieces and on complete graphs do not carry over, and one
call among all that holds key and nonce passes at least four times in five (`Witness/Groups.lean`; the model has no
verifier). At 17 parties eight pairs
leave a set of 9, and seven pairs a set of 10. The factor `J` empties the four counts from `J = 67`, 139, 1,529 and
about 60,000. Wider nonces lower them, to about 49, 97, 900 and 27,000 at a first width of 150,000, and an error of
`2^-63` lowers 137 to 130.

**What lies outside.** Calls that the transcript chooses have no bound here. The data and the challenges are
independent of all terms and coins, and the simulation does not read the public key. The log leaves out the commitments
and their openings, those of the calls' pieces too. No message, call or verdict reads an opening that is not its own or
the public key, except through the challenge. Hashes enter as ideal boxes, and the random oracle and computational
proofs are not covered. Values in the log come from a countable set, in a public order of turns. Terms are real,
Gaussian and independent, exactly `T` parties sign and follow the protocol, all but one are in the coalition, the split
of the variance is fixed, and the widths and the hardness of the sums are premises. The claims bound one attempt on
fresh terms. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount)
open scoped ENNReal

/-- A protocol whose calls hold terms. The fields `share` and `spread` give the parties' own terms. -/
structure Held (T R n J : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]
    extends Calls T R n J D Ω Msg C (State R n × Γ) where
  /-- Call `c`'s share of the nonce's variance on polynomial `r`. -/
  callShare : C → Fin R → ℝ
  /-- The deviation of call `c`'s key part on polynomial `r`. -/
  callSpread : C → Fin R → ℝ
  /-- The parties of call `c`. -/
  parties : C → Finset (Fin T)

namespace Held
variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  (P : Held T R n J D Ω Msg C Γ)

/-- The variance of a key part, for party `j` itself (`none`) or for a call. -/
def keyVar (j : Fin T) (e : Option C) (r : Fin R) : ℝ := (e.elim (P.spread j) P.callSpread r) ^ 2

/-- The variance of a piece, for party `j` itself (`none`) or for a call. -/
def pieceVar (j : Fin T) (e : Option C) (r : Fin R) : ℝ := e.elim (P.share j) P.callShare r * P.width r ^ 2

/-- A key part and a piece with independent centred Gaussian coefficients of the variances `a` and `b`. -/
def gaussState (a b : Fin R → ℝ) : Measure (State R n) :=
  (Measure.pi fun rk => gaussianReal 0 (a rk.1).toNNReal).prod (Measure.pi fun rk => gaussianReal 0 (b rk.1).toNNReal)

/-- Independent terms of all calls. -/
def terms : Measure (C → State R n) :=
  Measure.pi fun c => gaussState (fun r => P.callSpread c r ^ 2) fun r => P.callShare c r * P.width r ^ 2

/-- Independent terms of party `j` and of all calls. -/
def fresh (j : Fin T) : Measure (Option C → State R n) := Measure.pi fun e => gaussState (P.keyVar j e) (P.pieceVar j e)

/-- The terms in `j`'s sums: its own and those of the calls that have `j` as a party. -/
def reach (j : Fin T) : Finset (Option C) := {e | ∀ c ∈ e, j ∈ P.parties c}

/-- The setting in which each party's state is its pair of sums. -/
def sums : Setting T R n J D Ω :=
  { P.toSetting with
    share := fun j r => ∑ e ∈ P.reach j, e.elim (P.share j) P.callShare r
    spread := fun j r => √(∑ e ∈ P.reach j, P.keyVar j e r) }

/-- The terms given that `j`'s sums are `s`: shift the fresh terms `f` in `j`'s reach, each in proportion to its variance,
so that they add up to `s`. -/
def fit (j : Fin T) (s : State R n) (f : Option C → State R n) (e : Option C) : State R n :=
  if ∀ c ∈ e, j ∈ P.parties c then
    (fun rk => (f e).1 rk + P.keyVar j e rk.1 / (∑ a ∈ P.reach j, P.keyVar j a rk.1) * (s.1 rk - ∑ a ∈ P.reach j, (f a).1 rk),
     fun rk => (f e).2 rk + P.pieceVar j e rk.1 / (∑ a ∈ P.reach j, P.pieceVar j a rk.1) *
       (s.2 rk - ∑ a ∈ P.reach j, (f a).2 rk))
  else f e

/-- The protocol is sound, the coins of each call are its term and then other coins, and its parties are among those
named. -/
def Ok : Prop :=
  P.toCalls.Ok ∧ (∃ ν : C → Measure Γ, ∀ c, IsProbabilityMeasure (ν c) ∧
    P.tape c = (gaussState (fun r => P.callSpread c r ^ 2) fun r => P.callShare c r * P.width r ^ 2).prod (ν c)) ∧
    ∀ c i, P.Party c i → i ∈ P.parties c

/-- The fractions of the variance sum to at most 1 over all parties and calls, and those of each sum are positive. -/
def PiecesOk : Prop :=
  (∀ r, 0 < P.width r) ∧ (∀ j r, 0 ≤ P.share j r) ∧ (∀ c r, 0 ≤ P.callShare c r) ∧
    (∀ r, ∑ j, P.share j r + ∑ c, P.callShare c r ≤ 1) ∧ ∀ j r, 0 < P.sums.share j r

/-- The chance of a pass in which the parties other than `j` see `v`, when `j`'s sums are `s`, the others hold `x` and each
call without `j` holds the term `t c`. It is taken over the terms in `j`'s reach, `j`'s coins and the other coins of all
calls. -/
def chance (j : Fin T) (d : D) (x : Fin T → Hold R n Ω) (t : C → State R n) (v : Log T Msg) (k : Fin J)
    (s : State R n) : ℝ≥0∞ :=
  ((P.fresh j).prod (P.coins j)).prod P.tapes {p | ∃ l, P.Passes d (update x j (P.fit j s p.1.1 none, p.1.2))
    (fun c => (if j ∈ P.parties c then P.fit j s p.1.1 (some c) else t c, (p.2 c).2)) l k ∧ see {j}ᶜ l = v}

/-- For each party `j` in turn, a simulation of the view and of the response on `j`'s sums errs by at most `ε` times the
chance of a pass. It reads the data, what the other parties hold and the terms of the calls without `j`. The entry
`x j` and the entries of `t` for calls with `j` are separate draws, which give it coins and nothing more. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ j, ∃ G : Log T Msg → Fin J → (D × (C → State R n)) × (Fin T → Hold R n Ω) × Vec R n → ℝ, (∀ v k, Measurable (G v k)) ∧
    ∫⁻ d, ∫⁻ t, ∫⁻ x, ∫⁻ u, ∑' v, ∑ k, ∫⁻ z,
      ENNReal.ofReal (hell (P.sums.density j (P.chal d k) (P.chance j d x t v k) u z) (G v k ((d, t), x, z)))
        ∂volume ∂P.sums.gauss.keyDist j ∂P.play ∂P.terms ∂P.data ≤ ENNReal.ofReal ε * P.pass

/-- No call has two members of `I` among its parties. -/
def NoEdge (I : Finset (Fin T)) : Prop := ∀ c, ∀ i ∈ I, ∀ j ∈ I, i ∈ P.parties c → j ∈ P.parties c → i = j

/-- ML-DSA-65's setting, as in `Talk.Mldsa65`, with hard sums of key parts. -/
def Mldsa65 (P : Held T 11 256 J D Ω Msg C Γ) : Prop :=
  P.PiecesOk ∧ P.width = Gauss.width65 ∧ (∀ d k, ∃ c, IsChallenge c ∧ P.chal d k = Gauss.negacyclic c) ∧
    Gauss.HardKeys P.sums.gauss

/-- **The terms given their sums.** Draw `j`'s sums and fresh terms. The fitted terms then have the distribution of
fresh terms, and they add up to the sums, so `fit j s` draws the terms given that the sums are `s`. -/
def Fits : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
    (P : Held T R n J D Ω Msg C Γ) (j : Fin T), P.PiecesOk →
    MeasurePreserving (fun p => P.fit j p.1 p.2) ((P.sums.gauss.stateDist j).prod (P.fresh j)) (P.fresh j) ∧
      ∀ᵐ p ∂(P.sums.gauss.stateDist j).prod (P.fresh j), ∑ e ∈ P.reach j, P.fit j p.1 p.2 e = p.1

/-- **Calls that hold terms, on a fixed graph.** If `I` has no edge inside and `|I| x < 1`, then with `J` challenges for
one nonce an attempt passes with chance at most `J (e^(-κ) / (1 - x))^|I| / (1 - |I| x)`, for `κ ≤ 2` up to
`level K · √(discount · |I|) · b₀`. -/
def LowerBound : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg]
    [Fintype C] (P : Held T R n J D Ω Msg C Γ) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ) (I : Finset (Fin T)),
    P.Ok → P.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.sums.gauss.Wide τ w b₀ → 0 < ε → P.KeyFree ε →
    0 < K → P.NoEdge I → #I * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * #I) * b₀ →
    P.pass ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ #I / (1 - #I * gain ε K)))

/-- **ML-DSA-65's numbers**, with an opened commitment and the reference widths, for any number of parties. -/
def AttemptsMldsa65 : Prop :=
  ∀ (T : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg] [Fintype C]
    (P : Held T 11 256 1 D Ω Msg C Γ) (I : Finset (Fin T)), P.Ok → P.Mldsa65 → P.KeyFree (1 / 2 ^ 64) → P.NoEdge I →
    (9 ≤ #I → P.pass ≤ 1 / 66) ∧ (10 ≤ #I → P.pass ≤ 1 / 137) ∧ (13 ≤ #I → P.pass ≤ 1 / 1500) ∧
      (17 ≤ #I → P.pass ≤ 1 / 60000)

end Held
end LowerBounds.Reject.Talk
