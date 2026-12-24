import Pingo.Statement.Basic
import Pingo.Coin.Statement.Rows

/-! # Pingo: masks of scores (Lemma 9 (a))

Scores are shown modulo `2¹³`. Each active signer `i` of an attempt has a mask `ρ_i` of 13 bits. Each bit is the parity of one
bit `b_U` for each set `U` of `f` signers without `i`, and these bits are separate for each attempt, signer and place. The engine
for the coins publishes `d = E + Σ ρ_i` over the active signers, a signer with the score `n` shows `o_i = n - ρ_i`, and the test
of the window reads `v = d + Σ o_j`.

* `KeptBits`: one fair bit for each place of each mask, with all other bits fixed, makes the masks uniform and independent.
* `Hides` is part (a) for one attempt whose scores are fixed apart from the masks: `d` and the shown scores of all but one
  honest member are uniform and independent of the coin and of all scores, and the last shown score is `v_H` plus known
  values. In a run the scores follow `d`, since the challenge does, so a run needs the next claim.
* `Reordered` is the form that the game uses, for many attempts side by side, which are named as the run goes, and for scores
  that are chosen after all that was shown. The game with true masks and a simulator give one distribution to every
  program. The simulator draws each `d` uniformly and shows uniform scores. At the last honest member of an attempt it draws
  the coin, only now, and completes the sum from the one integer `v_H`, the coin plus the honest scores (`Layout.closing`). Each
  request costs at most one draw.
* `FromBits` joins the two: the same holds for masks that are formed from bits, with fair bits at the kept sets.
* `Blind`: if all requests for last scores are refused, the answers read neither a coin nor a score.

**Model.** Corruption is static. The premise of the lemma is that only `d` and `o_i` read the masks of honest members, and only
`d` reads the coin. Here it is the form of the environment `Layout.real`, which is the game after Game 5 of proofs/pingo.md and not
the protocol. In the protocol the engine's wires, the halves and the carry among the entries of a proof, the bits `β` in the
folding and the tests of step 8 read the same bits. Theorem C and Games 4 and 5 take these readers away at a cost
(`Masks.Half` and the claims of `Masks.Statement.Game`). The premise also asks that no cheater holds the seed of a kept set.
Such sets exist by `Seeds.HiddenCount`, and `Masks.Parity` is the same step for bits that are all drawn.

The program stands for the adversary with all latents, so it chooses each true score itself. An index `k` stands for the name
of an attempt, from any type: the input of the hash that names the pool, a block and a number. The name fixes the active and
honest signers, and with the streams of the cheaters' seeds it fixes their masks. The coins are independent with any distributions, and a point mass gives the claim for coins that the
program knows. A member scores an attempt once (Lemma 6 (a) of that file) and after `d` is drawn, so other requests are
refused. A member that holds an attempt void sends 0, which reads no mask. It makes no request here, and then there is no
last score. -/
noncomputable section
namespace Pingo.Coin
open Common Finset Function Classical

/-- Scores as they travel: integers modulo `2¹³`. -/
abbrev Score := ZMod (2 ^ 13)

section Bits
variable {T f : ℕ}

/-- `s_{i,l}`: the sum of the bits `b_U` over the sets `U` without `i`, as an integer. -/
def bitSum (i : Fin T) (b : Sets T f → Bool) : ℕ := value (without i fun U => (b U).toNat)

/-- `β_{i,l}`, the parity of this sum. -/
def maskBit (i : Fin T) (b : Sets T f → Bool) : ℕ := bitSum i b % 2

/-- `ρ_i = Σ 2^l β_{i,l}`, from the bits of the 13 places. -/
def mask (i : Fin T) (b : Fin 13 → Sets T f → Bool) : ℕ := ∑ l : Fin 13, 2 ^ l.val * maskBit i (b l)

/-- A family of masks, each with an owner and bits `b` of its own, where the bit of one kept set at each place is drawn afresh. -/
def keptMasks {X : Type} [Fintype X] [DecidableEq X] (owner : X → Fin T) (b : X → Fin 13 → Sets T f → Bool)
    (kept : X → Fin 13 → Sets T f) : PMF (X → Score) :=
  (unif (X → Fin 13 → Bool)).map fun z x => (mask (owner x) fun l => update (b x l) (kept x l) (z x l) : Score)

/-- **One kept bit for each place makes the masks uniform and independent.** Each mask is below `2¹³`. If no kept set holds
the owner of its mask, the masks are uniform and independent modulo `2¹³`, for all values of the other bits. -/
def KeptBits : Prop := ∀ T f : ℕ, (∀ (i : Fin T) (b : Fin 13 → Sets T f → Bool), mask i b < 2 ^ 13) ∧
  ∀ (X : Type) [Fintype X] [DecidableEq X] (owner : X → Fin T) (b : X → Fin 13 → Sets T f → Bool)
    (kept : X → Fin 13 → Sets T f), (∀ x l, owner x ∉ (kept x l).1) → keptMasks owner b kept = unif (X → Score)
end Bits

section Values
variable {ι : Type}

/-- `d`, the coin under the masks of the active signers `A`. -/
def masked (E : ℤ) (A : Finset ι) (ρ : ι → Score) : Score := E + ∑ i ∈ A, ρ i

/-- `o_i`, the score `n` as its signer shows it. -/
def shown (n : ℤ) (ρ : Score) : Score := n - ρ

/-- `v`, the value that the test of the window reads. -/
def total (d : Score) (A : Finset ι) (o : ι → Score) : Score := d + ∑ j ∈ A, o j

/-- The test of the window `[v₀, v₁)`. -/
def Row.InWindow (r : Row) (v : Score) : Prop := r.v0 ≤ v.val ∧ v.val < r.v1

/-- The masks of an attempt: `ρ` at the honest members `H`, and the known values elsewhere. -/
def joined [DecidableEq ι] (H : Finset ι) (ρ known : ι → Score) : ι → Score := fun i => if i ∈ H then ρ i else known i
end Values

/-- **Lemma 9 (a), for one attempt.** Let `H ⊆ A` hold `l`, and let a hidden state `ω` of any distribution give the coin and
the scores. With uniform masks at `H`, the state, `d` and the shown scores of `H` without `l` have the distribution of the
state beside independent uniform values. For all masks, the score of `l` is `v_H - d - Σ o_i + Σ ρ_j`, over the other members
and the cheaters. -/
def Hides : Prop := ∀ (ι Ω : Type) [Fintype ι] [DecidableEq ι] (A H : Finset ι) (l : ι) (known : ι → Score) (μ : PMF Ω) (E : Ω → ℤ)
  (n : Ω → ι → ℤ), H ⊆ A → l ∈ H →
  (μ.bind fun ω => (unif (ι → Score)).map fun ρ =>
      (ω, masked (E ω) A (joined H ρ known), fun i : H.erase l => shown (n ω i) (ρ i))) =
    (μ.bind fun ω => (unif (Score × (H.erase l → Score))).map fun x => (ω, x)) ∧
  ∀ ω ρ, shown (n ω l) (ρ l) = (E ω + ∑ i ∈ H, n ω i : ℤ) - masked (E ω) A (joined H ρ known) -
    ∑ i ∈ H.erase l, shown (n ω i) (ρ i) + ∑ j ∈ A \ H, known j

/-! ## Many attempts, and scores that are chosen as the run goes -/
section Runs

/-- What is fixed for each attempt: the active signers, the honest ones among them, and the masks of the others. -/
structure Layout (K ι : Type) where
  active : K → Finset ι
  honest : K → Finset ι
  known : K → ι → Score

/-- A request: for the value `d` of an attempt, or for the shown score of a member whose true score is `n`. -/
inductive Request (K ι : Type)
  | coin (k : K)
  | score (k : K) (i : ι) (n : ℤ)

/-- For each attempt and member the shown score, once the member has scored. -/
abbrev Book (K ι : Type) := K → ι → Option Score

variable {K ι : Type} [DecidableEq K] [DecidableEq ι]

/-- The book after member `i` has shown `o` in attempt `k`. -/
def Book.noted (b : Book K ι) (k : K) (i : ι) (o : Score) : Book K ι :=
  fun k' j => if k' = k ∧ j = i then some o else b k' j

namespace Layout
variable (Y : Layout K ι)

/-- Each attempt has an honest member, and the honest members are active. -/
def Sound : Prop := ∀ k, Y.honest k ⊆ Y.active k ∧ (Y.honest k).Nonempty

/-- The masks of attempt `k`: `ρ` at the honest members, and the known values elsewhere. -/
def masks (k : K) (ρ : Y.honest k → Score) (i : ι) : Score := if h : i ∈ Y.honest k then ρ ⟨i, h⟩ else Y.known k i

/-- The member is honest in the attempt and has not scored it. -/
def Allowed (b : Book K ι) (k : K) (i : ι) : Prop := i ∈ Y.honest k ∧ b k i = none

/-- All other honest members have scored the attempt. -/
def Last (b : Book K ι) (k : K) (i : ι) : Prop := ∀ j ∈ Y.honest k, j ≠ i → b k j ≠ none

/-- The last shown score: `v_H - d - Σ o_i + Σ ρ_j`, over the other members and the cheaters. -/
def closing (d : Score) (b : Book K ι) (k : K) (i : ι) (v : ℤ) : Score :=
  v - d - ∑ j ∈ (Y.honest k).erase i, (b k j).getD 0 + ∑ j ∈ Y.active k \ Y.honest k, Y.known k j

/-- The game with true masks. At the first request for `d` it draws the coin and the honest masks of the attempt and keeps
them. It forms `d` and each `o_i` from them. -/
def real (source : (k : K) → PMF (Y.honest k → Score)) (coin : K → PMF ℤ) : Env (Request K ι) fun _ => Option Score where
  σ := (K → Option (ℤ × (ι → Score))) × Book K ι
  start := .pure (fun _ => none, fun _ _ => none)
  answer
    | .coin k, s => match s.1 k with
      | some x => .pure (some (masked x.1 (Y.active k) x.2), s)
      | none => (coin k).bind fun E => (source k).map fun ρ =>
          (some (masked E (Y.active k) (Y.masks k ρ)), update s.1 k (some (E, Y.masks k ρ)), s.2)
    | .score k i n, s => .pure <| match s.1 k with
      | some x => if Y.Allowed s.2 k i then (some (shown n (x.2 i)), s.1, s.2.noted k i (shown n (x.2 i))) else (none, s)
      | none => (none, s)

/-- The simulator. Its state holds the uniform values `d`, the sum of the true scores so far for each attempt, and the book.
The sums enter only `v_H`, which is a fresh coin plus `n_H`. -/
def simulated (coin : K → PMF ℤ) : Env (Request K ι) fun _ => Option Score where
  σ := ((K → Option Score) × (K → ℤ)) × Book K ι
  start := .pure ((fun _ => none, 0), fun _ _ => none)
  answer
    | .coin k, s => match s.1.1 k with
      | some d => .pure (some d, s)
      | none => (unif Score).map fun d => (some d, (update s.1.1 k (some d), s.1.2), s.2)
    | .score k i n, s => match s.1.1 k with
      | some d =>
        if Y.Allowed s.2 k i then
          (if Y.Last s.2 k i then (coin k).map fun E => Y.closing d s.2 k i (E + (s.1.2 k + n)) else unif Score).map
            fun o => (some o, (s.1.1, update s.1.2 k (s.1.2 k + n)), s.2.noted k i o)
        else .pure (none, s)
      | none => .pure (none, s)

/-- Passes each request on, apart from one for the last score of an attempt, which it refuses. -/
def guard : (x : Request K ι) → Book K ι → Prog (Request K ι) (fun _ => Option Score) (Option Score × Book K ι)
  | .coin k, b => do pure (← call (.coin k), b)
  | .score k i n, b =>
    if Y.Last b k i then pure (none, b) else do
      let o ← call (.score k i n)
      pure (o, Option.elim o b (b.noted k i))

/-- Uniform answers, with no coin and no true score, and no answer to a request for a last score. -/
def blank : Env (Request K ι) fun _ => Option Score where
  σ := (K → Option Score) × Book K ι
  start := .pure (fun _ => none, fun _ _ => none)
  answer
    | .coin k, s => match s.1 k with
      | some d => .pure (some d, s)
      | none => (unif Score).map fun d => (some d, update s.1 k (some d), s.2)
    | .score k i _, s =>
      if s.1 k ≠ none ∧ Y.Allowed s.2 k i ∧ ¬ Y.Last s.2 k i then (unif Score).map fun o => (some o, s.1, s.2.noted k i o)
      else .pure (none, s)
end Layout

/-- **Lemma 9 (a), as the game uses it.** With uniform and independent masks and an honest member in each attempt, every program gets one distribution of
results from the game with true masks and from the simulator. -/
def Reordered : Prop := ∀ (K ι α : Type) [DecidableEq K] [DecidableEq ι] (Y : Layout K ι) (coin : K → PMF ℤ), Y.Sound →
  ∀ A : Prog (Request K ι) (fun _ => Option Score) α, (Y.real (fun _ => unif _) coin).law A = (Y.simulated coin).law A

/-- **The same for masks from bits.** Each signer has bits of its own in each attempt, and each honest member has kept sets
without it. The program may know all bits but the kept ones. -/
def FromBits : Prop := ∀ (T f : ℕ) (K α : Type) [DecidableEq K] (Y : Layout K (Fin T)) (coin : K → PMF ℤ)
  (b : K → Fin T → Fin 13 → Sets T f → Bool) (kept : K → Fin T → Fin 13 → Sets T f),
  Y.Sound → (∀ k, ∀ i ∈ Y.honest k, ∀ l, i ∉ (kept k i l).1) →
  ∀ A : Prog (Request K (Fin T)) (fun _ => Option Score) α,
  (Y.real (fun k => keptMasks (·.1) (b k ·) (kept k ·)) coin).law A = (Y.simulated coin).law A

/-- **Nothing shows before the last score.** If requests for last scores are refused, the game with true masks gives every
program the distribution of uniform answers. -/
def Blind : Prop := ∀ (K ι α : Type) [DecidableEq K] [DecidableEq ι] (Y : Layout K ι) (coin : K → PMF ℤ), Y.Sound →
  ∀ A : Prog (Request K ι) (fun _ => Option Score) α,
  (Y.real (fun _ => unif _) coin).law (Prod.fst <$> A.serve Y.guard fun _ _ => none) = Y.blank.law A
end Runs

end Pingo.Coin
