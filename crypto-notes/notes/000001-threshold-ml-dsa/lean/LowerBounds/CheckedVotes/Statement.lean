import Common.Prog
/-!
# A checked vote is a VUF

A *seed scheme* gives N parties a seed for each view. Any T accepted votes of distinct parties, a *certificate*, open
it, and each vote is checked alone against public data fixed before the views. Theorem 1 says that if each vote's
*contribution* to the seed is pinned, one party's votes form a *verifiable unpredictable function* (VUF) whose proof is
one vote: a predictor of its outputs gives an adversary against the hiding of the seed. Lemma 2 says that a linear
opening pins each contribution, unless its hash collides.

**The model.** One draw ω holds the set-up, every party's state and every coin. A party votes at most once on a view,
so vote ω i x is the one vote that party i casts on view x, and an oracle that answers with it plays the party. All
parties are honest in the hiding game, as Theorem 1 needs. Adversaries are programs (Common.Prog) that draw coins and
ask for votes; runLog runs one with its calls answered from the draw and records what it asked, as Prog.serve does. A
reduction is written out as a program that runs the adversary once.

**What lies outside.** Votes do not depend on earlier votes, and a PMF gives no fresh coins to each of infinitely many
views, so unbounded views need votes fixed by the draw. Hash calls are not modelled: a random oracle could lie in the
public data only as a table that is free to read, so the claims do not chain to the games of the seed designs. The maps
`cont` and `comb` are parameters that the reduction runs, so the claims have content only where they are efficient: an
unbounded `comb` fits every scheme whose seed is unique. Since computation is free, no scheme with exact pins hides
against all programs, so the witness does not hide. The step from hiding with `f` corrupt parties to hiding with
none, Theorem 3 for noisy openings and the remarks on the length of a vote are in proofs/lower-bounds/checked-votes.md, and no claim here states them. -/
noncomputable section
namespace LowerBounds.CheckedVotes
open Classical Finset Common

/-- The chance that a distribution on propositions gives a true one. -/
def prob (p : PMF Prop) : ℝ := (p True).toReal

/-- Runs a program whose calls are answered by the function g, and records its calls, the oldest first. -/
def runLog {Q R α : Type} (g : Q → R) : Prog Q (fun _ => R) α → PMF (α × List Q)
  | .ret a => .pure (a, [])
  | .draw p k => p.bind fun b => runLog g (k b)
  | .ask q k => (runLog g (k (g q))).map fun r => (r.1, q :: r.2)

/-! ## Seed schemes -/

/-- A seed scheme for N parties, with public data in Pub, views in X, votes in V and seeds in Sd, given by the
distribution μ of the draw ω. -/
structure Scheme (N : ℕ) (Ω Pub X V Sd : Type) where
  /-- The draw of the set-up, the states and every coin. -/
  μ : PMF Ω
  /-- The public data, fixed before any view. -/
  pub : Ω → Pub
  /-- The vote that party i casts on view x. -/
  vote : Ω → Fin N → X → V
  /-- The check of one vote of party i on view x, alone against the public data. -/
  check : Pub → Fin N → X → V → Prop
  /-- The seed that the votes of a set of parties open to. -/
  opening : Pub → X → (Q : Finset (Fin N)) → (Q → V) → Sd

variable {N : ℕ} {Ω Pub X V Sd C M : Type}

/-- Honest votes pass. -/
def Scheme.Passes (S : Scheme N Ω Pub X V Sd) : Prop := ∀ ω i x, S.check (S.pub ω) i x (S.vote ω i x)

/-- The seed of view x: what the fixed quorum Q₀ of honest parties opens. -/
def Scheme.seed (S : Scheme N Ω Pub X V Sd) (Q₀ : Finset (Fin N)) (ω : Ω) (x : X) : Sd :=
  S.opening (S.pub ω) x Q₀ fun j => S.vote ω j x

/-- The honest votes, as the answers to calls (j, x). -/
def Scheme.honest (S : Scheme N Ω Pub X V Sd) (ω : Ω) : Fin N × X → V := fun q => S.vote ω q.1 q.2

/-- Honest certificates open to one value, except with chance δ, also on a view that an adversary picks after asking
for any honest votes: every set of T parties opens the picked view to its seed. This asks it of every program, so δ
bounds the chance that some view disagrees. `ClaimPredict` asks only for the chance in its own run. -/
def Scheme.Agrees (S : Scheme N Ω Pub X V Sd) (T : ℕ) (Q₀ : Finset (Fin N)) (δ : ℝ) : Prop :=
  ∀ P : Pub → Prog (Fin N × X) (fun _ => V) X,
    prob (S.μ.bind fun ω => (runLog (S.honest ω) (P (S.pub ω))).map fun r =>
      ∃ Q : Finset (Fin N), #Q = T ∧ S.opening (S.pub ω) r.1 Q (fun j => S.vote ω j r.1) ≠ S.seed Q₀ ω r.1) ≤ δ

/-- An adversary against hiding with no corrupt party. It names parties before the set-up, asks for any honest votes,
picks a challenge view with a memory, is given the named parties' votes on that view and a string, and says whether
the string is the seed. -/
structure Hider (N : ℕ) (Pub X V Sd M : Type) where
  named : Finset (Fin N)
  pick : Pub → Prog (Fin N × X) (fun _ => V) (X × M)
  guess : M → (named → V) → Sd → Prop

/-- The hiding game. The named parties are meant to be `T - 1`, which `ClaimPredict` asks. The string is the seed of the
challenge view if real is true, and uniform otherwise. The adversary wins if it asked for no vote on the challenge view and says yes. -/
def Scheme.hiding [Fintype Sd] [Nonempty Sd] (S : Scheme N Ω Pub X V Sd) (Q₀ : Finset (Fin N))
    (B : Hider N Pub X V Sd M) (real : Bool) : PMF Prop :=
  S.μ.bind fun ω => (runLog (S.honest ω) (B.pick (S.pub ω))).bind fun r =>
    (if real then PMF.pure (S.seed Q₀ ω r.1.1) else PMF.uniformOfFintype Sd).map fun s =>
      (∀ q ∈ r.2, q.2 ≠ r.1.1) ∧ B.guess r.1.2 (fun j => S.vote ω j r.1.1) s

/-- The advantage against hiding: the chance of a yes to the seed, less the chance of a yes to a uniform string. -/
def Scheme.advantage [Fintype Sd] [Nonempty Sd] (S : Scheme N Ω Pub X V Sd) (Q₀ : Finset (Fin N))
    (B : Hider N Pub X V Sd M) : ℝ :=
  prob (S.hiding Q₀ B true) - prob (S.hiding Q₀ B false)

/-! ## Pinned contributions and the VUF of one party -/

/-- Contributions: cont takes the part of a vote that moves the seed, and comb makes the seed from the contributions of
a set of parties. The model of proofs/lower-bounds/checked-votes.md asks both to be efficient, which is not modelled. -/
structure Pins (S : Scheme N Ω Pub X V Sd) (C : Type) where
  cont : Pub → Fin N → X → V → C
  comb : Pub → X → (Q : Finset (Fin N)) → (Q → C) → Sd

variable {S : Scheme N Ω Pub X V Sd}

/-- A certificate, T accepted votes of distinct parties, opens to comb of their contributions. -/
def Pins.Factors (P : Pins S C) (T : ℕ) : Prop :=
  ∀ (pb : Pub) (x : X) (Q : Finset (Fin N)) (w : Q → V), #Q = T → (∀ j : Q, S.check pb j.1 x (w j)) →
    S.opening pb x Q w = P.comb pb x Q fun j => P.cont pb j.1 x (w j)

/-- The VUF of party i, with the public data as its key and the draw as its secret. Evaluation on view x
returns the output, the contribution of party i's vote on x, and the proof, that vote. -/
def Pins.eval (P : Pins S C) (i : Fin N) (ω : Ω) (x : X) : C × V :=
  (P.cont (S.pub ω) i x (S.vote ω i x), S.vote ω i x)

/-- The VUF's verifier accepts output y with proof π on view x if π passes as a vote of party i and y is its
contribution. -/
def Pins.Verifies (P : Pins S C) (i : Fin N) (pb : Pub) (x : X) (y : C) (π : V) : Prop :=
  S.check pb i x π ∧ y = P.cont pb i x π

/-- A predictor: given the public data, it asks for outputs with proofs on views of its choice, and names a view with
a guess of the output there. -/
abbrev Predictor (Pub X V C : Type) := Pub → Prog X (fun _ => C × V) (X × C)

/-- The chance that the predictor names the output on a view on which it asked nothing. -/
def Pins.predicts (P : Pins S C) (i : Fin N) (A : Predictor Pub X V C) : ℝ :=
  prob (S.μ.bind fun ω => (runLog (P.eval i ω) (A (S.pub ω))).map fun r =>
    r.1.1 ∉ r.2 ∧ r.1.2 = (P.eval i ω r.1.1).1)

/-- The reduction's run of a predictor. Each call x becomes a call (i, x) for party i's vote v on x, which goes back to
the predictor as (cont(Π, i, x, v), v). At the end it keeps the public data with the predictor's view and guess. -/
def Pins.relay (P : Pins S C) (i : Fin N) (pb : Pub) :
    Prog X (fun _ => C × V) (X × C) → Prog (Fin N × X) (fun _ => V) (X × (Pub × X × C))
  | .ret r => .ret (r.1, (pb, r.1, r.2))
  | .draw p k => .draw p fun b => Pins.relay P i pb (k b)
  | .ask x k => .ask (i, x) fun v => Pins.relay P i pb (k (P.cont pb i x v, v))

/-- The adversary against hiding made from a predictor A of party i's outputs. It names the parties in named, runs A
once, and takes A's view x as its challenge. Given the named parties' votes on x and a string s, it says yes if s is
comb of their contributions and of A's guess y in place of party i's:
s = comb(Π, x, {(j, cont(Π, j, x, v_j))}_{j ∈ named} ∪ {(i, y)}). -/
def Pins.reduction (P : Pins S C) (i : Fin N) (named : Finset (Fin N)) (A : Predictor Pub X V C) :
    Hider N Pub X V Sd (Pub × X × C) where
  named := named
  pick pb := P.relay i pb (A pb)
  guess m w s := s = P.comb m.1 m.2.1 (insert i named) fun j =>
    if h : j.1 = i then m.2.2 else P.cont m.1 j m.2.1 (w ⟨j.1, mem_of_mem_insert_of_ne j.2 h⟩)

/-- The chance, in the reduction's own run, that the view is fresh and that the named parties and party i open it
off the seed. -/
def Pins.disagrees (P : Pins S C) (i : Fin N) (Q₀ named : Finset (Fin N)) (A : Predictor Pub X V C) : ℝ :=
  prob (S.μ.bind fun ω => (runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))).map fun r =>
    (∀ q ∈ r.2, q.2 ≠ r.1.1) ∧
      S.opening (S.pub ω) r.1.1 (insert i named) (fun j => S.vote ω j r.1.1) ≠ S.seed Q₀ ω r.1.1)

/-- The program always returns a value whose view f is x₀: it names x₀ before the run. -/
def Names {Q R α : Type} (f : α → X) (x₀ : X) : Prog Q (fun _ => R) α → Prop
  | .ret a => f a = x₀
  | .draw _ k => ∀ b, Names f x₀ (k b)
  | .ask _ k => ∀ v, Names f x₀ (k v)

/-- Two accepted votes of party i on one view with different contributions: a break of pinned contributions. -/
def Pins.Break (P : Pins S C) (i : Fin N) : Pub × X × V × V → Prop
  | (pb, x, v, v') => S.check pb i x v ∧ S.check pb i x v' ∧ P.cont pb i x v ≠ P.cont pb i x v'

/-- Two outputs of party i's VUF that the verifier accepts for one view and that differ: a break of uniqueness. -/
def Pins.Collide (P : Pins S C) (i : Fin N) : Pub × X × (C × V) × (C × V) → Prop
  | (pb, x, (y, π), (y', π')) => P.Verifies i pb x y π ∧ P.Verifies i pb x y' π' ∧ y ≠ y'

/-- The two proofs of a pair of VUF outputs, as two votes. -/
def proofs : Pub × X × (C × V) × (C × V) → Pub × X × V × V
  | (pb, x, (_, π), (_, π')) => (pb, x, π, π')

/-! ## Theorem 1 -/

/-- **Theorem 1, uniqueness.** Two accepted outputs of party i's VUF on one view that differ are two accepted votes of
party i with different contributions. So uniqueness is pinning restated, against whatever the pinning game allows: no
game with corrupt parties or a set-up is written here. -/
def ClaimUnique : Prop :=
  ∀ (N : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C) (i : Fin N)
    (e : Pub × X × (C × V) × (C × V)), P.Collide i e → P.Break i (proofs e)

/-- **Theorem 1, completeness.** Party i's outputs with their proofs pass the verifier. -/
def ClaimComplete : Prop :=
  ∀ (N : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C), S.Passes →
    ∀ i ω x, P.Verifies i (S.pub ω) x (P.eval i ω x).1 (P.eval i ω x).2

/-- **Theorem 1, unpredictability.** Let honest votes pass, and let every certificate open to comb of its
contributions. Let named be T - 1 parties other than i. A predictor A that names party i's output on a view of its
choice with chance ε gives the adversary P.reduction i named A against hiding with no corrupt party, whose view is
chosen adaptively, with advantage at least ε - 2^-σ less the chance that the certificate of the named parties and i
opens that view off the seed, where the seed has 2^σ values. That chance is 0 if the seed is what they open
(`ClaimQuorum`), and at most δ if honest certificates agree except with chance δ (`ClaimAgrees`).

Theorem 1 of proofs/lower-bounds/checked-votes.md subtracts ε_P as well, for the chance that two honest votes of party i on the challenge view differ. Here
each party's vote on a view is one value of the draw, cast once, so the term does not arise. -/
def ClaimPredict : Prop :=
  ∀ (N T : ℕ) (Ω Pub X V Sd C : Type) [Fintype Sd] [Nonempty Sd] (S : Scheme N Ω Pub X V Sd) (P : Pins S C)
    (i : Fin N) (Q₀ named : Finset (Fin N)) (A : Predictor Pub X V C),
    1 ≤ T → S.Passes → P.Factors T → i ∉ named → #named = T - 1 →
    P.predicts i A - (Fintype.card Sd : ℝ)⁻¹ - P.disagrees i Q₀ named A ≤ S.advantage Q₀ (P.reduction i named A)

/-- **If the seed is what the named parties and i open, they never disagree with it.** -/
def ClaimQuorum : Prop :=
  ∀ (N : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C) (i : Fin N) (named : Finset (Fin N))
    (A : Predictor Pub X V C), P.disagrees i (insert i named) named A = 0

/-- **Agreement bounds the disagreement of the run.** -/
def ClaimAgrees : Prop :=
  ∀ (N T : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C) (i : Fin N)
    (Q₀ named : Finset (Fin N)) (δ : ℝ) (A : Predictor Pub X V C),
    1 ≤ T → S.Agrees T Q₀ δ → i ∉ named → #named = T - 1 → P.disagrees i Q₀ named A ≤ δ

/-- **Theorem 1, cost.** The reduction makes the predictor's calls and no others: at most n calls if the predictor
makes at most n. Beyond the predictor's run, it computes one contribution for each call, T - 1 at the end and one comb,
which is cheap only if cont and comb are. -/
def ClaimCost : Prop :=
  ∀ (N : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C) (i : Fin N)
    (named : Finset (Fin N)) (A : Predictor Pub X V C) (n : ℕ),
    (∀ pb, (A pb).Calls (fun _ => true) n) → ∀ pb, ((P.reduction i named A).pick pb).Calls (fun _ => true) n

/-- **Theorem 1, selective form.** If the predictor names its view x₀ before the run, so does the adversary against
hiding. So if hiding holds only for views fixed before the run, the bound holds for selective unpredictability. -/
def ClaimSelective : Prop :=
  ∀ (N : ℕ) (Ω Pub X V Sd C : Type) (S : Scheme N Ω Pub X V Sd) (P : Pins S C) (i : Fin N)
    (named : Finset (Fin N)) (A : Predictor Pub X V C) (x₀ : X),
    (∀ pb, Names Prod.fst x₀ (A pb)) → ∀ pb, Names Prod.fst x₀ ((P.reduction i named A).pick pb)

/-- Theorem 1, all its parts. -/
def Claim : Prop :=
  ClaimUnique ∧ ClaimComplete ∧ ClaimPredict ∧ ClaimQuorum ∧ ClaimAgrees ∧ ClaimCost ∧ ClaimSelective

/-! ## Lemma 2: a linear opening pins each contribution -/

/-- A linear opening. Contributions lie in a module M over a ring Rg, and the opening of the votes v of a set Q
hashes, under a hash that may read Π and x, ∑_{j ∈ Q} λ^Q_j c_j plus a value fixed by Π, x and Q. -/
structure Linear (N : ℕ) (Pub X V Sd Rg M : Type) [Ring Rg] [AddCommGroup M] [Module Rg M] where
  check : Pub → Fin N → X → V → Prop
  cont : Pub → Fin N → X → V → M
  weight : Pub → X → Finset (Fin N) → Fin N → Rg
  offset : Pub → X → Finset (Fin N) → M
  hash : Pub → X → M → Sd

variable {Rg : Type} [Ring Rg] [AddCommGroup M] [Module Rg M]

/-- The value that the opening hashes. Only the votes of the parties in Q enter it. -/
def Linear.input (L : Linear N Pub X V Sd Rg M) (pb : Pub) (x : X) (Q : Finset (Fin N)) (v : Fin N → V) : M :=
  ∑ j ∈ Q, L.weight pb x Q j • L.cont pb j x (v j) + L.offset pb x Q

/-- The seed that the votes v of the parties in Q open to. -/
def Linear.opening (L : Linear N Pub X V Sd Rg M) (pb : Pub) (x : X) (Q : Finset (Fin N)) (v : Fin N → V) : Sd :=
  L.hash pb x (L.input pb x Q v)

/-- Two vote vectors that differ at most in party i's vote, on a set Q of T parties that holds i, whose other votes
pass, and whose weight at i is a unit. -/
def Linear.Joined (L : Linear N Pub X V Sd Rg M) (i : Fin N) (T : ℕ) :
    Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V) → Prop
  | (pb, x, Q, v, v') => i ∈ Q ∧ #Q = T ∧ (∀ j, j ≠ i → v j = v' j) ∧ (∀ j ∈ Q, j ≠ i → L.check pb j x (v j)) ∧
      IsUnit (L.weight pb x Q i)

/-- Two accepted votes of party i with different contributions. -/
def Linear.PinBreak (L : Linear N Pub X V Sd Rg M) (i : Fin N) :
    Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V) → Prop
  | (pb, x, _, v, v') => L.check pb i x (v i) ∧ L.check pb i x (v' i) ∧ L.cont pb i x (v i) ≠ L.cont pb i x (v' i)

/-- Two certificates of accepted votes that open to different seeds. -/
def Linear.SeedBreak (L : Linear N Pub X V Sd Rg M) : Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V) → Prop
  | (pb, x, Q, v, v') => (∀ j ∈ Q, L.check pb j x (v j)) ∧ (∀ j ∈ Q, L.check pb j x (v' j)) ∧
      L.opening pb x Q v ≠ L.opening pb x Q v'

/-- Two different inputs on which the hash agrees. -/
def Linear.Collision (L : Linear N Pub X V Sd Rg M) : Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V) → Prop
  | (pb, x, Q, v, v') => L.input pb x Q v ≠ L.input pb x Q v' ∧ L.hash pb x (L.input pb x Q v) = L.hash pb x (L.input pb x Q v')

/-- **Lemma 2.** For a linear opening whose weight at party i is a unit, two votes of party i with different
contributions, joined to the same votes of the other parties of Q, give two openings that differ, unless the hash
collides on two different inputs. -/
def ClaimLinear : Prop :=
  ∀ (N : ℕ) (Pub X V Sd Rg M : Type) [Ring Rg] [AddCommGroup M] [Module Rg M] (L : Linear N Pub X V Sd Rg M)
    (pb : Pub) (x : X) (Q : Finset (Fin N)) (i : Fin N) (v v' : Fin N → V),
    i ∈ Q → (∀ j, j ≠ i → v j = v' j) → IsUnit (L.weight pb x Q i) → L.cont pb i x (v i) ≠ L.cont pb i x (v' i) →
    L.opening pb x Q v ≠ L.opening pb x Q v' ∨
      (L.input pb x Q v ≠ L.input pb x Q v' ∧ L.hash pb x (L.input pb x Q v) = L.hash pb x (L.input pb x Q v'))

/-- **Lemma 2, as chances.** A union bound on one run: in any run that ends with two accepted votes of party i joined to
T - 1 accepted votes of other parties, the chance that the two votes of i have different contributions is at most the
chance that the two certificates open to different seeds plus the chance that the hash collides. -/
def ClaimLinearChance : Prop :=
  ∀ (N T : ℕ) (Pub X V Sd Rg M : Type) [Ring Rg] [AddCommGroup M] [Module Rg M] (L : Linear N Pub X V Sd Rg M)
    (i : Fin N) (D : PMF (Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V))),
    (∀ e ∈ D.support, L.Joined i T e) →
    prob (D.map (L.PinBreak i)) ≤ prob (D.map L.SeedBreak) + prob (D.map L.Collision)

/-- A linear opening as a seed scheme, for a draw, public data and votes. -/
def Linear.scheme (L : Linear N Pub X V Sd Rg M) (μ : PMF Ω) (pub : Ω → Pub) (vote : Ω → Fin N → X → V) :
    Scheme N Ω Pub X V Sd where
  μ := μ
  pub := pub
  vote := vote
  check := L.check
  opening pb x Q w := L.hash pb x (∑ j : Q, L.weight pb x Q j • L.cont pb j x (w j) + L.offset pb x Q)

/-- Its contributions. -/
def Linear.pins (L : Linear N Pub X V Sd Rg M) (μ : PMF Ω) (pub : Ω → Pub) (vote : Ω → Fin N → X → V) :
    Pins (L.scheme μ pub vote) M where
  cont := L.cont
  comb pb x Q c := L.hash pb x (∑ j : Q, L.weight pb x Q j • c j + L.offset pb x Q)

/-- **A linear opening factors through its contributions**, so Theorem 1 applies to it. -/
def ClaimLinearFactors : Prop :=
  ∀ (N T : ℕ) (Ω Pub X V Sd Rg M : Type) [Ring Rg] [AddCommGroup M] [Module Rg M] (L : Linear N Pub X V Sd Rg M)
    (μ : PMF Ω) (pub : Ω → Pub) (vote : Ω → Fin N → X → V), (L.pins μ pub vote).Factors T

/-- Asks for the votes of the listed parties on the view x, and writes them into w. -/
def askAll (x : X) : List (Fin N) → (Fin N → V) → Prog (Fin N × X) (fun _ => V) (Fin N → V)
  | [], w => .ret w
  | j :: l, w => .ask (j, x) fun v => askAll x l (Function.update w j v)

/-- The reduction of Lemma 2. It runs a breaker of pins B once, which asks for honest votes and returns a view with two
votes of party i. It asks for the votes of the other parties of Q on that view, and joins each of the two to them. -/
def joinProg (i : Fin N) (Q : Finset (Fin N)) (B : Pub → Prog (Fin N × X) (fun _ => V) (X × V × V)) (pb : Pub) :
    Prog (Fin N × X) (fun _ => V) (Pub × X × Finset (Fin N) × (Fin N → V) × (Fin N → V)) :=
  (B pb).bind fun r => (askAll r.1 (Q.erase i).toList fun _ => r.2.1).bind fun w =>
    .ret (pb, r.1, Q, Function.update w i r.2.1, Function.update w i r.2.2)

/-- **Lemma 2 against a breaker: ε_P ≤ ε_U + ε_coll.** If honest votes pass and the weight at i is a unit, the chance that B
breaks the pins of i is at most the chance that the joined certificates open to different seeds plus the chance that
they give a collision of the hash. The reduction makes T - 1 more calls, and the two notions of opening agree. A breaker
that holds states of corrupt parties is the case in which these states lie in the public data. -/
def ClaimJoin : Prop :=
  ∀ (N T : ℕ) (Ω Pub X V Sd Rg M : Type) [Ring Rg] [AddCommGroup M] [Module Rg M] (L : Linear N Pub X V Sd Rg M)
    (μ : PMF Ω) (pub : Ω → Pub) (vote : Ω → Fin N → X → V) (i : Fin N) (Q : Finset (Fin N))
    (B : Pub → Prog (Fin N × X) (fun _ => V) (X × V × V)),
    (L.scheme μ pub vote).Passes → i ∈ Q → #Q = T → (∀ pb x, IsUnit (L.weight pb x Q i)) →
    let S := L.scheme μ pub vote
    let D := μ.bind fun ω => (runLog (S.honest ω) (joinProg i Q B (pub ω))).map Prod.fst
    prob (μ.bind fun ω => (runLog (S.honest ω) (B (pub ω))).map fun r => (L.pins μ pub vote).Break i (pub ω, r.1)) ≤
        prob (D.map L.SeedBreak) + prob (D.map L.Collision) ∧
      (∀ pb n, (B pb).Calls (fun _ => true) n → (joinProg i Q B pb).Calls (fun _ => true) (n + (T - 1))) ∧
      ∀ pb x (v : Fin N → V), S.opening pb x Q (fun j => v j) = L.opening pb x Q v

end LowerBounds.CheckedVotes
