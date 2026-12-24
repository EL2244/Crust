import Aggregate.Outer.Statement.Fold
import Aggregate.Outer.Statement.Rounds
/-! # The opening of the outer proof, round by round

This module writes the opening of the outer proof (section 7.3 of specs/aggregate-proof-system.md) as a protocol tree
of messages, runs of uniform draws and checks. It also states the errors of the opening's rounds and of step 6 of the
outer verifier after their nonces (section 9), and the statements of round-by-round soundness for the opening, with a
completeness control. A Merkle tree is sent as its whole word, so an opened row is the committed row, and the value of
a nonce is no node, since it only moves the draws. The challenge field has characteristic 2, so addition is also
subtraction. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

/-- One run of draws, uniform on the finite type `C`, followed by the protocol `k` on the drawn value. -/
noncomputable def draw {S : Type} (C : Type) [Fintype C] [Nonempty C] (k : C → Prot S) : Prot S :=
  .chal C (PMF.uniformOfFintype C) k

/-- The thresholds `thr_e` of section 3 of specs/aggregate-proof-system.md, 256, 234, 215, 197, 181, 165, 152, 139 for `e`
from 0 to 7. It is 0 for larger `e`. -/
def eighths (e : ℕ) : ℕ := [256, 234, 215, 197, 181, 165, 152, 139].getD e 0

/-- The test of `Nonce(gv)` on the drawn word `w`, with g = `gv` mod 64 and e = `gv` / 64. It holds if w mod 2^g = 0 and
(w >> g) mod 256 is below `thr_e`. -/
def passes (gv w : ℕ) : Prop := w % 2 ^ (gv % 64) = 0 ∧ w / 2 ^ (gv % 64) % 256 < eighths (gv / 64)

/-- The grinding value of `Pow(deg)`, which is ceil(log2 deg) + 14. -/
def powG (deg : ℕ) : ℕ := Nat.clog 2 deg + 14

/-- A nonce with grinding value `gv`, followed by draws from `C`. The tested 64-bit word and the draws come in one run,
and the check refuses unless the word passes the test. Then `k` runs on the draws. -/
noncomputable def ground {S : Type} (gv : ℕ) (C : Type) [Fintype C] [Nonempty C] (k : C → Prot S) :
    Prot S :=
  draw (Fin (2 ^ 64) × C) fun c => check (passes gv c.1) (k c.2)

section Code
variable {E : Type} [Field E]

/-- The polynomials s_b of the code at `z`: s_0(z) = z and s_(b+1)(z) = s_b(z)^2 + s_b(z). At a row, s_b(cm(x)) = cm(x >>
b). -/
def sb (z : E) : ℕ → E
  | 0 => z
  | b + 1 => sb z b ^ 2 + sb z b

/-- The basis polynomial `bas_j` at `z`, the product of s_b(z) over the set bits b of `j`. -/
def bas (z : E) (j : ℕ) : E := (j.bitIndices.map (sb z)).prod

/-- The code of section 4 at the point `z`: the sum over j < 2^n of a_j bas_j(z). At z = cm(x) this is Enc(a)(x). -/
def enc (n : ℕ) (a : ℕ → E) (z : E) : E := ∑ j ∈ range (2 ^ n), a j * bas z j

/-- The overflow term Over at `z`: s_n(z) times the sum over j < `k` of o_j bas_j(z). At z = cm(x) it is the Over(x) of
the opening. -/
def above (n k : ℕ) (o : ℕ → E) (z : E) : E := sb z n * ∑ j ∈ range k, o j * bas z j

/-- eq(p[0..n], j), the product over b < `n` of p_b if bit b of `j` is set and of 1 + p_b otherwise. -/
def eqv (n : ℕ) (p : ℕ → E) (j : ℕ) : E := ∏ b ∈ range n, if j.testBit b then p b else 1 + p b

/-- The weight of element `j` of a row in Fold, where the field element `x` is the row's point, the value of cm at the row
index. It is the product over b < `k` of cf_b + bf_b x if bit b of `j` is set and of 1 + cf_b otherwise. Entry b of
`cf` is the pair (cf_b, bf_b). -/
def cj (k : ℕ) (cf : List (E × E)) (x : E) (j : ℕ) : E :=
  ∏ b ∈ range k, if j.testBit b then (cf.getD b 0).1 + (cf.getD b 0).2 * x else 1 + (cf.getD b 0).1

end Code

/-- The parameters of one level of the opening. `k` is the number of folds, `rate` the number of extra row bits (the code
has rate 2^-rate), `gq` the grinding value of the queries and `t` the number of queries. The agreement `A` and the
list bound `L` serve the analysis alone. -/
structure Lv where (k rate gq t A L : ℕ)

/-- The parameters of a system. `mu` is the number of variables of the witness, and `levels` lists the levels of the
opening. `sl` is the number of coordinates of ts and `gm` the grinding value in step 6 of the outer verifier; in this
module only `gmLine` reads them. -/
structure Kind where
  (mu sl gm : ℕ)
  levels : List Lv

/-- The state of the opening. `claim` is the running claim, `ro` the fold and final challenges r, newest first, and `cf`
the pairs (r, beta) of the current level, newest first. `mer` holds the merged samples (g, z, y), and each entry (n,
g, z) of `out` is the term g prod_(b<n) (1 + p_b + p_b s_b(z)) of the final weight. `pt` holds the current points
(z_s, y_s), `hv` the halves (b1_s, b2_s), `old` the points before the last fold, and `V` the values V_s. -/
structure St (E : Type) (nz : ℕ) where
  claim : E
  ro : List E
  cf : List (E × E)
  mer : List (E × E × E)
  out : List (ℕ × E × E)
  (pt hv old : Fin nz → E × E)
  V : Fin nz → E

variable {E : Type} [Field E] {nz : ℕ}

/-- One fold round with index `c`, message `m` = (c0, c2, e0, e1), challenges `r` and `β`, and the points `next` of the
coming round. It updates the claim by `newClaim`, prepends r to `ro` and (r, beta) to `cf`, and multiplies each merged
g by 1 + r + r y^(2^c). It sets V_s = (1 + r) b1_s + (r + beta z_s) b2_s from the current points and halves, keeps
these points in `old`, and installs `next`. -/
def St.fold (st : St E nz) (c : ℕ) (m : E × E × E × E) (r β : E) (next : Fin nz → E × E) : St E nz :=
  { st with
    claim := newClaim st.claim m.1 m.2.1 m.2.2.1 m.2.2.2 r β
    ro := r :: st.ro
    cf := (r, β) :: st.cf
    mer := st.mer.map fun e => (e.1 * (1 + r + r * e.2.2 ^ 2 ^ c), e.2)
    V := fun s => (1 + r) * (st.hv s).1 + (r + β * (st.pt s).1) * (st.hv s).2
    old := st.pt
    pt := next }

/-- A merge with coins `coin`: it adds the sum over s of coin_s V_s to the claim. It appends (coin_s, old_s) to the merged
samples. -/
def St.merge (st : St E nz) (coin : Fin nz → E) : St E nz :=
  { st with
    claim := st.claim + ∑ s, coin s * st.V s
    mer := st.mer ++ List.ofFn fun s => (coin s, st.old s) }

/-- The second line of step 4 of a level, after the merge: it adds the sum over merged samples (g, z, y) of g Over(z) to
the claim, with Over given by `above n k o`. It moves each such sample into `out` as the weight term (n, g, z). It
empties `mer` and `cf` for the next level. -/
def St.close (st : St E nz) (n k : ℕ) (o : ℕ → E) : St E nz :=
  { st with
    claim := st.claim + (st.mer.map fun e => e.1 * above n k o e.2.1).sum
    out := st.out ++ st.mer.map fun e => (n, e.1, e.2.1)
    mer := []
    cf := [] }

variable [Fintype E]

/-- The fold rounds of a level, from the given index c down to 0. Each round receives (c0, c2, e0, e1), grinds with
Pow(4), draws r and beta, and refuses if r = 1. For c > 0 the same run also draws the next points (z_s, y_s), the
check refuses if two z_s are equal, and the round then receives the halves, grinds with Pow(1), draws the coins and
merges. -/
noncomputable def folds : ℕ → St E nz → Prot (St E nz)
  | 0, st => send (E × E × E × E) fun m => ground (powG 4) (E × E) fun d =>
      check (d.1 ≠ 1) (ret (st.fold 0 m d.1 d.2 st.pt))
  | c + 1, st => send (E × E × E × E) fun m =>
      ground (powG 4) ((E × E) × (Fin nz → E × E)) fun d => check (d.1.1 ≠ 1 ∧ Distinct d.2) <|
      send (Fin nz → E × E) fun hv => ground (powG 1) (Fin nz → E) fun η =>
      folds c (St.merge { st.fold (c + 1) m d.1.1 d.1.2 d.2 with hv := hv } η)

/-- The last `i` rounds of the opening, each of which receives (c0, c2), grinds with `Pow(2)`, draws r and sets claim = c0
+ r (claim + c2 + r c2). At the end, p is the list of challenges, newest first, and w is `om0`(p) plus the terms of
`out` at p. The check refuses unless w times the sum over j < 2^n of eq(p[0..n], j) G_j equals the claim. -/
noncomputable def final (om0 : (ℕ → E) → E) (n : ℕ) (G : ℕ → E) : ℕ → St E nz → Prot Unit
  | 0, st =>
      let p := fun b => st.ro.getD b 0
      let w := om0 p + (st.out.map fun e => e.2.1 * ∏ b ∈ range e.1, (1 + p b + p b * sb e.2.2 b)).sum
      check (w * ∑ j ∈ range (2 ^ n), eqv n p j * G j = st.claim) (ret ())
  | i + 1, st => send (E × E) fun m => ground (powG 2) E fun r =>
      final om0 n G i { st with claim := m.1 + r * (st.claim + m.2 + r * m.2), ro := r :: st.ro }

/-- The opening from a level on, where the table has 2^`before` entries, `f` is the word of the level's tree, n = `before`
- k, and an empty list of levels ends with no result. The last level runs its folds, receives (G, o), draws t rows and
the coins under the nonce `gq`, refuses unless each drawn row's first element is the value solved from Fold = Enc(G) +
Over, then merges, closes and runs n final rounds. Any other level runs its folds, receives the next tree's word and
o, draws the next points, refuses if two z_s are equal, receives the halves, draws rows and coins under `gq`, merges,
closes, adds the sum over h of gb_h (Fold + Over) at row x_h to the claim, appends the terms (n, gb_h, cm(x_h)) to
`out`, and goes on to the next level. -/
noncomputable def levels (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ℕ → List Lv → (ℕ → ℕ → E) → St E nz → Prot Unit
  | _, [], _, _ => done none
  | before, [lv], f, st =>
      let n := before - lv.k
      (folds (lv.k - 1) st).bind fun st => send ((ℕ → E) × (ℕ → E)) fun Go =>
      ground lv.gq ((Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin nz → E)) fun d =>
      check (∀ h, f (d.1 h) 0 = (enc n Go.1 (cm (d.1 h)) + above n lv.k Go.2 (cm (d.1 h)) +
          ∑ j ∈ Ico 1 (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * f (d.1 h) j) /
            cj lv.k st.cf (cm (d.1 h)) 0) <|
      final om0 n Go.1 n ((st.merge d.2).close n lv.k Go.2)
  | before, lv :: lv' :: rest, f, st =>
      let n := before - lv.k
      (folds (lv.k - 1) st).bind fun st => send ((ℕ → ℕ → E) × (ℕ → E)) fun go =>
      draw (Fin nz → E × E) fun pt => check (Distinct pt) <| send (Fin nz → E × E) fun hv =>
      ground lv.gq ((Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin nz → E) × (Fin lv.t → E)) fun d =>
      let s := (st.merge d.2.1).close n lv.k go.2
      levels cm om0 n (lv' :: rest) go.1 { s with
        claim := s.claim + ∑ h, d.2.2 h * (above n lv.k go.2 (cm (d.1 h)) +
          ∑ j ∈ range (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * f (d.1 h) j)
        out := s.out ++ List.ofFn fun h => (n, d.2.2 h, cm (d.1 h))
        pt := pt
        hv := hv }

/-- The outer check after the first message, which holds the word `f` of the level 0 tree. It draws the points (z_s, y_s),
refuses if two z_s are equal, receives the halves, and runs `front`, steps 3 to 6 of the outer verifier, which hands
on the claim and the weight table. It then runs the opening on all levels, with the weight's extension over `mu`
coordinates as `om0`. -/
noncomputable def outerCheck (nz : ℕ) (cm : ℕ → E) (kd : Kind) (front : Prot (E × (ℕ → E)))
    (f : ℕ → ℕ → E) : Prot Unit :=
  draw (Fin nz → E × E) fun pt => check (Distinct pt) <| send (Fin nz → E × E) fun hv =>
  front.bind fun o => levels cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y)
    kd.mu kd.levels f (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E nz)

/-- The chance that a uniform word passes the nonce with grinding value `gv`, thr_e / 2^(g + 8). It multiplies the error
of the round behind the nonce. -/
def pass (gv : ℕ) : ℚ := eighths (gv / 64) / 2 ^ (gv % 64 + 8)

/-- The error of points drawn with `c` folds left after the coming one, for a code of length `N`, degree bound `D` and
list bound `L`. It is the sum of the two terms of section 9's epsilon, computed by `eD` with a* = 3q/2 and by `eN`. -/
def pointsLine (q N D L nz c : ℕ) : ℚ := eD q N D (2 ^ c) L nz (3 * q / 2) + eN q D (2 ^ c) L nz

/-- The errors of a level's rounds after their nonces, with N = 2^(n + rate) and D = 2^n - 1 + k. The first three are the
level's first points (`pointsLine` with k - 1 folds left, no nonce), a merge (1/q times the pass chance of Pow(1)),
and the queries (the sum ((A + k - 2)/N)^t + 1/q, times the pass chance of `gq`). Each fold index c < k adds the sum
of (2q + 3q/2 + L)/q^2 and the points line with c - 1 folds left (zero at c = 0), times the pass chance of Pow(4). -/
def Lv.lines (q nz n : ℕ) (l : Lv) : List ℚ :=
  let N := 2 ^ (n + l.rate)
  let D := 2 ^ n - 1 + l.k
  [pointsLine q N D l.L nz (l.k - 1), pass (powG 1) / q,
    ((((l.A + l.k - 2 : ℕ) : ℚ) / N) ^ l.t + 1 / q) * pass l.gq] ++
  (List.range l.k).map fun c => (((2 * q + 3 * q / 2 + l.L : ℕ) : ℚ) / (q : ℚ) ^ 2 +
    if c = 0 then 0 else pointsLine q N D l.L nz (c - 1)) * pass (powG 4)

/-- The conditions on one level with `n` variables left after it. They require 1 <= k <= 2^n, a depth n + rate of 27 or
less, g <= 56 and e < 8 for `gq`, N D < (A - 1)^2, A + k <= N, a list bound `L` at least `listBound`, and `bigK` below
3q/2. Every line of the level must be at most `κ`. -/
def Lv.Ok (q nz n : ℕ) (κ : ℚ) (l : Lv) : Prop :=
  let N := 2 ^ (n + l.rate)
  let D := 2 ^ n - 1 + l.k
  1 ≤ l.k ∧ l.k ≤ 2 ^ n ∧ n + l.rate ≤ 27 ∧ l.gq % 64 ≤ 56 ∧ l.gq / 64 < 8 ∧
    N * D < (l.A - 1) ^ 2 ∧ l.A + l.k ≤ N ∧ listBound N D l.A ≤ l.L ∧ bigK q N < 3 * q / 2 ∧
    ∀ x ∈ l.lines q nz n, x ≤ κ

/-- The conditions on all levels, starting from `before` variables: each level has k at most the variables left and
satisfies `Lv.Ok` with before - k variables after it. After the last level, the final round's line 2/q times the pass
chance of `Pow(2)` is at most `κ`. -/
def levelsOk (q nz : ℕ) (κ : ℚ) : ℕ → List Lv → Prop
  | _, [] => 2 / q * pass (powG 2) ≤ κ
  | before, l :: rest => l.k ≤ before ∧ l.Ok q nz (before - l.k) κ ∧ levelsOk q nz κ (before - l.k) rest

/-- The error of step 6 of the outer verifier after its nonce, (sl + 5)/q times the pass chance of `gm`. This round lies
in the front, so the statements below do not read it. -/
def gmLine (q : ℕ) (kd : Kind) : ℚ := ((kd.sl + 5 : ℕ) : ℚ) / q * pass kd.gm

/-- The list of candidate witnesses for the word `f` of the level 0 tree. It holds the tables `W`, zero from 2^mu on, for
which some overflow coefficients o agree with `f` on at least A - 1 rows. A row agrees if, for each column t < 2^k,
Enc of column t of `W` plus Over with o t equals f x t at that row. -/
def Candidates {K : Type} [Field K] (cm : ℕ → K) (mu : ℕ) (l : Lv) (f : ℕ → ℕ → K) : Set (ℕ → K) :=
  let n := mu - l.k
  {W | (∀ y, 2 ^ mu ≤ y → W y = 0) ∧ ∃ o : ℕ → ℕ → K, l.A - 1 ≤ Set.ncard
    {x : Fin (2 ^ (n + l.rate)) | ∀ t < 2 ^ l.k,
      enc n (fun j => W (t * 2 ^ n + j)) (cm x) + above n l.k (o t) (cm x) = f x t}}

/-- The word `f` is an honest level 0 tree for the table `W`. `W` is zero from 2^mu on, and each row x < 2^(n + rate)
holds in column t < 2^k the value Enc of column t of `W` at x. -/
def Honest {K : Type} [Field K] (cm : ℕ → K) (mu : ℕ) (l : Lv) (W : ℕ → K) (f : ℕ → ℕ → K) : Prop :=
  let n := mu - l.k
  (∀ y, 2 ^ mu ≤ y → W y = 0) ∧
    ∀ x < 2 ^ (n + l.rate), ∀ t < 2 ^ l.k, f x t = enc n (fun j => W (t * 2 ^ n + j)) (cm x)

/-- Round-by-round soundness: `outerCheck`, run on `cm` and `f` mapped from `K` into `E`, is doomed at `κ` from its start,
so each message keeps doom, each run of draws leaves it with chance at most `κ`, and a doomed end refuses. Here `E` is
a finite field of characteristic 2 over the field `K`, `l` is the first level of `kd`, `nz` is at least 2, and the
levels satisfy `levelsOk` with q = |E| and bound `κ`. Also `cm` is one to one below 2^27, and `f` is zero in the
columns from `cols` on. For each table `W` that is no witness and is zero from `cols` 2^(mu - k) on, `front` is doomed
at `κ` for the event that its claim equals the sum over y < 2^mu of its weight at y times W(y). Finally the extractor
fails: no element of `Candidates` for `l` and `f` is a witness. -/
def OpeningStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz cols : ℕ) (κ : ℚ)
    (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (Wit : (ℕ → K) → Prop)
    (front : Prot (E × (ℕ → E))) (f : ℕ → ℕ → K),
    kd.levels = l :: rest → 2 ≤ nz → levelsOk (Fintype.card E) nz κ kd.mu kd.levels →
    Set.InjOn cm (Set.Iio (2 ^ 27)) → (∀ x t, cols ≤ t → f x t = 0) →
    (∀ W : ℕ → K, (∀ y, cols * 2 ^ (kd.mu - l.k) ≤ y → W y = 0) → ¬ Wit W →
      Doomed (ENNReal.ofReal κ)
        (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) front) →
    (∀ W ∈ Candidates cm kd.mu l f, ¬ Wit W) →
    Doomed (ENNReal.ofReal κ) (fun _ => True)
      (outerCheck nz (fun x => algebraMap K E (cm x)) kd front fun x t => algebraMap K E (f x t))

/-- An honest tree puts its table in the list: if A + k <= 2^(mu - k + rate) and `f` is an honest level 0 tree for `W`,
then `W` lies in `Candidates`. -/
def OpeningListStmt : Prop :=
  ∀ (K : Type) [Field K] (cm : ℕ → K) (mu : ℕ) (l : Lv) (W : ℕ → K) (f : ℕ → ℕ → K),
    l.A + l.k ≤ 2 ^ (mu - l.k + l.rate) → Honest cm mu l W f → W ∈ Candidates cm mu l f

/-- A control and no part of soundness, since a check that refuses every proof is sound. Let `E` be a finite field of
characteristic 2 over `K`, let `l` be the first level of `kd`, let the levels satisfy `levelsOk` with q = |E|, and let
`f` be an honest level 0 tree for `W`. Let `front` not be doomed at `δ` for the event that its claim holds for `W`. If
`δ` is at least 0, below the pass chance of Pow(4) times 1 - (1 + C(nz, 2))/|E|, and below the pass chance of each
level's `gq`, then `outerCheck` is not doomed at `δ`. The bounds on `δ` account for a failed nonce, r = 1 and two
equal z_s. -/
def OpeningCompleteStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz : ℕ) (κ δ : ℚ)
    (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (front : Prot (E × (ℕ → E)))
    (W : ℕ → K) (f : ℕ → ℕ → K),
    kd.levels = l :: rest → levelsOk (Fintype.card E) nz κ kd.mu kd.levels → Honest cm kd.mu l W f →
    0 ≤ δ → δ < pass (powG 4) * (1 - (1 + nz.choose 2) / Fintype.card E) →
    (∀ l' ∈ kd.levels, δ < pass l'.gq) →
    ¬ Doomed (ENNReal.ofReal δ)
      (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) front →
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True)
      (outerCheck nz (fun x => algebraMap K E (cm x)) kd front fun x t => algebraMap K E (f x t))

end Aggregate.Iop
