import Aggregate.Outer.Statement.Rounds
/-! # The fold of claims: definitions and statements

This module defines the fold of claims of section 8 of specs/aggregate-proof-system.md as a tree of rounds: the prover
sends, the check draws, and each branch ends in a refusal or hands on a claim. It defines multilinear extensions, the
batched weight, the running claim, the fixed coordinates set apart from the free ones, and the stacked entries that
give Tab and Msg. It then states the errors of the fold: (J - 1)/|E| for the challenge gamma and 2/|E| for each round,
as in the table of section 9. It also states completeness and the figures at a field of 2^256 elements. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical ENNReal

namespace Aggregate.Iop.ClaimFold

variable {E : Type} [Field E] {ι : Type} [Fintype ι] {J : ℕ}

/-- The Boolean `b` as an element of the field: 1 if `b` is true, else 0. -/
def bit (b : Bool) : E := if b then 1 else 0

/-- The product of 1 + a k + b k over the coordinates k in `S`. Over all coordinates it is eq(a, b) of the specification's
conventions. -/
def eqOn (S : Finset ι) (a b : ι → E) : E := ∏ k ∈ S, (1 + a k + b k)

/-- The multilinear extension of a table `f` on Boolean points. At a point `x` it is the sum over Boolean points `y` of
f(y) eq(x, y), with eq taken over all coordinates. -/
noncomputable def extension (f : (ι → Bool) → E) (x : ι → E) : E :=
  ∑ y : ι → Bool, f y * eqOn univ x fun k => bit (y k)

/-- A claim (P, v) holds for the polynomial `g` if g(P) = v. In the fold, `g` is the extension of the stacked tables. -/
def Holds (g : (ι → E) → E) (c : (ι → E) × E) : Prop := g c.1 = c.2

/-- The batched value sum_j gamma^j v_j over the J values `v`. -/
def batch (γ : E) (v : Fin J → E) : E := ∑ j : Fin J, γ ^ (j : ℕ) * v j

/-- The weight w(y) = sum_j gamma^j eq(P_j, y), with each eq taken over the coordinates in `S`. -/
def weight (S : Finset ι) (γ : E) (P : Fin J → ι → E) (y : ι → E) : E :=
  batch γ fun j => eqOn S (P j) y

/-- The claim after one round of the fold: c0 + r (claim + c2 + r c2), where the prover sent c0 and c2 and the check drew
r. -/
def nextClaim (claim c0 c2 r : E) : E := c0 + r * (claim + c2 + r * c2)

/-- The sum of `g` over the values 0 and 1 in each coordinate of the list, with every other coordinate taken from `x`. The
coordinates are set in list order. -/
noncomputable def cubeSum (g : (ι → E) → E) : List ι → (ι → E) → E
  | [], x => g x
  | k :: ks, x => cubeSum g ks (Function.update x k 0) + cubeSum g ks (Function.update x k 1)

/-- The true value of the running claim of the fold. It sums the weight times the extension of `f` over 0 and 1 in the
coordinates `ks` that still have a round, with the other coordinates taken from `Q`. -/
noncomputable def truth (S : Finset ι) (f : (ι → Bool) → E) (γ : E) (P : Fin J → ι → E)
    (ks : List ι) (Q : ι → E) : E :=
  cubeSum (fun y => weight S γ P y * extension f y) ks Q

/-- The point `x` has the constants of `fix`: at each coordinate k with fix k = some b, x k equals `bit b`. These are the
fixed coordinates of section 8. -/
def Held (fix : ι → Option Bool) (x : ι → E) : Prop := ∀ k b, fix k = some b → x k = bit b

/-- The free coordinates: those k with fix k = none, which keep a round in the fold. -/
abbrev Free (fix : ι → Option Bool) : Type := {k : ι // fix k = none}

/-- The point that takes the values `x` on the free coordinates and the image under `c` of the constant on each fixed
coordinate. -/
def fill {R : Type} (fix : ι → Option Bool) (c : Bool → R) (x : Free fix → R) (k : ι) : R :=
  if h : fix k = none then x ⟨k, h⟩ else c ((fix k).getD false)

/-- The table `f` restricted to the Boolean points whose fixed coordinates hold their constants. It is read as a table on
the free coordinates alone. -/
def subcube (fix : ι → Option Bool) (f : (ι → Bool) → E) (y : Free fix → Bool) : E :=
  f (fill fix id y)

variable [Fintype E]

/-- One challenge ChalE: the check draws a uniform element of `E` and continues with `k`. -/
noncomputable def chalE {T : Type} (k : E → Prot T) : Prot T := chal E (PMF.uniformOfFintype E) k

/-- The rounds of the fold after gamma. For each listed coordinate the prover sends (c0, c2), the check draws r, sets that
coordinate of `Q` to r and updates the claim by `nextClaim`. At the end the prover sends v, the check requires v *
weight(Q) = claim and outputs the claim (Q, v). -/
noncomputable def rounds (S : Finset ι) (γ : E) (P : Fin J → ι → E) :
    List ι → (ι → E) → E → Prot ((ι → E) × E)
  | [], Q, claim => send E fun v => check (v * weight S γ P Q = claim) (ret (Q, v))
  | k :: ks, Q, claim => send (E × E) fun c => chalE fun r =>
      rounds S γ P ks (Function.update Q k r) (nextClaim claim c.1 c.2 r)

/-- The fold once `γ` is drawn. It runs `rounds` over the coordinates in `ord`, from the point with the fixed constants
and zero elsewhere, and from the claim `batch γ v`. Under `Shape`, `ord` lists no fixed coordinate, so each fixed
coordinate keeps its constant. -/
noncomputable def afterGamma (S : Finset ι) (fix : ι → Option Bool) (ord : List ι)
    (P : Fin J → ι → E) (v : Fin J → E) (γ : E) : Prot ((ι → E) × E) :=
  rounds S γ P ord (fill fix bit fun _ => 0) (batch γ v)

/-- The whole fold of the claims (P_j, v_j). The claims are absorbed before any challenge, so they are the tree's input,
and its first round draws gamma by ChalE. -/
noncomputable def foldTree (S : Finset ι) (fix : ι → Option Bool) (ord : List ι)
    (P : Fin J → ι → E) (v : Fin J → E) : Prot ((ι → E) × E) :=
  chalE (afterGamma S fix ord P v)

/-- The shape of a fold: `ord` lists each free coordinate exactly once and no fixed coordinate, and `S` contains every
free coordinate. So each free coordinate has one round and enters the factor eq of the last check. -/
def Shape (S : Finset ι) (fix : ι → Option Bool) (ord : List ι) : Prop :=
  ord.Nodup ∧ (∀ k, k ∈ ord ↔ fix k = none) ∧ ∀ k, fix k = none → k ∈ S

/-- The error n/|E|, as an extended nonnegative real. -/
noncomputable def line (E : Type) [Fintype E] (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

/-- The round errors of the fold for the polynomial `g`. The chance over a uniform gamma that the rest of the tree is not
doomed at error 2/|E| a round is at most (J - 1)/|E|. The whole tree, with gamma, is doomed at the larger of the two
errors. -/
def Lines (J : ℕ) (g : (ι → E) → E) (rest : E → Prot ((ι → E) × E)) : Prop :=
  Pr (PMF.uniformOfFintype E) {γ | ¬ Doomed (line E 2) (Holds g) (rest γ)} ≤ line E (J - 1) ∧
    Doomed (max (line E (J - 1)) (line E 2)) (Holds g) (chalE rest)

/-- Some prover makes the tree end, for every sequence of challenges, in an output that satisfies `R`. A refusal never
wins. -/
def Wins {T : Type} (R : T → Prop) : Prot T → Prop
  | done none => False
  | done (some s) => R s
  | send _ k => ∃ m, Wins R (k m)
  | chal _ _ k => ∀ c, Wins R (k c)

/-- An entry of the stacked tables of section 6. The field `ty` holds the table, `sel` the matrix, `x` the row, `y` the
column, and `e` the value. -/
structure Entry (E : Type) where
  (ty sel x y : ℕ)
  e : E

/-- The Boolean point of an entry among the MU + M + 6 coordinates (col, row, sel, tab). The first `MU` coordinates hold
the bits of the column `y`, the next `M` the bits of the row `x`, then 2 bits of `sel` and 4 bits of `ty`, bit 0 at
the lowest coordinate of each part. -/
def place (MU M : ℕ) (a : Entry E) (k : Fin (MU + M + 6)) : Bool :=
  if k.val < MU then a.y.testBit k.val else if k.val < MU + M then a.x.testBit (k.val - MU)
  else if k.val < MU + M + 2 then a.sel.testBit (k.val - (MU + M))
  else a.ty.testBit (k.val - (MU + M + 2))

/-- The sum over the entries `es` of eq(P, place of the entry) times its value, which is Tab(P) of section 6 for these
entries. Over a system's entries it gives Tab, and over the message entries it gives Msg of section 8. -/
def entrySum (MU M : ℕ) (es : List (Entry E)) (P : Fin (MU + M + 6) → E) : E :=
  (es.map fun a => eqOn univ P (fun k => bit (place MU M a k)) * a.e).sum

/-- The fixed coordinates of section 8. Coordinates `Cz` to MU - 1 and MU + 18 to MU + M - 1 are fixed to 0, coordinate MU
+ M + 5 (that is NV - 1) is fixed to 1, and all others are free. -/
def zOf (MU M Cz : ℕ) (k : Fin (MU + M + 6)) : Option Bool :=
  if (Cz ≤ k.val ∧ k.val < MU) ∨ (MU + 18 ≤ k.val ∧ k.val < MU + M) then some false
  else if k.val = MU + M + 5 then some true else none

/-- The order of the rounds of section 8: coordinates MU - 1 down to 0, then MU + M - 1 down to MU, then MU + M + 5 down
to MU + M. The fixed coordinates of `zOf` are removed from the list. -/
def order (MU M Cz : ℕ) : List (Fin (MU + M + 6)) :=
  let down (lo hi : ℕ) : List (Fin (MU + M + 6)) :=
    (List.finRange (MU + M + 6)).reverse.filter fun k => lo ≤ k.val ∧ k.val < hi
  (down 0 MU ++ down MU (MU + M) ++ down (MU + M) (MU + M + 6)).filter fun k =>
    zOf MU M Cz k = none

/-- The claim that batching with `γ` catches a false list, over any finite field. Suppose some claim `(P j, v j)` is false
for the extension of `f`. Then at most J - 1 values of `γ` give the values `v` the same batch as the true values. -/
def GammaStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] (ι : Type) [Fintype ι] (J : ℕ) (f : (ι → Bool) → E)
    (P : Fin J → ι → E) (v : Fin J → E), (∃ j, ¬ Holds (extension f) (P j, v j)) →
    Set.ncard {γ : E | batch γ v = batch γ fun j => extension f (P j)} ≤ J - 1

/-- The claim that true values batch to the starting value of the running claim, over any field of characteristic 2. Under
`Shape`, and with each point `P j` holding the constants of the fixed coordinates, the batch of the true values equals
`truth` over the coordinates of `ord`. That sum starts from the point with the fixed constants and zeros on the free
coordinates. -/
def CubeStmt : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (ι : Type) [Fintype ι] (J : ℕ) (f : (ι → Bool) → E)
    (S : Finset ι) (fix : ι → Option Bool) (ord : List ι) (P : Fin J → ι → E) (γ : E),
    Shape S fix ord → (∀ j, Held fix (P j)) →
    (batch γ fun j => extension f (P j)) = truth S f γ P ord (fill fix bit fun _ => 0)

/-- The claim that each round is a sumcheck round of degree 2, over a finite field of characteristic 2. If the running
claim differs from `truth` over `k :: ks` at `Q`, then at most two challenges `r` make the new claim `nextClaim claim
c0 c2 r` equal to `truth` over `ks` at `Q` with coordinate `k` set to `r`. -/
def RoundStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (ι : Type) [Fintype ι] (J : ℕ)
    (f : (ι → Bool) → E) (S : Finset ι) (γ : E) (P : Fin J → ι → E) (k : ι) (ks : List ι)
    (Q : ι → E) (claim c0 c2 : E), claim ≠ truth S f γ P (k :: ks) Q →
    Set.ncard {r : E | nextClaim claim c0 c2 r = truth S f γ P ks (Function.update Q k r)} ≤ 2

/-- The claim that the last check is exact. If the running claim differs from the weight times the extension of `f` at
`Q`, and `v` times the weight at `Q` equals the claim, then the output claim `(Q, v)` is false. -/
def LastStmt : Prop :=
  ∀ (E : Type) [Field E] (ι : Type) [Fintype ι] (J : ℕ) (f : (ι → Bool) → E) (S : Finset ι)
    (γ : E) (P : Fin J → ι → E) (Q : ι → E) (claim v : E), claim ≠ truth S f γ P [] Q →
    v * weight S γ P Q = claim → ¬ Holds (extension f) (Q, v)

/-- The claim that fixed coordinates can be set apart, over a finite field of characteristic 2. At a point that holds the
fixed constants, the extension of `f` equals the extension of `subcube` at the free coordinates, and eq of two such
points equals eq of their free parts. For points `P j` that hold the fixed constants, the fold with fixed coordinates,
weighted over all coordinates, equals the fold on the free coordinates alone, once the constants are put back into the
output point. -/
def ApartStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (ι : Type) [Fintype ι] (fix : ι → Option Bool),
    (∀ (f : (ι → Bool) → E) (x : ι → E), Held fix x →
      extension f x = extension (subcube fix f) fun k : Free fix => x k) ∧
    (∀ a b : ι → E, Held fix a → Held fix b →
      eqOn univ a b = eqOn univ (fun k : Free fix => a k) fun k => b k) ∧
    ∀ (J : ℕ) (ord : List (Free fix)) (P : Fin J → ι → E) (v : Fin J → E), (∀ j, Held fix (P j)) →
      foldTree univ fix (ord.map Subtype.val) P v =
        (foldTree univ (fun _ => none) ord (fun j k => P j k) v).map fun o =>
          (fill fix bit o.1, o.2)

/-- The round errors of the fold, over a finite field of characteristic 2. Assume `Shape`, each point `P j` holding the
fixed constants, and some claim false for the extension of `f`. Then `Lines` holds for `afterGamma`. So a uniform
gamma leaves a rest that is not doomed at 2/|E| with chance at most (J - 1)/|E|. The whole tree is doomed at the
larger of the two errors. -/
def FoldStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (ι : Type) [Fintype ι] (J : ℕ)
    (f : (ι → Bool) → E) (S : Finset ι) (fix : ι → Option Bool) (ord : List ι)
    (P : Fin J → ι → E) (v : Fin J → E), Shape S fix ord → (∀ j, Held fix (P j)) →
    (∃ j, ¬ Holds (extension f) (P j, v j)) → Lines J (extension f) (afterGamma S fix ord P v)

/-- The completeness of the fold, over a finite field of characteristic 2. Under `Shape`, with each point `P j` holding
the fixed constants and every claim true for the extension of `f`, some prover makes the tree hand on a true claim at
every draw. -/
def CompleteStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (ι : Type) [Fintype ι] (J : ℕ)
    (f : (ι → Bool) → E) (S : Finset ι) (fix : ι → Option Bool) (ord : List ι)
    (P : Fin J → ι → E) (v : Fin J → E), Shape S fix ord → (∀ j, Held fix (P j)) →
    (∀ j, Holds (extension f) (P j, v j)) → Wins (Holds (extension f)) (foldTree S fix ord P v)

/-- The fold of section 8 on the sum of the extension Tab of the entries `key` and the extension Msg of the message
entries `mt`, over a finite field of characteristic 2. It assumes `Cz` at most `MU`, `M` at least 18, each free
coordinate in `S`, and each point holding the fixed constants of `zOf`. Then `order` lists Cz + 23 coordinates. If
some claim is false, `Lines` holds for `afterGamma`. If moreover the field has 2^256 elements and `J` is 5, 20, 6 or
24, the whole fold is doomed at 2^-218. -/
def ManyStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (MU M Cz J : ℕ) (key mt : List (Entry E))
    (S : Finset (Fin (MU + M + 6))) (P : Fin J → Fin (MU + M + 6) → E) (v : Fin J → E),
    Cz ≤ MU → 18 ≤ M → (∀ k, zOf MU M Cz k = none → k ∈ S) → (∀ j, Held (zOf MU M Cz) (P j)) →
    let g := fun x => entrySum MU M key x + entrySum MU M mt x
    (order MU M Cz).length = Cz + 23 ∧ ((∃ j, ¬ Holds g (P j, v j)) →
      Lines J g (afterGamma S (zOf MU M Cz) (order MU M Cz) P v) ∧
      (Fintype.card E = 2 ^ 256 → J ∈ [5 * 1, 5 * 4, 6 * 1, 6 * 4] →
        Doomed ((1 : ℝ≥0∞) / 2 ^ 218) (Holds g) (foldTree S (zOf MU M Cz) (order MU M Cz) P v)))

/-- The bits of security of the line n over 2^256, in hundredths and rounded down. It computes floor(log2(2^25600 div
n^100)) in natural numbers. -/
def hundredths (n : ℕ) : ℕ := Nat.log 2 (2 ^ 25600 / n ^ 100)

/-- The figures for the fold over a field of 2^256 elements. For `J` among 5, 20, 6 and 24 the line (J - 1)/2^256 is at
most 2^-218, and so is the round line 2/2^256. The `hundredths` of 4, 19, 79, 5, 23 and 2 are 25400, 25175, 24969,
25367, 25147 and 25500. Two controls fail the bound 2^-218: 2^38 + 2 claims, and one round over a field of 2^128
elements. -/
def FigureStmt : Prop :=
  (∀ J ∈ [5 * 1, 5 * 4, 6 * 1, 6 * 4], ((J : ℚ) - 1) / 2 ^ 256 ≤ 1 / 2 ^ 218) ∧
  (2 : ℚ) / 2 ^ 256 ≤ 1 / 2 ^ 218 ∧
  [5 * 1 - 1, 5 * 4 - 1, 5 * 16 - 1, 6 * 1 - 1, 6 * 4 - 1, 2].map hundredths =
    [25400, 25175, 24969, 25367, 25147, 25500] ∧
  ¬ ((2 ^ 38 + 2 : ℚ) - 1) / 2 ^ 256 ≤ 1 / 2 ^ 218 ∧ ¬ (2 : ℚ) / 2 ^ 128 ≤ 1 / 2 ^ 218

end Aggregate.Iop.ClaimFold
