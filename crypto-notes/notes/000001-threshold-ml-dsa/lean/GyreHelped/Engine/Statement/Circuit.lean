import GyreHelped.Engine.Statement.Shares
import GyreHelped.Statement.Ahead
import Gyre.Circuit.Statement
/-! # The circuit of helped Gyre on packed shares

This file writes the circuit that prepares attempts as a program over the held values of the shares: one *group* of `κ`
lanes, with one attempt in each lane, and a batch of `B` groups side by side. `GyreHelped.Statement.Attempt` says what the
attempt's values `ξ`, `R`, `D`, `x`, `E`, `m`, `m'` and `u` are. The file states eight claims. The circuit commutes with linear maps
of held values (`Natural`). It asks a fixed number of shows, whatever opens (`Counts`), and reads its tape only at its own
places (`Reads`). On polynomials its outputs keep their degrees (`Degrees`). The forms of its comparisons are exact (`Tables`). Some tape makes every lane live (`Live`). Run in the
clear, a bijection on tapes and draws keeps every opening and gives each live lane of any chosen set the values of a fresh
draw (`Prepares`), whose law is that of the hand-off in `GyreHelped.Layer` (`Draws`).

**Values.** A *bit* is a random sharing `a` whose square opens. Each helper takes the root `β` of the opened square in
`[0, (q - 1)/2]` (`sqRoot`), and the bit is `(1 + a/β)/2`: 1 if `a = β` and 0 if `a = -β`. A *trit* keeps `a²`, opens
`a³`, and is `(a/s - a²/s²)/√-3` for the cube root `s = (a³)^1862315` and `√-3 = 1898495`: it is 0, 1 or -1 as `a/s` is 1, `ω`
or `ω²`, for the cube root of one `ω = (√-3 - 1)/2`. Each helper computes roots, inverses and weights from opened lanes, lane
by lane, and holds the public polynomial through them (`pub`). So a bit or a trit enters a sum (`Lin`) as products of a held
value and a public one. With one lane such a sum is a held value already and is taken at once (`sumVal`); with more lanes a
show keeps it. A round that would hold only such sums falls away at one lane.

**Rounds**, counted from 1. At one lane rounds 5, 7, 9, 11 and 13 fall away, and 8 rounds remain.
1. Open the square of every bit, those of the character tests included; keep the square of each trit and of each test's
   coin `τ'`.
2. Open the cube of every trit; keep, for each candidate, `296 + S` and `941,781 + S'` (sums); keep `τ'² (2 a₀ + 3 β₀)` for each
   test's bit `(a₀, β₀)`.
3. Keep `t (296 + S)` and `t (941,781 + S')` for each candidate's coin `t`.
4. Open their product, a non-square exactly when the candidate's 23 bits make a number below `q` (`Ahead.Range`). Each lane
   picks the first 1,280 candidates for `ξ` and the first 1,536 for `R` that pass.
5. Keep `ξ`, `R` and `y₀ - m`, as sums of the picked candidates' bits.
6. Open `D = 16 (A (y₀ - m) + m' + γ₂) + u - R`.
7. to 12. For each of three character tests, keep its form (a sum), then open `τ'² (2 a₀ + 3 β₀)` times the form, `g`. Since 5 is
   a non-square, `χ(g) χ(β₀)` is `χ(form)` up to the sign that the bit gives, and the helpers turn the bit into
   `[the form is a nonzero square]` by the weight `-χ(g) χ(β₀)/β₀` in place of `1/β₀` (`charStep`). Write the threshold
   `ϑ = ⌊(q - D + 512)/1024⌋` as `ϑ₀ + 2 τ₀ + 128 τ₁` with `ϑ₀` a bit and `τ₀, τ₁ < 64`. Test 0 compares bits 11 to 16 of `R` with `τ₀`,
   with bit 10 of `R` as its carry if `ϑ₀ = 1` and 1 if not; test 1 compares bits 17 to 22 with `τ₁`, with the result of test 0 as
   its carry, which gives `wrap = [⌊R/1024⌋ ≥ ϑ]`; test 2 gives the borrow `B = [R mod 16 - u - wrap < 0]`.
13. Keep `E = R mod 16 - u - wrap + 16 B`, which lies in `[0, 15]`.

A lane is *void* if an opened square is zero or no square, an opened cube zero or no cube, a range product zero, its
candidates run short, or a test opens zero. Each helper reads these flags from opened lanes, and the circuit goes on alike for
every lane: a lane that is void by round 4 takes the picks of the first live lane (or the first candidates, if none is live),
and the outputs of a void lane mean nothing. The outputs (`Out`) are `ξ`, `x = D + R` and `E` as held values, the mask `m` as a
show that a sender evaluates at its own point (its degree is `D₀ + κ - 1`), and `D` and the void flags in the clear.

**Tape.** A group reads its fresh random sharings (`Fresh`: one for each bit, trit, candidate's coin and test's coin, 98,416 in
all) and then one mask for each kept show (`Kept`), in the order of the rounds: `size κ` places in all. A batch of `B` groups
lists the fresh values of all groups first, group by group, and then the masks round by round, in each round group by group
(`place`). So the first `B · size κ` places of a batch's tape are its random sharings, as `batch` asks.

**The order is the implementation's.** The model takes from the design's implementation the order of the tape, of the shows
in a round and of the pairs in a show, and follows it where `proofs/gyre-helped.md` leaves a choice: the root of a non-square and the
cube root of a non-cube are 0 (both void the lane), a void lane's picks are as above, the inverse of 0 is 0, and a sum over
picked candidates has a term for each candidate that some lane picked, in the order of the lanes, with weight zero at the other
lanes. The tie `Refine.GyreHelpedBatch` proves this agreement for the translated crate (`prepares` and `follows`). Four differences
remain, with no effect on a bound. The crate's engine refuses a program that passes its declared counts, which this circuit does not. The crate stops a batch above `16^7` pairs (`Check`). With no lane it
asks nothing, a shape that `Geometry.Ok` excludes. It voids all lanes on results of the wrong count or kind, which its engine
never passes on, where the model's plan stops. The witnesses that play a signing batch in the games have one group, where
`place` is the identity; a batch of two groups is run in the clear alone (`Witness.two_groups`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
open scoped BigOperators

/-- The openings of a circuit run in the clear on lanes: the lanes of each show, round by round. -/
def Circ.opened {κ : ℕ} {α : Type} (c : Circ κ (Fin κ → Fq) α) : List (List (Fin κ → Fq)) := c.run.1.map (·.map Show.value)
/-- Every result that the circuit reaches, along any answers to its shows, satisfies `P`. -/
def Circ.Results {κ : ℕ} {S α : Type} (P : α → Prop) : Circ κ S α → Prop
  | .ret a => P a
  | .ask _ k => ∀ o, (k o).Results P
/-- The circuit asks `n` shows in all along every path whose answers have the right lengths, whatever their values. -/
def Circ.Asks {κ : ℕ} {S α : Type} : Circ κ S α → ℕ → Prop
  | .ret _, n => n = 0
  | .ask v k, n => v.length ≤ n ∧ ∀ o, o.length = v.length → (k o).Asks (n - v.length)

namespace Circ
variable {κ : ℕ} {S α β : Type}
/-- Two circuits side by side. Each round asks the shows of both, those of the first first, and each reads its own answers. -/
def pair : Circ κ S α → Circ κ S β → Circ κ S (α × β)
  | .ret a, c => c.map id fun b => (a, b)
  | .ask v k, .ret b => (Circ.ask v k).map id fun a => (a, b)
  | .ask v k, .ask w k' => .ask (v ++ w) fun o => (k (o.take v.length)).pair (k' (o.drop v.length))
/-- `B` circuits side by side. -/
def all : (B : ℕ) → (Fin B → Circ κ S α) → Circ κ S (Fin B → α)
  | 0, _ => .ret Fin.elim0
  | B + 1, c => ((c 0).pair (all B fun b => c b.succ)).map id fun p => Fin.cons (α := fun _ => α) p.1 p.2
end Circ

namespace Circuit
open Ahead (BitPlace TritPlace)

/-! ## Constants -/

/-- The rows of the wrap tests, one for each threshold `τ` of six bits: the weights of bits 0 to 3, the constant, and the weights
of bits 4 and 5. After a carry of weight 1, the row's form is a nonzero square exactly when the six bits are greater than
`τ`, or equal to `τ` with a carry of 1 (`Tables`). -/
def rows : List (List ℕ) := [
  [1, 1, 1, 1, 146, 1, 150],
  [1, 2, 2, 2, 505, 8380208, 172946],
  [1, 2, 3, 3, 3252, 8379974, 1653460],
  [1, 1, 3, 3, 504, 8380209, 429249],
  [1, 1, 3, 4, 503, 2307, 1096826],
  [1, 2, 3, 5, 7781, 69645, 4015857],
  [1, 2, 2, 5, 502, 8416, 1368654],
  [1, 1, 1, 4, 231, 65, 335750],
  [1, 1, 1, 4, 464, 8380249, 2011769],
  [1, 2, 2, 5, 500, 8418, 1368656],
  [1, 2, 3, 5, 9103, 8380232, 98043],
  [1, 1, 3, 4, 462, 2350, 846025],
  [1, 1, 3, 3, 462, 8380251, 3350168],
  [1, 2, 3, 3, 2101, 708, 892365],
  [1, 2, 2, 2, 462, 8380251, 1256583],
  [1, 1, 1, 1, 39, 108, 2668],
  [1, 1, 1, 1, 133, 13, 167],
  [1, 2, 2, 2, 1463, 8379459, 70229],
  [1, 2, 3, 3, 1463, 1789, 1098713],
  [1, 1, 3, 3, 1463, 8379458, 70229],
  [1, 1, 3, 4, 1463, 8379457, 70229],
  [1, 2, 3, 5, 34050, 1540, 4088076],
  [1, 2, 2, 5, 1463, 34127, 2546529],
  [1, 1, 1, 4, 1463, 8379185, 9787],
  [1, 1, 1, 4, 1463, 8379418, 53110],
  [1, 2, 2, 5, 1463, 18922, 2627046],
  [1, 2, 3, 5, 34050, 8371565, 1379227],
  [1, 1, 3, 4, 1463, 8379416, 2079262],
  [1, 1, 3, 3, 1463, 8379416, 1581087],
  [1, 2, 3, 3, 1463, 638, 520207],
  [1, 2, 2, 2, 1463, 8379416, 104646],
  [1, 1, 1, 1, 133, 8380323, 4326],
  [1, 1, 1, 1, 133, 30, 2338],
  [1, 2, 2, 2, 1463, 2, 1344],
  [1, 2, 3, 3, 1463, 10016, 6684438],
  [1, 1, 3, 3, 1463, 636, 972750],
  [1, 1, 3, 4, 1463, 14750, 7649388],
  [1, 2, 3, 5, 34050, 41550, 1301968],
  [1, 2, 2, 5, 1463, 31003, 4323472],
  [1, 1, 1, 4, 1463, 636, 58943],
  [1, 1, 1, 4, 1463, 636, 670002],
  [1, 2, 2, 5, 1463, 31003, 3083543],
  [1, 2, 3, 5, 34050, 95901, 7190490],
  [1, 1, 3, 4, 1463, 14750, 3011177],
  [1, 1, 3, 3, 1463, 636, 2947994],
  [1, 2, 3, 3, 1463, 10016, 2015230],
  [1, 2, 2, 2, 1463, 636, 92415],
  [1, 1, 1, 1, 133, 30, 1242],
  [1, 1, 1, 1, 133, 30, 1241],
  [1, 2, 2, 2, 1463, 636, 227567],
  [1, 2, 3, 3, 1463, 10016, 413710],
  [1, 1, 3, 3, 1463, 636, 227566],
  [1, 1, 3, 4, 1463, 15023, 1594886],
  [1, 2, 3, 5, 34050, 157892, 5481005],
  [1, 2, 2, 5, 1463, 44766, 1825912],
  [1, 1, 1, 4, 1463, 636, 161278],
  [1, 1, 1, 4, 1463, 636, 43934],
  [1, 2, 2, 5, 1463, 31003, 7807543],
  [1, 2, 3, 5, 34050, 203514, 5965336],
  [1, 1, 3, 4, 1463, 10016, 4328969],
  [1, 1, 3, 3, 1463, 636, 1007530],
  [1, 2, 3, 3, 1463, 10016, 6321033],
  [1, 2, 2, 2, 1463, 2, 637],
  [1, 1, 1, 1, 133, 30, 6038]]
/-- Entry `i` of row `τ`. -/
def table (τ i : ℕ) : ℕ := (rows.getD τ []).getD i 0
/-- The entry of a row that weighs bit `i` of six. -/
def column (i : ℕ) : ℕ := [0, 1, 2, 3, 5, 6].getD i 0
/-- The form of a wrap test for the threshold `τ`, six bits whose number is `b`, and a carry `c`. -/
def wrapForm (τ b c : ℕ) : Fq := ((table τ 4 + c : ℕ) : Fq) + ∑ i ∈ range 6, if b.testBit i then (table τ (column i) : Fq) else 0
/-- The form of the borrow for `R mod 16 = r`, `u` and `wrap = w`:
`48,140 + (r mod 8) + 6,846,142 r₃ - (u mod 8) + 3,222,806 u₃ - w`, with `r₃` and `u₃` the bits of weight 8. -/
def borrowForm (r u w : ℕ) : Fq :=
  48140 + ((r % 8 : ℕ) : Fq) + 6846142 * ((r / 8 : ℕ) : Fq) - ((u % 8 : ℕ) : Fq) + 3222806 * ((u / 8 : ℕ) : Fq) - (w : Fq)
/-- `√-3`. -/
def sqrtMinus3 : Fq := 1898495
/-- The root that a helper takes of an opened square: the root in `[0, (q - 1)/2]`, and 0 if the value is no square. -/
def sqRoot (o : Fq) : Fq := @ite _ (IsSquare o) (propDecidable _) (Gyre.Circuit.root o) 0
/-- The cube root that a helper takes of an opened cube `o`: `o^1862315`, and 0 if the cube of that is not `o`. -/
def cubeRoot (o : Fq) : Fq := @ite _ ((o ^ 1862315) ^ 3 = o) (propDecidable _) (o ^ 1862315) 0
/-- The quadratic character: 0 at 0, 1 at a nonzero square and -1 elsewhere. -/
def chi (x : Fq) : Fq := if x = 0 then 0 else if IsSquare x then 1 else -1
/-- The new weight of a test's bit, from the test's opening `g`, the root `β₀` and the old weight `δ`: `-χ(g) χ(β₀) δ`. -/
def charStep (g β δ : Fq) : Fq := -(chi g * chi β) * δ
/-- The threshold of `D`: `ϑ = ⌊(q - D + 512)/1024⌋`, so that `wrap = [⌊R/1024⌋ ≥ ϑ]`. -/
def theta (d : Fq) : ℕ := (q - d.val + 512) / 1024

/-! ## Places -/

/-- A candidate: one of 1,292 for `ξ`, or one of 1,550 for `R`. -/
abbrev Cand := Fin 1292 ⊕ Fin 1550
/-- Bit `b` of a candidate. -/
def Cand.bit : Cand → Fin 23 → BitPlace
  | .inl i, b => .xi i b
  | .inr k, b => .r k b
/-- A character test: coefficient `k` of `R`, test `j`. -/
abbrev TestPlace := Fin (6 * 256) × Fin 3
/-- The fresh random sharings of one group: one for each bit, each trit, each candidate's coin and each test's coin. -/
inductive Fresh
  | bit (p : BitPlace) | trit (p : TritPlace) | cand (c : Cand) | test (t : TestPlace)
  deriving DecidableEq
/-- The kept shows of one group, by what they keep. The sums (`sum`, `xi`, `r`, `short`, `form`, `e`) are kept only with two
lanes or more. -/
inductive Kept
  | tritSq (p : TritPlace) | testSq (t : TestPlace) | sum (c : Cand) (h : Fin 2) | testA (t : TestPlace)
  | times (c : Cand) (h : Fin 2) | xi (i : Fin (5 * 256)) | r (k : Fin (6 * 256)) | short (i : Fin (5 * 256))
  | form (j : Fin 3) (k : Fin (6 * 256)) | e (k : Fin (6 * 256))
  deriving DecidableEq

/-- The candidates, those for `ξ` first. -/
def cands : List Cand := (List.finRange 1292).map .inl ++ (List.finRange 1550).map .inr
/-- The bits in the order of the design's implementation: 23 for each candidate, 6 for each coefficient of `m`, 4 for each of
`u`, 1 for each of `m'`, and 3 for each coefficient of `R`, one for each character test. -/
def bitList : List BitPlace :=
  cands.flatMap (fun c => (List.finRange 23).map c.bit) ++
  (List.finRange (5 * 256)).flatMap (fun i => (List.finRange 6).map (.m i)) ++
  (List.finRange (6 * 256)).flatMap (fun k => (List.finRange 4).map (.u k)) ++ (List.finRange (6 * 256)).map .m' ++
  (List.finRange (6 * 256)).flatMap (fun k => (List.finRange 3).map (.test k))
/-- The trits: two for each coefficient of `m`, then two for each of `m'`, the one of weight 3 first. -/
def tritList : List TritPlace :=
  (List.finRange (5 * 256)).flatMap (fun i => [.m i 1, .m i 0]) ++ (List.finRange (6 * 256)).flatMap (fun k => [.m' k 1, .m' k 0])
/-- The character tests, by coefficient. -/
def testList : List TestPlace := (List.finRange (6 * 256)).flatMap fun k => (List.finRange 3).map (k, ·)
/-- The fresh random sharings in the order of the tape. -/
def freshList : List Fresh := bitList.map .bit ++ tritList.map .trit ++ cands.map .cand ++ testList.map .test
/-- The kept shows of each round that keeps any: rounds 1, 2 and 3, and with two lanes or more rounds 5, 7, 9, 11 and 13. -/
def keptRounds (κ : ℕ) : List (List Kept) :=
  [tritList.map .tritSq ++ testList.map .testSq,
    (if κ = 1 then [] else cands.flatMap fun c => [.sum c 0, .sum c 1]) ++ testList.map .testA,
    cands.flatMap fun c => [.times c 0, .times c 1]] ++
  if κ = 1 then [] else
    [(List.finRange (5 * 256)).map .xi ++ (List.finRange (6 * 256)).map .r ++ (List.finRange (5 * 256)).map .short,
      (List.finRange (6 * 256)).map (.form 0), (List.finRange (6 * 256)).map (.form 1), (List.finRange (6 * 256)).map (.form 2),
      (List.finRange (6 * 256)).map .e]
/-- The kept shows in the order of their rounds. -/
def keptList (κ : ℕ) : List Kept := (keptRounds κ).flatten
/-- The shows of one group: one opened for each bit, trit, candidate, coefficient of `D` and character test, and one for each
kept value. The count reads no opened value: 136,408 with two lanes or more, and 120,484 with one. -/
def shows (κ : ℕ) : ℕ := bitList.length + tritList.length + cands.length + 6 * 256 + testList.length + (keptList κ).length
/-- The places of one group's tape: its fresh random sharings, then its masks. -/
def size (κ : ℕ) : ℕ := freshList.length + (keptList κ).length
/-- The fresh random sharing at a place of a group's tape. -/
def fresh {S : Type} (τ : ℕ → S) (p : Fresh) : S := τ (freshList.idxOf p)
/-- The mask of a kept show on a group's tape. -/
def mask {S : Type} (κ : ℕ) (τ : ℕ → S) (k : Kept) : S := τ (freshList.length + (keptList κ).idxOf k)
/-- `B` tapes are cut into parts of the given lengths and joined part by part, in each part tape by tape. This is where place
`i` of tape `b` goes. A place past the parts goes past the joined tape. -/
def spot (B b : ℕ) : List ℕ → ℕ → ℕ
  | [], i => i
  | n :: l, i => if i < n then b * n + i else B * n + spot B b l (i - n)
/-- The place on the tape of a batch of `B` groups of place `i` of group `b`. The parts are the fresh values and the masks of
each round. The places below `size κ` of the `B` groups go one to one onto the places below `B · size κ` (`unplace_place` and
`place_unplace` in `GyreHelped.Engine.Proof.Circuit.Places`). -/
def place (κ B b i : ℕ) : ℕ := spot B b (freshList.length :: (keptRounds κ).map List.length) i

/-! ## Sums by public weights -/

/-- A sum `∑ᵢ xᵢ wᵢ + y + c` of held values `xᵢ` by public lane values `wᵢ`, a held value `y` of low degree, and a public value `c`.
The bits, trits and sums of the circuit are of this kind. -/
structure Lin (κ : ℕ) (S : Type) where (terms : List (S × (Fin κ → Fq))) (held : S) (cst : Fin κ → Fq)
namespace Lin
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S]
instance : Zero (Lin κ S) := ⟨⟨[], 0, 0⟩⟩
instance : Add (Lin κ S) := ⟨fun a b => ⟨a.terms ++ b.terms, a.held + b.held, a.cst + b.cst⟩⟩
instance : SMul Fq (Lin κ S) := ⟨fun c a => ⟨a.terms.map fun t => (t.1, c • t.2), c • a.held, c • a.cst⟩⟩
instance : Sub (Lin κ S) := ⟨fun a b => a + (-1 : Fq) • b⟩
/-- A held value. -/
def ofHeld (y : S) : Lin κ S := ⟨[], y, 0⟩
/-- A public value. -/
def ofPub (c : Fin κ → Fq) : Lin κ S := ⟨[], 0, c⟩
/-- The sum of a list. -/
def total (l : List (Lin κ S)) : Lin κ S := l.foldr (· + ·) 0
/-- The sum as a show: each term is a pair of a held value and a public one. -/
def toShow (pub : (Fin κ → Fq) →ₗ[Fq] S) (a : Lin κ S) : Show S := ⟨a.terms.map fun t => (t.1, pub t.2), a.held + pub a.cst⟩
/-- The sum with one lane, where each public weight is a scalar: a held value, with no show. -/
def eval1 (pub : (Fin κ → Fq) →ₗ[Fq] S) (h : 0 < κ) (a : Lin κ S) : S :=
  (a.terms.map fun t => t.2 ⟨0, h⟩ • t.1).sum + a.held + pub a.cst
end Lin

/-! ## Building blocks -/

section Blocks
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S)
/-- A round of shows named by the entries of `l`: it asks for them in that order and gives each name its opened lanes. A round
with no show is no round. -/
def opens {P : Type} [DecidableEq P] (l : List P) (sh : P → Show S) : Circ κ S (P → Fin κ → Fq) :=
  if l = [] then .ret fun _ => 0 else .ask (l.map sh) fun o => .ret fun p => o.getD (l.idxOf p) 0
/-- The product `x y`, opened. -/
def prodShow (x y : S) : Show S := ⟨[(x, y)], 0⟩
/-- The product `x y`, kept under the mask `r`. -/
def prodKept (x y r : S) : Show S := ⟨[(x, y)], -r⟩
/-- A sum kept under the mask `r`. -/
def keepShow (x : Lin κ S) (r : S) : Show S := ⟨(x.toShow pub).pairs, (x.toShow pub).lin - r⟩
/-- The value of a sum: at one lane it is taken at once; with more lanes a show kept it under the mask `r`, and `o` are the
lanes that opened. -/
def sumVal (x : Lin κ S) (r : S) (o : Fin κ → Fq) : S := if h : κ = 1 then x.eval1 pub (by omega) else kept pub r o
/-- A bit `(a, δ)` times the weight `w`: `w (1 + a δ)/2`, where `δ = 1/β` for the root `β` of `a²`. -/
def bitLin (a : S) (δ w : Fin κ → Fq) : Lin κ S := ⟨[(a, w * 2⁻¹ * δ)], 0, w * 2⁻¹⟩
/-- A trit times the weight `w`, from `a`, the kept `a²` and the cube root `s` of `a³`: `w (a/s - a²/s²)/√-3`. -/
def tritLin (a a2 : S) (s w : Fin κ → Fq) : Lin κ S :=
  ⟨[(a, w * (sqrtMinus3 • s)⁻¹), (a2, -(w * (sqrtMinus3 • s ^ 2)⁻¹))], 0, 0⟩
/-- `w` times bit `b` of the candidate that each lane picked: one term for each candidate that some lane picked, at the first
lane that picked it, with weight zero at the lanes that picked another. -/
def pickedLin (a : BitPlace → S) (δ : BitPlace → Fin κ → Fq) (pick : Fin κ → Cand) (b : Fin 23) (w : Fin κ → Fq) : Lin κ S :=
  ⟨((List.finRange κ).map pick).reverse.dedup.reverse.map fun c =>
    (a (c.bit b), fun s => if pick s = c then w s * 2⁻¹ * δ (c.bit b) s else 0), 0, w * 2⁻¹⟩
end Blocks

/-- The first `n` of `c` candidates that pass, in order, or none if fewer than `n` pass. -/
def pickFirst (c n : ℕ) (pass : Fin c → Bool) : Option (Fin n → Fin c) :=
  if h : n ≤ ((List.finRange c).filter pass).length then
    some fun i => ((List.finRange c).filter pass)[i.val]'(by have := i.2; omega)
  else none
/-- The picks of each lane: a lane that is live keeps its own, and one that is void already takes those of the first live lane,
or `dflt` if no lane is live. -/
def lanePicks {κ c n : ℕ} (live : Fin κ → Bool) (own : Fin κ → Option (Fin n → Fin c)) (dflt : Fin n → Fin c) (s : Fin κ) :
    Fin n → Fin c :=
  if live s then (own s).getD dflt else (((List.finRange κ).find? live).bind own).getD dflt

/-! ## Outputs -/

/-- What the circuit leaves for one group: `ξ`, `x = D + R` and the digits `E` as held values, the mask `m` as a show that a sender
evaluates at its own point, and `D` and the void flags in the clear. -/
structure Out (κ : ℕ) (S : Type) where
  (xi : Vec 5 S) (x : Vec 6 S) (e : Vec 6 S) (m : Vec 5 (Show S)) (d : Vec 6 (Fin κ → Fq)) (void : Fin κ → Bool)
/-- The outputs read through a map of held values. -/
def Out.map {κ : ℕ} {S S' : Type} (f : S → S') (o : Out κ S) : Out κ S' :=
  ⟨f ∘ o.xi, f ∘ o.x, f ∘ o.e, fun i => (o.m i).map f, o.d, o.void⟩
/-- The values of one attempt: `ξ`, `x`, `E` and `m` modulo `q`. -/
structure Lane where (xi : Vec 5 Fq) (x : Vec 6 Fq) (e : Vec 6 Fq) (m : Vec 5 Fq)
/-- The values of lane `s`, in the clear. -/
def Out.lane {κ : ℕ} (o : Out κ (Fin κ → Fq)) (s : Fin κ) : Lane :=
  ⟨fun i => o.xi i s, fun k => o.x k s, fun k => o.e k s, fun i => (o.m i).value s⟩
/-- The hidden values of one attempt, as indices: `ξ`, `m + 292` in `[0, 576)`, `8 - m'` in `[0, 18)`, and `u`. A uniform draw gives
the law of `maskKey` (`Draws`). -/
abbrev Draw := Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16)
/-- The hidden values `(ξ, (m, -m'), u)` of a draw. -/
def Draw.hid (δ : Draw) : Vec 5 Fq × Pair × Vec 6 (ZMod 16) :=
  (δ.1, (fun i => -292 + ((δ.2.1 i : ℕ) : ℤ), fun k => -8 + ((δ.2.2.1 k : ℕ) : ℤ)), δ.2.2.2)
/-- The values that the hand-off of `GyreHelped.Layer` gives an attempt with the opened value `D = d` and the hidden values
of a draw: `ξ`, `x = 16 (A y - b + γ₂) + u` with `b = A m - m'`, the digits `E = (-D - w₁) mod 16` of the rounded high bits `w₁`,
and `m` modulo `q`. -/
def Draw.lane (A : Mat) (d : Vec 6 Fq) (δ : Draw) : Lane :=
  ⟨δ.hid.1, scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2,
    digits d (rounded d (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) δ.hid.2.2), modq δ.hid.2.1.1⟩

/-! ## The circuit -/

section Prepare
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S)

/-- The circuit of one group on the tape `τ`, read from place 0, for the matrix `A`. After character test `j` the helpers give its
bit the weight `step j g β₀ δ`; the design's rule is `charStep` (`prepare`), and a control takes another. -/
def prepareBy (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → S) : Circ κ S (Out κ S) := do
  let a (p : BitPlace) : S := fresh τ (.bit p)
  let ta (p : TritPlace) : S := fresh τ (.trit p)
  let tc (c : Cand) : S := fresh τ (.cand c)
  let tt (t : TestPlace) : S := fresh τ (.test t)
  let r (k : Kept) : S := mask κ τ k
  -- Round 1: the squares of bits open; the squares of trits and of the tests' coins are kept.
  let o₁ ← opens ((bitList.map Sum.inl ++ tritList.map (Sum.inr ∘ Sum.inl) ++ testList.map (Sum.inr ∘ Sum.inr) :
      List (BitPlace ⊕ TritPlace ⊕ TestPlace))) fun
    | .inl p => prodShow (a p) (a p)
    | .inr (.inl p) => prodKept (ta p) (ta p) (r (.tritSq p))
    | .inr (.inr t) => prodKept (tt t) (tt t) (r (.testSq t))
  let β (p : BitPlace) : Fin κ → Fq := fun s => sqRoot (o₁ (.inl p) s)
  let δ (p : BitPlace) : Fin κ → Fq := (β p)⁻¹
  let a2 (p : TritPlace) : S := kept pub (r (.tritSq p)) (o₁ (.inr (.inl p)))
  let tt2 (t : TestPlace) : S := kept pub (r (.testSq t)) (o₁ (.inr (.inr t)))
  let bit (p : BitPlace) (w : Fin κ → Fq) : Lin κ S := bitLin (a p) (δ p) w
  let sums (c : Cand) (h : Fin 2) : Lin κ S :=
    if h = 0 then Lin.ofPub 296 + Lin.total ((List.finRange 23).map fun b => if 13 ≤ b.val then bit (c.bit b) 1 else 0)
    else Lin.ofPub (941781 + 13) +
      Lin.total (((List.finRange 23).rotate 13).map fun b => bit (c.bit b) (if 13 ≤ b.val then 1 else -1))
  -- Round 2: the cubes of trits open; the range test's two sums and each test's `τ'² (2 a₀ + 3 β₀)` are kept.
  let o₂ ← opens ((tritList.map Sum.inl ++ (if κ = 1 then [] else cands.flatMap fun c => [Sum.inr (Sum.inl (c, 0)),
      Sum.inr (Sum.inl (c, 1))]) ++ testList.map (Sum.inr ∘ Sum.inr) : List (TritPlace ⊕ (Cand × Fin 2) ⊕ TestPlace))) fun
    | .inl p => prodShow (ta p) (a2 p)
    | .inr (.inl (c, h)) => keepShow pub (sums c h) (r (.sum c h))
    | .inr (.inr t) => prodKept (tt2 t) ((2 : Fq) • a (.test t.1 t.2) + pub ((3 : Fq) • β (.test t.1 t.2))) (r (.testA t))
  let trit (p : TritPlace) (w : Fin κ → Fq) : Lin κ S := tritLin (ta p) (a2 p) (fun s => cubeRoot (o₂ (.inl p) s)) w
  let sum (c : Cand) (h : Fin 2) : S := sumVal pub (sums c h) (r (.sum c h)) (o₂ (.inr (.inl (c, h))))
  let testA (t : TestPlace) : S := kept pub (r (.testA t)) (o₂ (.inr (.inr t)))
  -- Round 3: each candidate's coin times each sum is kept.
  let o₃ ← opens (cands.flatMap fun c => [(c, 0), (c, 1)]) fun ch => prodKept (tc ch.1) (sum ch.1 ch.2) (r (.times ch.1 ch.2))
  let times (c : Cand) (h : Fin 2) : S := kept pub (r (.times c h)) (o₃ (c, h))
  -- Round 4: the range products open, and each lane picks its candidates.
  let o₄ ← opens cands fun c => prodShow (times c 0) (times c 1)
  let early (s : Fin κ) : Bool := decide ((∃ p : BitPlace, o₁ (.inl p) s = 0 ∨ ¬ IsSquare (o₁ (.inl p) s)) ∨
    (∃ p : TritPlace, o₂ (.inl p) s = 0 ∨ ¬ ∃ y : Fq, y ^ 3 = o₂ (.inl p) s) ∨ ∃ c : Cand, o₄ c s = 0)
  let ownX (s : Fin κ) : Option (Fin (5 * 256) → Fin 1292) := pickFirst 1292 (5 * 256) fun i => !decide (IsSquare (o₄ (.inl i) s))
  let ownR (s : Fin κ) : Option (Fin (6 * 256) → Fin 1550) := pickFirst 1550 (6 * 256) fun k => !decide (IsSquare (o₄ (.inr k) s))
  let live (s : Fin κ) : Bool := !early s && (ownX s).isSome && (ownR s).isSome
  let pickX := lanePicks live ownX (Fin.castLE (by norm_num))
  let pickR := lanePicks live ownR (Fin.castLE (by norm_num))
  let xBit (i : Fin (5 * 256)) (b : Fin 23) (w : Fin κ → Fq) : Lin κ S := pickedLin a δ (fun s => .inl (pickX s i)) b w
  let rBit (k : Fin (6 * 256)) (b : Fin 23) (w : Fin κ → Fq) : Lin κ S := pickedLin a δ (fun s => .inr (pickR s k)) b w
  let mLin (i : Fin (5 * 256)) : Lin κ S := Lin.total ((List.finRange 6).map fun b => bit (.m i b) (9 * 2 ^ b.val)) +
    trit (.m i 1) 3 + trit (.m i 0) 1 + Lin.ofPub (-288)
  let vals : Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin (5 * 256) → Lin κ S
    | .inl i => Lin.total ((List.finRange 23).map fun b => xBit i b (2 ^ b.val))
    | .inr (.inl k) => Lin.total ((List.finRange 23).map fun b => rBit k b (2 ^ b.val))
    | .inr (.inr i) => Lin.total ((List.finRange 23).map fun b => if 3 ≤ b.val then xBit i b (2 ^ (b.val - 3)) else 0) +
        Lin.ofPub (-523776) - mLin i
  let vmask : Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin (5 * 256) → Kept
    | .inl i => .xi i
    | .inr (.inl k) => .r k
    | .inr (.inr i) => .short i
  -- Round 5: `ξ`, `R` and `y₀ - m` are kept.
  let o₅ ← opens ((if κ = 1 then [] else (List.finRange (5 * 256)).map Sum.inl ++
      (List.finRange (6 * 256)).map (Sum.inr ∘ Sum.inl) ++ (List.finRange (5 * 256)).map (Sum.inr ∘ Sum.inr) :
      List (Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin (5 * 256)))) fun n => keepShow pub (vals n) (r (vmask n))
  let xi (i : Fin (5 * 256)) : S := sumVal pub (vals (.inl i)) (r (.xi i)) (o₅ (.inl i))
  let R (k : Fin (6 * 256)) : S := sumVal pub (vals (.inr (.inl k))) (r (.r k)) (o₅ (.inr (.inl k)))
  let short (i : Fin (5 * 256)) : S := sumVal pub (vals (.inr (.inr i))) (r (.short i)) (o₅ (.inr (.inr i)))
  let m'Lin (k : Fin (6 * 256)) : Lin κ S := trit (.m' k 1) 3 + trit (.m' k 0) 1 + bit (.m' k) 9 + Lin.ofPub (-5)
  let uLin (k : Fin (6 * 256)) : Lin κ S := Lin.total ((List.finRange 4).map fun b => bit (.u k b) (2 ^ b.val))
  -- Round 6: `D = 16 (A (y₀ - m) + m' + γ₂) + u - R` opens.
  let o₆ ← opens (List.finRange (6 * 256)) fun k => (Lin.ofHeld ((16 : Fq) • Gyre.Circuit.matAct A short k - R k) +
    (16 : Fq) • m'Lin k + uLin k + Lin.ofPub (16 * 261888)).toShow pub
  let τ0 (k : Fin (6 * 256)) (s : Fin κ) : ℕ := theta (o₆ k s) / 2 % 64
  let θ0 (k : Fin (6 * 256)) (s : Fin κ) : ℕ := theta (o₆ k s) % 2
  let τ1 (k : Fin (6 * 256)) (s : Fin κ) : ℕ := theta (o₆ k s) / 128
  -- Rounds 7 and 8: test 0 compares bits 10 to 16 of `R` with `ϑ`, with bit 10 as the carry where `ϑ` is odd.
  let form0 (k : Fin (6 * 256)) : Lin κ S := Lin.ofPub (fun s => ((table (τ0 k s) 4 + 1 - θ0 k s : ℕ) : Fq)) +
    rBit k 10 (fun s => (θ0 k s : Fq)) +
    Lin.total ((List.finRange 6).map fun (i : Fin 6) => rBit k ⟨11 + i.val, by omega⟩ fun s => (table (τ0 k s) (column i.val) : Fq))
  let o₇ ← opens (if κ = 1 then [] else List.finRange (6 * 256)) fun k => keepShow pub (form0 k) (r (.form 0 k))
  let o₈ ← opens (List.finRange (6 * 256)) fun k => prodShow (testA (k, 0)) (sumVal pub (form0 k) (r (.form 0 k)) (o₇ k))
  let tb0 (k : Fin (6 * 256)) (w : Fin κ → Fq) : Lin κ S :=
    bitLin (a (.test k 0)) (fun s => step 0 (o₈ k s) (β (.test k 0) s) (δ (.test k 0) s)) w
  -- Rounds 9 and 10: test 1 compares bits 17 to 22 of `R` with `ϑ`, with the result of test 0 as the carry: `wrap`.
  let form1 (k : Fin (6 * 256)) : Lin κ S := Lin.ofPub (fun s => (table (τ1 k s) 4 : Fq)) + tb0 k 1 +
    Lin.total ((List.finRange 6).map fun (i : Fin 6) => rBit k ⟨17 + i.val, by omega⟩ fun s => (table (τ1 k s) (column i.val) : Fq))
  let o₉ ← opens (if κ = 1 then [] else List.finRange (6 * 256)) fun k => keepShow pub (form1 k) (r (.form 1 k))
  let o₁₀ ← opens (List.finRange (6 * 256)) fun k => prodShow (testA (k, 1)) (sumVal pub (form1 k) (r (.form 1 k)) (o₉ k))
  let tb1 (k : Fin (6 * 256)) (w : Fin κ → Fq) : Lin κ S :=
    bitLin (a (.test k 1)) (fun s => step 1 (o₁₀ k s) (β (.test k 1) s) (δ (.test k 1) s)) w
  -- Rounds 11 and 12: test 2 gives the borrow.
  let form2 (k : Fin (6 * 256)) : Lin κ S := Lin.ofPub 48140 +
    Lin.total ((List.finRange 3).map fun (i : Fin 3) => rBit k ⟨i.val, by omega⟩ (2 ^ i.val) - bit (.u k ⟨i.val, by omega⟩) (2 ^ i.val)) +
    rBit k 3 6846142 + bit (.u k 3) 3222806 - tb1 k 1
  let o₁₁ ← opens (if κ = 1 then [] else List.finRange (6 * 256)) fun k => keepShow pub (form2 k) (r (.form 2 k))
  let o₁₂ ← opens (List.finRange (6 * 256)) fun k => prodShow (testA (k, 2)) (sumVal pub (form2 k) (r (.form 2 k)) (o₁₁ k))
  let tb2 (k : Fin (6 * 256)) (w : Fin κ → Fq) : Lin κ S :=
    bitLin (a (.test k 2)) (fun s => step 2 (o₁₂ k s) (β (.test k 2) s) (δ (.test k 2) s)) w
  -- Round 13: `E = R mod 16 - u - wrap + 16 B` is kept.
  let eLin (k : Fin (6 * 256)) : Lin κ S :=
    Lin.total ((List.finRange 4).map fun (i : Fin 4) => rBit k ⟨i.val, by omega⟩ (2 ^ i.val) - bit (.u k i) (2 ^ i.val)) - tb1 k 1 + tb2 k 16
  let o₁₃ ← opens (if κ = 1 then [] else List.finRange (6 * 256)) fun k => keepShow pub (eLin k) (r (.e k))
  pure ⟨xi, fun k => pub (o₆ k) + R k, fun k => sumVal pub (eLin k) (r (.e k)) (o₁₃ k), fun i => (mLin i).toShow pub, o₆,
    fun s => !live s || decide (∃ k, o₈ k s = 0 ∨ o₁₀ k s = 0 ∨ o₁₂ k s = 0)⟩

/-- The circuit of one group, with the design's rule after the character tests. -/
def prepare (A : Mat) (τ : ℕ → S) : Circ κ S (Out κ S) := prepareBy pub (fun _ => charStep) A τ
/-- A batch of `B` groups side by side. Group `b` reads its place `i` at `place κ B b i`. -/
def groups (B : ℕ) (A : Mat) (τ : ℕ → S) : Circ κ S (Fin B → Out κ S) :=
  Circ.all B fun b => prepare pub A fun i => τ (place κ B b i)
end Prepare

/-! ## The claims -/

/-- **Natural.** A linear map of held values sends the batch to the batch on the mapped tape, with the mapped public map. With
the map to one helper's points it is what that helper computes from its own points and the opened lanes, whatever these are;
with `throughLanes` it is the batch in the clear on the lanes that the honest helpers' points give. -/
def Natural : Prop := ∀ {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (κ B : ℕ)
    (pub : (Fin κ → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S') (A : Mat) (τ : ℕ → S),
  (groups pub B A τ).map f (fun o b => (o b).map f) = groups (f ∘ₗ pub) B A (f ∘ τ)

/-- **Tables.** The forms of the character tests decide what they are meant to, in all 8,192 cases of a wrap test and all 512 of
the borrow, and none is zero. A wrap test's form is a square exactly when its six bits are greater than the threshold `τ`, or
equal to `τ` with a carry of 1, and the borrow's exactly when `R mod 16 - u - wrap < 0`. -/
def Tables : Prop :=
  (∀ τ < 64, ∀ b < 64, ∀ c < 2, wrapForm τ b c ≠ 0 ∧ (IsSquare (wrapForm τ b c) ↔ τ < b ∨ (τ = b ∧ c = 1))) ∧
  ∀ r < 16, ∀ u < 16, ∀ w < 2, borrowForm r u w ≠ 0 ∧ (IsSquare (borrowForm r u w) ↔ r < u + w)

/-- **Prepares.** Run in the clear, the batch prepares each live lane as the hand-off draws it. For any set `Λ` of lanes of a
batch there is a bijection `Θ` on pairs of a tape and a draw for each lane, which changes only the batch's own places of the
tape, such that the run on the tape of `Θ (τ, δ)` opens every show as the run on `τ` does, has its `D` and void flags, and gives
each lane of `Λ` that is live the values of its draw `δ` under its `D`. The other lanes keep their values, and for them `Θ` keeps
the draw and the lane of the group's places of the tape. So for a uniform tape, and given all that opens, the values of the
live lanes of `Λ` are those of fresh uniform draws. -/
def Prepares : Prop := ∀ (κ B : ℕ) (A : Mat) (Λ : Finset (Fin B × Fin κ)),
  ∃ Θ : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw) ≃ (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw),
    (∀ x i, B * size κ ≤ i → (Θ x).1 i = x.1 i) ∧
    ∀ τ δ, let c := groups LinearMap.id B A τ; let c' := groups LinearMap.id B A (Θ (τ, δ)).1
      c'.opened = c.opened ∧ ∀ b, (c'.run.2 b).d = (c.run.2 b).d ∧ (c'.run.2 b).void = (c.run.2 b).void ∧
        ∀ s, ((c'.run.2 b).lane s = if (b, s) ∈ Λ ∧ (c.run.2 b).void s = false
            then (δ (b, s)).lane A (fun k => (c.run.2 b).d k s) else (c.run.2 b).lane s) ∧
          ((b, s) ∉ Λ ∨ (c.run.2 b).void s = true →
            (Θ (τ, δ)).2 (b, s) = δ (b, s) ∧ ∀ i < size κ, (Θ (τ, δ)).1 (place κ B b i) s = τ (place κ B b i) s)

/-- **Counts.** The batch asks `B · shows κ` shows along every path, whatever opens. -/
def Counts : Prop := ∀ {S : Type} [AddCommGroup S] [Module Fq S] (κ B : ℕ) (pub : (Fin κ → Fq) →ₗ[Fq] S) (A : Mat)
  (τ : ℕ → S), (groups pub B A τ).Asks (B * shows κ)

/-- **Reads.** The batch reads its tape only at its own places, below `B · size κ`. -/
def Reads : Prop := ∀ {S : Type} [AddCommGroup S] [Module Fq S] (κ B : ℕ) (pub : (Fin κ → Fq) →ₗ[Fq] S) (A : Mat)
  (τ τ' : ℕ → S), (∀ i < B * size κ, τ i = τ' i) → groups pub B A τ = groups pub B A τ'

/-- **Degrees.** On polynomials, with a tape of degree at most `D` at the batch's places and `κ - 1 ≤ D`, every result of the batch,
along any answers, holds `ξ`, `x` and `E` of degree at most `D`, and a mask `m` whose value has degree at most `D + κ - 1`. So the
honest helpers' points of the outputs lie on polynomials of these degrees, whatever opens. -/
def Degrees : Prop := ∀ (κ B D : ℕ) (A : Mat) (τ : ℕ → Polynomial Fq), κ - 1 ≤ D → (∀ i < B * size κ, (τ i).natDegree ≤ D) →
  (groups (lanePoly κ) B A τ).Results fun o => ∀ b, (∀ i, ((o b).xi i).natDegree ≤ D) ∧ (∀ k, ((o b).x k).natDegree ≤ D) ∧
    (∀ k, ((o b).e k).natDegree ≤ D) ∧ ∀ i, ((o b).m i).value.natDegree ≤ D + κ - 1

/-- **Live.** For every matrix, some tape makes every lane of a batch live in the clear. -/
def Live : Prop := ∀ (κ B : ℕ) (A : Mat), ∃ τ : ℕ → Fin κ → Fq, ∀ b s, ((groups LinearMap.id B A τ).run.2 b).void s = false

/-- **Draws.** A uniform draw gives the hidden values with the law that the hand-off of `GyreHelped.Layer` draws: `ξ` and `u`
uniform, and `(m, -m')` by `maskKey`. -/
def Draws : Prop := (unif Draw).map Draw.hid = do
  let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (xi, e, u)
end Circuit
end GyreHelped.Engine
