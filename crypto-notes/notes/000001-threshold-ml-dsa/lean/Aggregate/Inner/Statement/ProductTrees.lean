import Aggregate.Inner.Statement.Basics
/-! # Round forms, product trees and the bottom layer of the inner proof

This module writes the round forms Plain, Poly_d, EqR_d, EqDiff, End2 and End4 of section 1 of specs/aggregate-inner-proof.md as interactive protocols, each of
which takes the running claim and returns the new claim with its
draws. It builds on them Dense, which takes a claim on the roots of product trees down to their leaves, and Bottom,
which ends with a bit claim and a table claim. The arithmetic table (steps R2 and R6 of section 6) and the link
(section 7) use these two. For Dense, for Dense with the caller's draw in its last round, for Bottom and for the two
run together, it states that a false claim stays false but for a bounded chance in each round. As controls, it states
that no such bound holds for Dense, in both forms, or for Bottom when they start from a true claim. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Trees

variable {E : Type} [Field E] [Fintype E]

/-- The round form Plain. The prover sends `(c0, c2)`, the verifier draws `y`, and the new claim is c0 + y (claim + c2 + y
c2). The result is the new claim together with `y`. -/
noncomputable def plainRound (claim : E) : Prot (E × E) :=
  send (E × E) fun c => draw E fun y => ret (c.1 + y * (claim + c.2 + y * c.2), y)

/-- The round form Poly_d. The prover sends c0 and the `d - 1` coefficients c2 to cd, where `c.2 i` is the coefficient of
degree i + 2, and the verifier draws `y`. The linear coefficient is claim + c2 + ... + cd, and the new claim, returned
with `y`, is the polynomial of these coefficients at `y`. -/
noncomputable def polyRound (d : ℕ) (claim : E) : Prot (E × E) :=
  send (E × (Fin (d - 1) → E)) fun c => draw E fun y =>
    ret (c.1 + (claim + ∑ i, c.2 i) * y + ∑ i, c.2 i * y ^ ((i : ℕ) + 2), y)

/-- The round form EqR_d at the coordinate `p`. The prover sends `d` values, where `c i` is the coefficient of degree i +
1, and the verifier draws `y`. The new claim, returned with `y`, is claim + p (sum over i < d of `c i`) + the sum over
i < d of `c i` y^(i + 1). -/
noncomputable def eqRound (d : ℕ) (p claim : E) : Prot (E × E) :=
  send (Fin d → E) fun c => draw E fun y =>
    ret (claim + p * ∑ i, c i + ∑ i, c i * y ^ ((i : ℕ) + 1), y)

/-- The round form EqDiff at the coordinate `p`. The prover sends `(d0, d1)`, the verifier draws `y`, and the new claim is
claim + p d0 + y (d0 + d1 + y d1). The result is the new claim together with `y`. -/
noncomputable def eqRoundDiff (p claim : E) : Prot (E × E) :=
  send (E × E) fun c => draw E fun y => ret (claim + p * c.1 + y * (c.1 + c.2 + y * c.2), y)

/-- The round form End2. The prover sends `(a, b)`, the verifier draws `y` and requires a b = claim. The new claim,
returned with `y`, is a + y (a + b). -/
noncomputable def layerEnd2 (claim : E) : Prot (E × E) :=
  send (E × E) fun v => draw E fun y => check (v.1 * v.2 = claim) (ret (v.1 + y * (v.1 + v.2), y))

/-- The round form End4. The prover sends v_0 to v_3, the verifier draws the pair `(y0, y1)` and requires v_0 v_1 v_2 v_3
= claim. The new claim, returned with the pair, is the sum over j < 4 of eq((y0, y1), j) v_j. -/
noncomputable def layerEnd4 (claim : E) : Prot (E × (Fin 2 → E)) :=
  send (Fin 4 → E) fun v => draw (Fin 2 → E) fun y =>
    check (v 0 * v 1 * v 2 * v 3 = claim) (ret (∑ j : Fin 4, eqv 2 (point y) j * v j, y))

/-- Runs `round` once for each coordinate in the given list, in list order. Each run takes the current value of its
coordinate and the running claim, and its draw then replaces that coordinate. With `round` equal to `eqRound d` and
all coordinates listed from the highest down to 0, this is the run of EqR_d over a point in section 1 of specs/aggregate-inner-proof.md. -/
noncomputable def overCoords (round : E → E → Prot (E × E)) :
    List ℕ → E × (ℕ → E) → Prot (E × (ℕ → E))
  | [], st => ret st
  | k :: ks, st => (round (st.2 k) st.1).bind fun o =>
      overCoords round ks (o.1, Function.update st.2 k o.2)

/-- Runs `n` Plain rounds in a row from `claim`. Round i puts its draw at coordinate i of a point that starts at zero, so
coordinate 0 is drawn first. The result is the final claim and that point. -/
noncomputable def plainRounds (n : ℕ) (claim : E) : Prot (E × (ℕ → E)) :=
  overCoords (fun _ => plainRound) (List.range n) (claim, fun _ => 0)

/-- The layers of Dense of height `h`, from the top, each given as log2 of its arity. There are `h % 2` layers of arity 2
first, then `h / 2` layers of arity 4. -/
def layers (h : ℕ) : List ℕ := List.replicate (h % 2) 1 ++ List.replicate (h / 2) 2

/-- The coordinates that one layer of Dense binds, in order, when the point holds `row` at 0 to `nr - 1` and `pos` from
`nr` on. The order is row coordinates `nr - 1` down to 3, then the `np` position coordinates rising, then row
coordinates 2, 1 and 0. -/
def layerCoords (nr np : ℕ) : List ℕ :=
  (List.range (nr - 3)).reverse.map (· + 3) ++ (List.range np).map (nr + ·) ++ [2, 1, 0]

/-- Puts `a` new draws at the front of `pos`. Coordinates below `nr` keep their value, coordinates `nr` to `nr + a - 1`
take `y 0` to `y (a - 1)`, and the old position coordinates move up by `a`. -/
def shiftIn (nr a : ℕ) (pt : ℕ → E) (y : ℕ → E) : ℕ → E :=
  fun k => if k < nr then pt k else if k < nr + a then y (k - nr) else pt (k - a)

/-- One layer of Dense, of arity 2^a with `a` equal to 1 or 2, from a claim on the upper level, which has `np` position
coordinates. It runs EqR of that arity over `layerCoords nr np`, then End2 if `a = 1` and End4 otherwise. The draws of
the end round enter the position at its front through `shiftIn`. -/
noncomputable def layer (nr np a : ℕ) (st : E × (ℕ → E)) : Prot (E × (ℕ → E)) :=
  (overCoords (eqRound (2 ^ a)) (layerCoords nr np) st).bind fun o =>
    if a = 1 then (layerEnd2 o.1).map fun e => (e.1, shiftIn nr 1 o.2 fun _ => e.2)
    else (layerEnd4 o.1).map fun e => (e.1, shiftIn nr 2 o.2 (point e.2))

/-- Runs a list of Dense layers in order from the top. The first layer has `np` position coordinates, and each layer adds
its log2 arity to that count for the next. -/
noncomputable def layersFrom (nr : ℕ) : List ℕ → ℕ → E × (ℕ → E) → Prot (E × (ℕ → E))
  | [], _, st => ret st
  | a :: as, np, st => (layer nr np a st).bind fun o => layersFrom nr as (np + a) o

/-- Dense(h; row, pos) of section 1 of specs/aggregate-inner-proof.md: product trees of height `h`, one for each row
index. The state's point holds `row` in its first `nr` coordinates and `pos` in the next `np`. It takes a claim on the
roots to a claim on the leaves, with `pos` gaining `h` low coordinates. -/
noncomputable def dense (nr np h : ℕ) (st : E × (ℕ → E)) : Prot (E × (ℕ → E)) :=
  layersFrom nr (layers h) np st

/-- Dense of height `h` at least 2, in which the caller's next draw, from `C`, is made in the same round as the draws of
the last End4. It runs Dense of height `h - 2`, then EqR_4 over the last layer's coordinates, then one node that draws
the End4 pair together with the value in `C`. Step R2 of section 6 of specs/aggregate-inner-proof.md draws its `lb`
in this way. -/
noncomputable def denseWith (C : Type) [Fintype C] [Nonempty C] (nr np h : ℕ) (st : E × (ℕ → E)) :
    Prot ((E × (ℕ → E)) × C) :=
  (dense nr np (h - 2) st).bind fun s =>
  (overCoords (eqRound 4) (layerCoords nr (np + (h - 2))) s).bind fun o =>
  send (Fin 4 → E) fun v => draw ((Fin 2 → E) × C) fun y =>
    check (v 0 * v 1 * v 2 * v 3 = o.1)
      (ret ((∑ j : Fin 4, eqv 2 (point y.1) j * v j, shiftIn nr 2 o.2 (point y.1)), y.2))

/-- The multilinear extension of a table `T` with 2^`nr` rows and 2^`np` positions at the point `pt`. The point holds the
row coordinates at 0 to `nr` - 1 and the position coordinates from `nr` on. -/
def ext2 (nr np : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ nr), ∑ p ∈ range (2 ^ np), eqv nr pt i * eqv np (fun k => pt (nr + k)) p * T i p

/-- The level above a layer of arity 2^`a` in the product trees. The node at row `i` and position `p` is the product of
the entries of `T` at row `i` and positions 2^`a` p + j for j < 2^`a`. -/
def up (a : ℕ) (T : ℕ → ℕ → E) : ℕ → ℕ → E := fun i p => ∏ j ∈ range (2 ^ a), T i (2 ^ a * p + j)

/-- Level `h` of the product trees over the table `T`, one tree for each row. It applies `up` through the layers of
`layers h`, so the binary layer, if there is one, sits at the top and the layers of arity 4 lie below it. -/
def top (h : ℕ) (T : ℕ → ℕ → E) : ℕ → ℕ → E := (layers h).foldr up T

/-- The nibble node `t` of word `j` in row `i`, as Bottom defines its leaves. It is the product over b < 4 of `H` (64 j +
4 t + b) where bit 4 t + b of that word is set, and of 1 where it is clear. Here `data j i l` is bit `l` of word `j`
of row `i`. -/
def nibble (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) (i j t : ℕ) : E :=
  ∏ b ∈ range 4, if data j i (4 * t + b) then H (64 * j + 4 * t + b) else 1

/-- The nibble level as a table with rows `i` and positions t + 16 j, where `t` is the nibble and `j` the word. So the
position has 4 nibble coordinates, then the word coordinates, as Bottom expects. -/
def nibbles (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) : ℕ → ℕ → E :=
  fun i p => nibble data H i (p / 16) (p % 16)

/-- What Bottom hands on. The fields `row`, `word`, `bit` and `value` are the three points and the value of the bit claim.
The fields `rb`, `tp` and `rt` are the three points of the table claim, and `dv` is its value. -/
structure BotOut (E : Type) where
  (row word bit : ℕ → E)
  value : E
  (rb tp rt : ℕ → E)
  dv : E

/-- Bottom(w; row, pos) of section 1 of specs/aggregate-inner-proof.md, from a claim on the nibble level. The state's
point holds `row` in its first `nr` coordinates, then 4 nibble and `w` word coordinates of `pos`. It runs steps 1 to 6
there and returns the bit claim and the table claim, with `tp` the input `pos`, `rt` equal to nib followed by word,
and `dv` the value that the prover sent in step 2. -/
noncomputable def bot (nr w : ℕ) (st : E × (ℕ → E)) : Prot (BotOut E) :=
  (plainRounds (w + 8) (st.1 + 1)).bind fun o =>
  let r := o.2
  let rb := r
  let nib : ℕ → E := fun k => if k < 3 then r (w + 5 + k) else r 4
  let word : ℕ → E := fun k => r (5 + k)
  let row := st.2
  send (E × E) fun dm => check (dm.2 * dm.1 = o.1) <|
  let k := nr + w + 4
  let g := nr - 3
  let m := nr + w - 5
  let p : ℕ → E := fun i =>
    if i < g then row (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4))
    else row (i - (m + 6))
  (overCoords eqRoundDiff (List.range k) (dm.2 + ∏ b ∈ range 4, (1 + rb b), p)).bind fun a =>
  (layerEnd2 a.1).bind fun e =>
  (overCoords eqRoundDiff (List.range k) (e.1, a.2)).bind fun c =>
  send (Fin 4 → E) fun x =>
  let f : Fin 4 → E := fun b => 1 + rb b + rb b * x b
  check (e.2 * (f 0 * f 1 + f 2 * f 3) = c.1 + f 0 * f 1) <|
  draw (Fin 2 → E) fun ν =>
  let q := c.2
  ret ⟨fun t => if t < 3 then q (m + 6 + t) else q (t - 3),
    fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    fun t => if t < 2 then point ν t else q (m + (t - 2)),
    ∑ b : Fin 4, eqv 2 (point ν) b * x b,
    rb, fun t => st.2 (nr + t), fun t => if t < 4 then nib t else word (t - 4), dm.1⟩

/-- The bit claim of Bottom holds for `data` with 2^`nr` rows and 2^`w` words. It states that the sum of eq(`row`, i)
eq(`word`, j) eq(`bit`, l) over the set bits l of word j of row i equals `value`. -/
def BotOut.BitHolds (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (o : BotOut E) : Prop :=
  ∑ i ∈ range (2 ^ nr), ∑ j ∈ range (2 ^ w), ∑ l ∈ range 64,
    eqv nr o.row i * eqv w o.word j * eqv 6 o.bit l * (if data j i l then 1 else 0) = o.value

/-- The table claim of Bottom holds for the leaf table `H`. It says that the sum over x < 2^(w + 4) of eq(tp, x) eq(rt, x)
times the product over b < 4 of (1 + rb_b H(4 x + b)) equals `dv`. -/
def BotOut.TableHolds (w : ℕ) (H : ℕ → E) (o : BotOut E) : Prop :=
  ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) o.tp x * eqv (w + 4) o.rt x *
    ∏ b ∈ range 4, (1 + o.rb b * H (4 * x + b)) = o.dv

/-- Dense from the roots down to the nibble level, then Bottom on its output with no reordering of coordinates, as step R6
of section 6 of specs/aggregate-inner-proof.md runs them. The roots have `np` position coordinates and the nibble
level has `w + 4`, so Dense has height `w + 4 - np`. -/
noncomputable def tree4 (nr np w : ℕ) (st : E × (ℕ → E)) : Prot (BotOut E) :=
  (dense nr np (w + 4 - np) st).bind (bot nr w)

/-- Dense keeps a false claim false, over any finite field of characteristic 2. Assume `nr` is at least 3 and κ is at
least 4/|E|. If the claim differs from the extension of level `h` of the trees over `T` at the given point, then
`dense` is doomed at κ against ending with a true claim on level 0. -/
def DenseStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr np h : ℕ) (κ : ℚ) (T : ℕ → ℕ → E)
    (st : E × (ℕ → E)), 3 ≤ nr → 4 / (Fintype.card E : ℚ) ≤ κ →
    st.1 ≠ ext2 nr np (top h T) st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = ext2 nr (np + h) T o.2) (dense nr np h st)

/-- Dense with the caller's draws taken in its last round keeps a false claim from reaching the relation `R`. Assume `nr`
is at least 3, `h` is at least 2, κ is at least 4/|E| and at least 2/|E| + ε with ε nonnegative. Assume also that for
every output whose claim on level 0 is false, the caller's draw satisfies `R` with chance at most ε. Then a false
claim on level `h` makes `denseWith` doomed at κ against `R`. -/
def DenseWithStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (C : Type) [Fintype C] [Nonempty C]
    (nr np h : ℕ) (κ ε : ℚ) (T : ℕ → ℕ → E) (R : E × (ℕ → E) → C → Prop) (st : E × (ℕ → E)),
    3 ≤ nr → 2 ≤ h → 4 / (Fintype.card E : ℚ) ≤ κ → 0 ≤ ε → 2 / (Fintype.card E : ℚ) + ε ≤ κ →
    (∀ o, o.1 ≠ ext2 nr (np + h) T o.2 → Compressed.chance {c | R o c} ≤ ε) →
    st.1 ≠ ext2 nr np (top h T) st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => R o.1 o.2) (denseWith C nr np h st)

/-- Bottom keeps a false claim on the nibble level false, with each round of degree 2 at most. Assume `nr` is at least 3,
`w` is at least 2 and κ is at least 2/|E|. If the claim differs from the extension of `nibbles data H` at the given
point, then `bot` is doomed at κ against both its bit claim and its table claim holding. -/
def BotStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr w : ℕ) (κ : ℚ) (data : ℕ → ℕ → ℕ → Bool)
    (H : ℕ → E) (st : E × (ℕ → E)), 3 ≤ nr → 2 ≤ w → 2 / (Fintype.card E : ℚ) ≤ κ →
    st.1 ≠ ext2 nr (w + 4) (nibbles data H) st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => o.BitHolds nr w data ∧ o.TableHolds w H) (bot nr w st)

/-- Dense from the roots down to the nibble level, followed by Bottom, keeps a false claim false. Assume `nr` is at least
3, `w` is at least 2, `np` is at most `w` + 4 and κ is at least 4/|E|. If the claim on the roots differs from the
extension of level `w` + 4 - `np` over `nibbles data H`, then `tree4` is doomed at κ against both final claims
holding. -/
def Tree4Stmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr np w : ℕ) (κ : ℚ) (data : ℕ → ℕ → ℕ → Bool)
    (H : ℕ → E) (st : E × (ℕ → E)), 3 ≤ nr → 2 ≤ w → np ≤ w + 4 → 4 / (Fintype.card E : ℚ) ≤ κ →
    st.1 ≠ ext2 nr np (top (w + 4 - np) (nibbles data H)) st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => o.BitHolds nr w data ∧ o.TableHolds w H) (tree4 nr np w st)

/-- The control for Dense: a true claim passes each round and ends true. Assume `nr` is at least 3, δ lies in [0, 1), and
the starting claim equals the extension of level `h` of the trees over `T` at the point. Then `dense` is not doomed at
δ against a true claim on level 0. The same holds for `denseWith` when `h` is at least 2. -/
def DenseLiveStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (C : Type) [Fintype C] [Nonempty C]
    (nr np h : ℕ) (δ : ℚ) (T : ℕ → ℕ → E) (st : E × (ℕ → E)), 3 ≤ nr → 0 ≤ δ → δ < 1 →
    st.1 = ext2 nr np (top h T) st.2 →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = ext2 nr (np + h) T o.2) (dense nr np h st) ∧
      (2 ≤ h → ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1.1 = ext2 nr (np + h) T o.1.2)
        (denseWith C nr np h st))

/-- The control for Bottom: from a true claim on the nibble level, with `nr` at least 3, `w` at least 2 and δ in [0, 1 -
1/|E|), `bot` is not doomed at δ. Its outcome is that both claims hold and that 1 + `tp` k + `rt` k is nonzero for
each k < `w` + 4, the values that step 8 of section 7 divides by. The bound on δ allows for the chance 1/|E| that a
round of step 1 draws a value where this fails. -/
def BotLiveStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr w : ℕ) (δ : ℚ) (data : ℕ → ℕ → ℕ → Bool)
    (H : ℕ → E) (st : E × (ℕ → E)), 3 ≤ nr → 2 ≤ w → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
    st.1 = ext2 nr (w + 4) (nibbles data H) st.2 →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.BitHolds nr w data ∧ o.TableHolds w H ∧
      ∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) (bot nr w st)

end Aggregate.Iop.Inner.Trees
