import Aggregate.Flat.Statement.Rounds
import Aggregate.Inner.Statement.Link
import Aggregate.Inner.Statement.Opening

/-!
# Flat aggregates on registered keys: the product trees

Each row has fourteen sums, which are the exponents of random bases. One tree checks them bit by bit. Its leaves lie on
four sides: the planes of the slots, the entries of the second table, the records in these entries, and nothing. The
leaves of the entries are powers of 24 bases a place, and a second tree checks those from the bits of their exponents.
-/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Iop.Inner.Open (ext)
export Aggregate.Bottom (bottom many denseSteps fourSteps bottomSteps)
export Aggregate.Flat (OnBlock)
open Classical Finset Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Flat (cat)
open Aggregate.Iop.Inner.XLink (sqrt)

/-! ## The exponents -/

/-- What the trees read: log2 of the rows and of the nodes on a side, the claimed sums `V y t`, the exponents of the
planes by leaf, and for each place the coordinates of its four blocks. Places below `2^(hx+4)` serve entries, and the
next `2^hx` serve records. -/
structure Rows where
  (r hx : ℕ)
  (V planes : ℕ → ℕ → ℕ)
  block : ℕ → ℕ → ℕ → ℕ

/-- Base `g`: its block, the field that it serves, its first generator, the degree and the bits of a coordinate. -/
def base (g : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := if g < 9 then (0, g, 0, 9, 23) else (1 + (g - 9) % 3, (g - 9) / 3, 9, 5, 41)
/-- The count of bits that take a power of base `g`, and the bit that takes the power `2^a`. -/
def bits (g : ℕ) : ℕ := if g < 9 then 23 else if (g - 9) % 3 = 2 then 13 else 14
@[inherit_doc bits]
def bitAt (g a : ℕ) : ℕ := if g < 9 then 23 * g + a else 207 + 41 * ((g - 9) / 3) + 14 * ((g - 9) % 3) + a
/-- The base and the power of bit `k`. -/
def baseOf (k : ℕ) : ℕ × ℕ :=
  if k < 207 then (k / 23, k % 23) else (9 + 3 * ((k - 207) / 41) + (k - 207) % 41 / 14, (k - 207) % 41 % 14)
/-- The generator that coordinate `u` of base `g` raises, once or twice. -/
def generator (g u : ℕ) : ℕ × ℕ :=
  let b := base g
  if u + b.2.1 < b.2.2.2.1 then (b.2.2.1 + u + b.2.1, 1) else (b.2.2.1 + u + b.2.1 - b.2.2.2.1, 2)
/-- The exponent of generator `t` at bit `k` of a record: a bit of a remainder, or of a quotient times the modulus. -/
def record (k t : ℕ) : ℕ :=
  let f := if t < 9 then (23 * t, 23, 448 + 35 * t, 35, 8380417) else (207 + 41 * (t - 9), 41, 763 + 26 * (t - 9), 26, 2 ^ 41 - 1318911)
  if f.1 ≤ k ∧ k < f.1 + f.2.1 then 2 ^ (k - f.1)
  else if f.2.2.1 ≤ k ∧ k < f.2.2.1 + f.2.2.2.1 then f.2.2.2.2 * 2 ^ (k - f.2.2.1) else 0

namespace Rows
variable (o : Rows)
/-- The exponent of generator `t` in base `g` at place `x`, and at bit `k` of that place's fields. -/
def inBase (x g t : ℕ) : ℕ :=
  ∑ u ∈ range (base g).2.2.2.1, if (generator g u).1 = t then (generator g u).2 * o.block x (base g).1 u else 0
@[inherit_doc inBase]
def field (x k t : ℕ) : ℕ := if k < 412 then 2 ^ (baseOf k).2 * o.inBase x (baseOf k).1 t else 0
/-- The exponent of generator `t` at bit `b` of word `loc` in node `xh` of side `sd`. -/
def power (sd xh loc b t : ℕ) : ℕ :=
  if sd = 0 then o.planes (64 * loc + b) t
  else if sd = 1 ∧ loc < 112 then o.field (loc % 16 + 16 * xh) (b + 64 * (loc / 16)) t
  else if sd = 1 ∧ loc < 128 then o.field (2 ^ (o.hx + 4) + xh) (b + 64 * (loc % 16)) t
  else if sd = 2 ∧ loc < 16 then record (b + 64 * loc) t else 0
/-- That bit in row `y`, for slots `z` and entries `c`. -/
def bit (z c : ℕ → ℕ → W) (sd xh loc y b : ℕ) : Bool :=
  let y₀ := xh + 2 ^ o.hx * y
  if sd = 0 then (z (y₀ / 16 + 2 ^ (o.r + o.hx - 4) * (loc % 4)) (7168 + 16 * (loc / 4) + y₀ % 16)).getLsbD b
  else if sd = 1 ∧ loc < 128 then (c (loc % 16 + 16 * y₀) (loc / 16)).getLsbD b
  else if sd = 2 ∧ loc < 16 then (c (loc + 16 * y₀) 7).getLsbD b else false
/-- The sum of the exponents at the set bits of a node. -/
def node (z c : ℕ → ℕ → W) (sd xh y t : ℕ) : ℕ :=
  ∑ loc ∈ range 256, ∑ b ∈ range 64, if o.bit z c sd xh loc y b then o.power sd xh loc b t else 0
/-- The claimed sums are those of the entries, and each record holds the sums of its planes. -/
def Summed (z c : ℕ → ℕ → W) : Prop := ∀ y < 2 ^ o.r, ∀ t < 14,
  o.V y t = ∑ xh ∈ range (2 ^ o.hx), o.node z c 1 xh y t ∧ ∀ xh < 2 ^ o.hx, o.node z c 0 xh y t = o.node z c 2 xh y t
end Rows

/-! ## Rounds -/

variable {E : Type} [Field E] [Fintype E]

/-- Rounds of degree 4 on `k` and then `ks`, where a value from `A` comes in the message of the first. -/
def headed {A S : Type} (k : ℕ) (ks : List ℕ) (ok : A → Prop) (c : A → E) (p : ℕ → E) (next : A → E × (ℕ → E) → Prot S) :
    Prot S :=
  send (A × (Fin 4 → E)) fun m => check (ok m.1) <| draw E fun y =>
  (overCoords (eqRound 4) ks (c m.1 + p k * ∑ i, m.2 i + ∑ i, m.2 i * y ^ ((i : ℕ) + 1), Function.update p k y)).bind (next m.1)

/-- The claim on the leaves with its two points merged, and the end of the rounds on it: four leaves, joined. -/
def merged (w : ℕ) (o : BotOut E) : E × (ℕ → E) :=
  (o.dv / ∏ k ∈ range (w + 4), (1 + o.tp k + o.rt k), fun k => o.tp k * o.rt k / (1 + o.tp k + o.rt k))
@[inherit_doc merged]
def four (o : BotOut E) (s : E × (ℕ → E)) : Prot (E × (ℕ → E)) :=
  send (Fin 4 → E) fun h => check (∏ b : Fin 4, (1 + o.rb b * h b) = s.1) <| draw (Fin 2 → E) fun y =>
  ret (∑ b : Fin 4, eqv 2 (point y) b * h b, cat 2 (point y) s.2)
/-- No coordinate is a pole of the merge. -/
def Apart (w : ℕ) (o : BotOut E) : Prop := ∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0

namespace Rows
variable (o : Rows) (η : ℕ → E)
/-- The product of the generators from `a` on, `n` of them, to the powers `f`. -/
def raise (a n : ℕ) (f : ℕ → ℕ) : E := ∏ t ∈ range n, η (a + t) ^ f (a + t)
/-- The exponents at leaf `l`. -/
def leaf (l : ℕ) : ℕ → ℕ := o.power (l / 2 ^ (o.hx + 14)) (l / 2 ^ 14 % 2 ^ o.hx) (l / 64 % 256) (l % 64)
/-- The two tables of leaves. The first is written without the side of the entries, which the tree of powers gives. -/
def first (l : ℕ) : E :=
  if l < 2 ^ (o.hx + 14) then raise η 0 9 (o.leaf l) else if l < 2 * 2 ^ (o.hx + 14) then 1 else raise η 0 14 (o.leaf l)
@[inherit_doc first]
def second (l : ℕ) : E := if l < 2 ^ (o.hx + 14) then raise η 9 5 (o.leaf l) else 1

/-- The weight of base `g` at place `x` in the `a`-th value, for the point `pt` on the leaves. -/
def twist (pt : ℕ → E) (a x g : ℕ) : E :=
  let q (k : ℕ) := sqrt^[a] (pt k)
  if g < 24 ∧ a < bits g then
    if x < 2 ^ (o.hx + 4) then eqv 9 (cat 6 q (drop 10 q)) (bitAt g a) * eqv (o.hx + 4) (cat 4 (drop 6 q) (drop 14 q)) x
    else if x < 2 ^ (o.hx + 4) + 2 ^ o.hx then
      q 10 * q 11 * q 12 * eqv 10 q (bitAt g a) * eqv o.hx (drop 14 q) (x - 2 ^ (o.hx + 4))
    else 0
  else 0
/-- Bit `l` of word `j` at place `x` in the tree of powers, and the leaves of that tree. -/
def digit (j x l : ℕ) : Bool :=
  let b := base (j / 4)
  j < 96 && x < 2 ^ (o.hx + 4) + 2 ^ o.hx &&
    (∑ u ∈ range b.2.2.2.1, o.block x b.1 u * 2 ^ (b.2.2.2.2 * u)).testBit (64 * (j % 4) + l)
@[inherit_doc digit]
def square (l : ℕ) : E :=
  let b := base (l / 256)
  let u := l % 256 / b.2.2.2.2
  if l < 24 * 256 ∧ u < b.2.2.2.1 then
    (η (generator (l / 256) u).1 ^ (generator (l / 256) u).2) ^ 2 ^ (l % 256 % b.2.2.2.2) else 1

/-- The tree of powers, for the claim `s` that the two tables of leaves multiply to a value at a point. -/
def powers (s : E × (ℕ → E)) : Prot Unit :=
  let e := o.hx + 4
  send (Fin 23 → E) fun ya =>
  check (s.1 = (ext (o.hx + 16) (o.first η) s.2 + eqv 2 (drop (o.hx + 14) s.2) 1 * (1 + s.2 13) *
    ∑ a : Fin 23, ya a ^ 2 ^ a.val) * ext (o.hx + 16) (o.second η) s.2) <|
  draw E fun lt => (plainRounds (e + 6) (∑ a : Fin 23, lt ^ a.val * ya a)).bind fun t =>
  headed e (layerCoords (e + 1) 5).tail
    (fun vb : E => t.1 = ext2 (e + 1) 5 (fun x g => ∑ a ∈ range 23, lt ^ a * o.twist s.2 a x g) t.2 * (vb + 1)) id t.2
    fun _ c => (layerEnd4 c.1).bind fun d =>
  (layersFrom (e + 1) [2, 2] 7 (d.1, shiftIn (e + 1) 2 c.2 (point d.2))).bind fun n =>
  (bottom (e + 1) 7 n).bind fun b => check (b.BitHolds (e + 1) 7 o.digit ∧ Apart 7 b) <|
  (overCoords (eqRound 4) (List.range 11) (merged 7 b)).bind fun s => (four b s).bind fun v =>
  check (v.1 = ext 13 (square η) v.2) (ret ())
end Rows

/-- A claim on the bits of the entries, at points on entries, words and bits. -/
structure OnEntries (E : Type) where
  (entry word bit : ℕ → E)
  val : E
/-- The claim is true of `2^m` entries of eight words. -/
def OnEntries.Holds (m : ℕ) (c : ℕ → ℕ → W) (x : OnEntries E) : Prop :=
  ∑ i ∈ range (2 ^ m), ∑ j ∈ range 8, ∑ b ∈ range 64,
    eqv m x.entry i * eqv 3 x.word j * eqv 6 x.bit b * (if (c i j).getLsbD b then 1 else 0) = x.val

/-- The trees, from the nonce of `g` bits on. They leave a claim on the planes and two claims on the entries. -/
def Rows.trees (o : Rows) (g : ℕ) : Prot (Link E × OnEntries E × OnEntries E) :=
  let w := o.hx + 10
  ground g ((Fin 14 → E) × (Fin o.r → E)) fun d =>
  let η := point d.1
  (dense o.r 0 o.hx (ext o.r (fun y => Rows.raise η 0 14 (o.V y)) (point d.2), point d.2)).bind fun n =>
  send E fun va => draw (Fin 2 → E) fun sg =>
  let s := eqv 2 (point sg)
  (dense o.r (o.hx + 2) 12 ((s 0 + s 2) * va + s 1 * n.1 + s 3, cat (o.r + o.hx) n.2 (point sg))).bind fun c =>
  (bottom o.r w c).bind fun b =>
  let sd := eqv 2 (drop (o.hx + 8) b.word)
  headed 0 (List.range' 1 (w + 3)) (fun v : E × E × E => b.value = sd 0 * v.1 + sd 1 * (1 + b.word 7) * v.2.1 +
    sd 2 * eqv 4 (drop 4 b.word) 0 * v.2.2 ∧ Apart w b) (fun _ => (merged w b).1) (merged w b).2 fun v s =>
  (four b s).bind fun t => (overCoords (eqRound 2) (List.range (w + 6)) t).bind fun u => (o.powers η u).map fun _ =>
  let ry := cat o.hx (drop 8 b.word) b.row
  (⟨cat (o.r + o.hx - 4) (drop 4 ry) b.word, fun bit i => eqv 10 (cat 4 ry (drop 2 b.word)) i * eqv 6 b.bit bit, v.1⟩,
    ⟨cat 4 b.word ry, drop 4 b.word, b.bit, v.2.1⟩, ⟨cat 4 b.word ry, fun _ => 1, b.bit, v.2.2⟩)

/-! ## Steps -/

variable (el : Decode E)
/-- The steps of the tree of powers, and of all trees. Only the first run of draws has a nonce. -/
def powerSteps (hx : ℕ) : List Step :=
  many el 1 (Decode.pi 23 el) ++ (many el (hx + 10) (el.pair el) ++ (many el 1 (el.pair (Decode.pi 4 el)) ++
    (many el (hx + 9) (Decode.pi 4 el) ++ (fourSteps el ++ (denseSteps el (hx + 5) [2, 2] 7 ++ (bottomSteps el (hx + 5) 7 ++
    (many el 11 (Decode.pi 4 el) ++ fourSteps el)))))))
@[inherit_doc powerSteps]
def treeSteps (r hx : ℕ) : List Step :=
  .draw (Decode.word.pair ((Decode.pi 14 el).pair (Decode.pi r el))) :: (denseSteps el r (layers hx) 0 ++
    ([.msg el, .draw (Decode.pi 2 el)] ++ (denseSteps el r (layers 12) (hx + 2) ++ (bottomSteps el r (hx + 10) ++
    (many el 1 ((el.pair (el.pair el)).pair (Decode.pi 4 el)) ++ (many el (hx + 13) (Decode.pi 4 el) ++ (fourSteps el ++
    (many el (hx + 16) (Decode.pi 2 el) ++ powerSteps el hx))))))))

/-! ## The claims -/

/-- The sizes, and coordinates that fit their fields. -/
def Rows.Ok (o : Rows) : Prop :=
  3 ≤ o.r ∧ 4 ≤ o.hx ∧ ∀ x u, o.block x 0 u < 2 ^ 23 ∧ ∀ d, o.block x (1 + d) u < 2 ^ 41
/-- The claims that leave are true. -/
def Rows.Left (o : Rows) (z c : ℕ → ℕ → W) (x : Link E × OnEntries E × OnEntries E) : Prop :=
  OnBlock (o.r + o.hx - 2) x.1 z ∧ x.2.1.Holds (o.r + o.hx + 4) c ∧ x.2.2.Holds (o.r + o.hx + 4) c
/-- False sums leave a false claim, if all sums lie below `B` and the lines meet the error `κ`. A group of leaves of the
second table holds 16 entries and one record. Each adds at most `9 · 40957 · 2^41`, where 40957 sums the weights of the
bits in the three pieces of a 41-bit field. -/
def TreesSound : Prop := ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (o : Rows) (z c : ℕ → ℕ → W) (g B : ℕ) (κ : ℚ),
  o.Ok → g ≤ 56 → (B + 14 + o.r : ℕ) / Fintype.card E * Iop.pass g ≤ κ → 22 / (Fintype.card E : ℚ) ≤ κ →
  17 * 2 ^ o.hx * (9 * 40957 * 2 ^ 41) < B → 2 ^ 68 ≤ B → (∀ y t, o.V y t < B) → (∀ xh y t, o.node z c 0 xh y t < B) →
  ¬ o.Summed z c → Doomed (ENNReal.ofReal κ) (o.Left z c) (o.trees (E := E) g)
/-- The trees take their steps. -/
def TreesShaped : Prop := ∀ (E : Type) [Field E] [Fintype E] (el : Decode E) (o : Rows) (g : ℕ), el.Uniform → o.Ok →
  Follows (o.trees (E := E) g) (treeSteps el o.r o.hx)
/-- A control: true sums pass each round with a chance above 2^-27 and leave true claims. -/
def TreesLive : Prop := ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (o : Rows) (z c : ℕ → ℕ → W) (g : ℕ),
  o.Ok → g ≤ 26 → 2 < Fintype.card E → o.Summed z c →
  ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (o.Left z c) (o.trees (E := E) g)

end Aggregate.Registered
