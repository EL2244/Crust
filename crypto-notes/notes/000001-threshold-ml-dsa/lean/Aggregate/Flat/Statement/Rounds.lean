import Aggregate.Flat.Statement.Bottom
import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Outer.Statement.Words
import Common.Standard.Transform
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-!
# Flat Moraine with no digest: the rounds before the opening

The prover commits to one table of 64-bit words. It has `2^n` slots of 2^13 words, and signer `j` has slot `j`. The rounds
below turn the claim that each slot verifies a signature into one linear claim on the table, which the opening then
checks. The ring rounds run over an extension of `Z_q`. After them coins come from the field `E2` of 2^128 elements, but
for six bases. Products of powers live in the field `E4` of 2^256 elements, and each claim on them passes through a
fresh linear map `lam ρ` onto `E2`, but for the last test on the bases.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Reader (e2 e4)

instance : Fintype E4 := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [card_E4]; positivity))

/-! ## Proof of work -/

/-- The same rounds, where each run of draws starts with a word that must pass the test of grinding value `g`. -/
def grind {S : Type} (g : ℕ) : Prot S → Prot S
  | .done o => .done o
  | .send M k => .send M fun m => grind g (k m)
  | .chal C μ k => .chal (Word × C) ((PMF.uniformOfFintype Word).bind fun w => μ.map (w, ·)) fun c =>
      check (passes g c.1) (grind g (k c.2))
/-- The steps of `grind`. -/
def tested : List Step → List Step := List.map fun
  | .msg d => .msg d
  | .draw d => .draw (Decode.word.pair d)

/-! ## The statement and the table -/

/-- What the rounds read of a statement: log2 of the slots and of the link rows, the count of signers, and for signer
`j` the transforms of its matrix and of `2^13 t1`, and its message representative. -/
structure Pub where
  (n r s : ℕ)
  A : ℕ → Fin 6 → Fin 5 → Fin 256 → ZMod 8380417
  t : ℕ → Fin 6 → Fin 256 → ZMod 8380417
  mu : ℕ → Fin 8 → Word

/-- Word `i` of slot `j`. The six high bits of `j` choose a column, and its other bits and `i` choose a row. -/
def slotOf (n : ℕ) (T : ℕ → K) (j i : ℕ) : W :=
  if i < 2 ^ 13 then BitVec.ofNat 64 (wordNat Fields.β (T (j % 2 ^ (n - 6) + 2 ^ (n - 6) * i + 2 ^ (n + 7) * (j / 2 ^ (n - 6)))))
  else 0

/-- The circuit of a slot. It is that of an inner proof, but the hash of the commitment reads the message representative
from words 8176 to 8183. The constants for a message are zero, the first permutation's output is unused, and SampleInBall
reads 264 bytes at most. -/
def circuit : CCirc :=
  { Each.eachCirc with units := Each.eachCirc.units.modify 2 fun u =>
      { u with input := fun l => if l.val < 8 then wd (8176 + l.val) else u.input l } }

/-- The root of unity at place `i` of the transform, and the transform of `f` (Algorithm 41 of FIPS 204). -/
def zeta (i : ℕ) : ZMod 8380417 := 1753 ^ (2 * Standards.Fips204.BitRev8 (.ofNat 256 i) + 1)
@[inherit_doc zeta]
def transform (f : ℕ → ℤ) (i : ℕ) : ZMod 8380417 := Common.Standard.ntt (fun u => (f u : ZMod 8380417)) (.ofNat 256 i)
theorem zeta_form (i : ℕ) : zeta i = 1753 ^ (2 * (∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0) + 1) := by
  rw [zeta, Common.Standard.Transform.bitRev8_eq, Common.Standard.Transform.brv_eq]
open Common.Standard.Transform in
theorem transform_form (f : ℕ → ℤ) (i : ℕ) : transform f i = ∑ u ∈ range 256, (f u : ZMod 8380417) * zeta i ^ u := by
  rw [transform, ntt_eq, values, sum_range, root, zeta, ← bitRev8_eq, Fin.ofNat_val_eq_self]

/-- The values `z`, `c` and `y = 32 w - 1` in the slot of signer `j` meet `w = A z - c t` in each row. -/
def Pub.Ring (P : Pub) (j : ℕ) (z : ℕ → W) : Prop := ∀ (k : Fin 6) (i : Fin 256), let L := Decode.blk z
  32 * (∑ m : Fin 5, P.A j k m i * transform (fun u => Decode.Z L m u - 524091) i -
    P.t j k i * transform (fun u => Decode.plane L 250 u - Decode.plane L 251 u) i) = transform (fun u => Decode.yv L k u + 1) i
/-- The slot holds the message representative of signer `j`. -/
def Pub.Mu (P : Pub) (j : ℕ) (z : ℕ → W) : Prop := ∀ i : Fin 8, (z (8176 + i)).toNat = P.mu j i
/-- The table is a witness. -/
def Pub.Holds (P : Pub) (T : ℕ → K) : Prop :=
  ∀ j < P.s, let z := slotOf P.n T j; circuit.check z ∧ P.Mu j z ∧ P.Ring j z

/-! ## The ring rounds, over the extension of degree 6 -/

/-- The field of `q^6` elements. -/
abbrev F : Type := AdjoinRoot (X ^ 6 - C 7 : (ZMod 8380417)[X])
/-- The element with the given coordinates, and coordinate `t` of an element as a number below `q`. -/
def ofCoords (v : ℕ → ℕ) : F := ∑ t ∈ range 6, (v t : F) * AdjoinRoot.root _ ^ t
@[inherit_doc ofCoords]
def coord (f : F) (t : ℕ) : ℕ := ((AdjoinRoot.modByMonicHom (monic_X_pow_sub_C 7 (by norm_num)) f).coeff t).val
/-- Three words give an element of a message, 23 bits a half word, and six words give a draw, 46 bits a word, which is
close to uniform. -/
def readF (w : Fin 3 → Word) : F := ofCoords fun t => (point w (t / 2)).val / 2 ^ (32 * (t % 2)) % 2 ^ 23
@[inherit_doc readF]
def drawF (w : Fin 6 → Word) : F := ofCoords fun t => (point w t).val % 2 ^ 23 + 8191 * ((point w t).val / 2 ^ 32 % 2 ^ 23)
/-- The weight of the index `x` at the point `p`. -/
def eqR {R : Type} [CommRing R] (n : ℕ) (p : ℕ → R) (x : ℕ) : R := ∏ b ∈ range n, if x.testBit b then p b else 1 - p b

/-- Rounds of degree 2 on the listed coordinates. -/
def ringRounds (step : ℕ → F → F → F → F → F) : List ℕ → F × (ℕ → F) → Prot (F × (ℕ → F))
  | [], st => ret st
  | k :: ks, st => send ((Fin 3 → Word) × (Fin 3 → Word)) fun m => ground 6 (Fin 6 → Word) fun x =>
      ringRounds step ks (step k st.1 (readF m.1) (readF m.2) (drawF x), Function.update st.2 k (drawF x))

/-- What the ring rounds leave: the sums of the link rows as integers, the weights of the twelve segments, and the
points on slots and on coefficients. -/
structure Rows where
  V : ℕ → ℕ → ℕ
  (weight xs xu : ℕ → F)

namespace Pub
variable (P : Pub)
/-- The weights of the segments `z_0` to `z_4`, `c` and `y_0` to `y_5`. -/
def weight (ρ xs xu : ℕ → F) (m : ℕ) : F :=
  let om (i : ℕ) := eqR 8 ρ i * ∏ b ∈ range 8, (1 - xu b + xu b * algebraMap _ F (zeta i ^ 2 ^ b))
  let side (f : ℕ → Fin 6 → Fin 256 → ZMod 8380417) := ∑ j ∈ range P.s, eqR P.n xs j *
    ∑ k : Fin 6, AdjoinRoot.root _ ^ k.val * ∑ i : Fin 256, om i * algebraMap _ F (f j k i)
  if h : m < 5 then side fun j k => P.A j k ⟨m, h⟩ else if m = 5 then -side P.t
  else -(∑ i ∈ range 256, om i) * algebraMap (ZMod 8380417) F 32⁻¹ * AdjoinRoot.root _ ^ (m - 6)

/-- The ring rounds bind the bits of a slot and then of a coefficient, from the top. Then the prover sends the sums. -/
def ring : Prot Rows :=
  ground 8 (Fin P.n → Fin 6 → Word) fun tf => ground 8 (Fin 8 → Fin 6 → Word) fun ρ =>
  (ringRounds (fun k c m₁ m₂ x => c - point (drawF ∘ tf) k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range P.n).reverse
    (0, 0)).bind fun a =>
  (ringRounds (fun _ c m₀ m₂ x => m₀ + x * (c - m₀ - m₀ - m₂ + x * m₂)) (List.range 8).reverse (a.1, 0)).bind fun b =>
  send (Fin (2 ^ P.r) → Fin 6 → Word) fun v =>
  let V (y t : ℕ) : ℕ := (point (point v y) t).val
  let w := P.weight (point (drawF ∘ ρ)) a.2 b.2
  let set := ∑ j ∈ range P.s, eqR P.n a.2 j
  check (∑ y ∈ range (2 ^ P.r), eqR P.r (cat 4 (fun k => b.2 (4 + k)) a.2) y * ofCoords (V y) =
    b.1 + 524091 * set * ∑ m ∈ range 5, w m - set * ∑ k ∈ range 6, w (6 + k)) (ret ⟨V, w, a.2, b.2⟩)
@[inherit_doc ring]
def ringSteps : List Step :=
  let f := Decode.pi 6 Decode.word
  tested ([.draw (Decode.pi P.n f), .draw (Decode.pi 8 f)] ++ (List.range (P.n + 8)).flatMap (fun _ =>
    [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)), .draw f]) ++ [.msg (Decode.pi (2 ^ P.r) f)])

/-! ## The link from bits to integers -/

/-- The bits of a slot's number above the rows. -/
def high : ℕ := P.n + 4 - P.r
/-- The bits of a word's place in the tree of a row. -/
def wide : ℕ := P.high + 6
end Pub

/-- The segment of a plane and its integer weight. -/
def part (π : ℕ) : Option (ℕ × ℕ) :=
  if π < 100 then some (π / 20, if π % 20 < 19 then 2 ^ (π % 20) else 523895)
  else if π < 244 then let e := (π - 100) % 24
    if e = 22 then none else some (6 + (π - 100) / 24,
      if e < 16 then 32 * 2 ^ e else if e < 20 then 2 * 2 ^ (e - 16) else if e = 20 then 1 else if e = 21 then 32 else 2 ^ 21)
  else if π < 250 then some (6 + (π - 244), 32 * 130816)
  else if π = 250 then some (5, 1) else if π = 251 then some (5, 8380416) else none

namespace Pub
variable (P : Pub) (o : Rows)
/-- The integer that a set bit at leaf `l` adds to coordinate `t` of its row's sum. -/
def power (l t : ℕ) : ℕ :=
  let x := l / 4 % 2 ^ (P.high + 4)
  if x < 16 * ((P.s + 2 ^ (P.r - 4) - 1) / 2 ^ (P.r - 4)) then (part (l % 4 + 4 * (l / 2 ^ P.wide))).elim 0 fun p =>
    p.2 * coord (o.weight p.1 * eqR (P.high + 4) (cat 4 o.xu fun k => o.xs (P.r - 4 + k)) x) t
  else 0
/-- Bit `l` of word `j` in row `y`. -/
def data (z : ℕ → ℕ → W) (j y l : ℕ) : Bool :=
  (z (y / 16 + 2 ^ (P.r - 4) * (j % 2 ^ P.high)) (7168 + 16 * (j / 2 ^ P.high) + y % 16)).getLsbD l
/-- The sums are those of the table. -/
def Summed (z : ℕ → ℕ → W) : Prop := ∀ y < 2 ^ P.r, ∀ t < 6,
  o.V y t = ∑ j ∈ range (2 ^ P.wide), ∑ l ∈ range 64, if P.data z j y l then P.power o (64 * j + l) t else 0
end Pub

/-- The extension of `2^a` values of `E4` at a point over `E2`. -/
def join (a : ℕ) (v : ℕ → E4) (y : ℕ → E2) : E4 := ∑ j ∈ range (2 ^ a), algebraMap E2 E4 (eqv a y j) * v j

/-- Layers of the product trees, of arity `2^a` each. The state holds the claim, the map and the point. The children come
whole, and the next map is drawn with the coins that join them. -/
def layersDown (nr : ℕ) : List ℕ → ℕ → E4 × E2 × (ℕ → E2) → Prot (E4 × E2 × (ℕ → E2))
  | [], _, st => ret st
  | a :: as, np, st => (overCoords (eqRound (2 ^ a)) (layerCoords nr np) (lam st.2.1 st.1, st.2.2)).bind fun c =>
      send (Fin (2 ^ a) → E4) fun v => draw ((Fin a → E2) × E2) fun y =>
      check (lam st.2.1 (∏ j, v j) = c.1) <|
      layersDown nr as (np + a) (join a (point v) (point y.1), y.2, shiftIn nr a c.2 (point y.1))
@[inherit_doc layersDown]
def layerSteps (nr : ℕ) : List ℕ → ℕ → List Step
  | [], _ => []
  | a :: as, np => (List.range (nr + np)).flatMap (fun _ => [.msg (reads e2 (2 ^ a)), .draw (Decode.elem e2)]) ++
      [.msg (Decode.pi (2 ^ a) (WordReading.map quad e4)), .draw ((reads e2 a).pair (Decode.elem e2))] ++ layerSteps nr as (np + a)

/-- Points on rows, words and bits, and the value of the bits there. -/
abbrev OnBits : Type := (ℕ → E2) × (ℕ → E2) × (ℕ → E2) × E2
/-- The last two levels, from the products of four leaves, which split into a claim on the bits and a claim on the leaves, and the rounds that take the
second to four values at one point. `tail` checks these values and goes on. -/
def bottomWith (nr w : ℕ) (tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits) (st : E4 × E2 × (ℕ → E2)) :
    Prot OnBits :=
  (plainRounds (w + 8) (lam st.2.1 (st.1 + 1))).bind fun o =>
  let rb := o.2
  let nib : ℕ → E2 := fun k => if k < 3 then rb (w + 5 + k) else rb 4
  let word : ℕ → E2 := fun k => rb (5 + k)
  let row := st.2.2
  let g := nr - 3
  let m := nr + w - 5
  let p : ℕ → E2 := fun i => if i < g then row (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4)) else row (i - (m + 6))
  send ((E4 × E2) × E2 × E2) fun d => check (lam st.2.1 (d.1.1 * algebraMap E2 E4 d.1.2) = o.1) <|
  draw E2 fun y₀ =>
  (overCoords eqRoundDiff (List.range' 1 (nr + w + 3)) (d.1.2 + ∏ b ∈ range 4, (1 + rb b) + p 0 * d.2.1 +
    y₀ * (d.2.1 + d.2.2 + y₀ * d.2.2), Function.update p 0 y₀)).bind fun a =>
  (layerEnd2 a.1).bind fun e =>
  (overCoords eqRoundDiff (List.range (nr + w + 4)) (e.1, a.2)).bind fun c =>
  send (Fin 4 → E2) fun x =>
  let f : Fin 4 → E2 := fun b => 1 + rb b + rb b * x b
  check (e.2 * (f 0 * f 1 + f 2 * f 3) = c.1 + f 0 * f 1) <|
  draw ((Fin 2 → E2) × E2) fun ν =>
  let tp := drop nr row
  let rt := cat 4 nib word
  check (∀ k < w + 4, 1 + tp k + rt k ≠ 0) <|
  (overCoords (eqRound 4) (List.range (w + 4)) (lam ν.2 (d.1.1 / algebraMap E2 E4 (∏ k ∈ range (w + 4), (1 + tp k + rt k))),
    fun k => tp k * rt k / (1 + tp k + rt k))).bind fun s =>
  send (Fin 4 → E4) fun h => check (lam ν.2 (∏ b : Fin 4, (1 + algebraMap E2 E4 (rb b) * h b)) = s.1) <|
  let q := c.2
  tail h s.2 <| ret (fun t => if t < 3 then q (m + 6 + t) else q (t - 3), fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    cat 2 (point ν.1) (drop m q), ∑ b : Fin 4, eqv 2 (point ν.1) b * x b)
/-- With one table of leaves `H`, the verifier joins the four values and compares them with the extension of `H`. -/
def bottom (nr w : ℕ) (H : ℕ → E4) : E4 × E2 × (ℕ → E2) → Prot OnBits :=
  bottomWith nr w fun h p k => draw (Fin 2 → E2) fun y =>
    check (join 2 (point h) (point y) = join (w + 6) H (cat 2 (point y) p)) k
@[inherit_doc bottomWith]
def bottomStepsWith (nr w : ℕ) (tail : List Step) : List Step :=
  let pairs (c : ℕ) := (List.range c).flatMap fun _ => [Step.msg (two e2), .draw (Decode.elem e2)]
  pairs (w + 8) ++ [.msg (((WordReading.map quad e4).pair (Decode.elem e2)).pair (two e2)), .draw (Decode.elem e2)] ++
    pairs (nr + w + 3) ++ pairs 1 ++ pairs (nr + w + 4) ++ [.msg (reads e2 4), .draw ((reads e2 2).pair (Decode.elem e2))] ++
    (List.range (w + 4)).flatMap (fun _ => [.msg (reads e2 4), .draw (Decode.elem e2)]) ++
    .msg (Decode.pi 4 (WordReading.map quad e4)) :: tail
@[inherit_doc bottom]
def bottomSteps (nr w : ℕ) : List Step := bottomStepsWith nr w [.draw (reads e2 2)]

/-- A claim on the last 1,024 words of the slots. -/
def OnBlock {E : Type} [Field E] (n : ℕ) (l : Link E) (z : ℕ → ℕ → W) : Prop :=
  ∑ j ∈ range (2 ^ n), ∑ i ∈ range 1024, ∑ b ∈ range 64,
    eqv n l.pl j * l.wt b i * (if (z j (7168 + i)).getLsbD b then 1 else 0) = l.val

namespace Pub
variable (P : Pub)
/-- The link: each row's sums are the exponents of six random bases, and product trees check them bit by bit. -/
def link (o : Rows) : Prot (Link E2) :=
  ground 18 ((Fin 6 → E4) × (Fin P.r → E2) × E2) fun d =>
  let power (f : ℕ → ℕ) : E4 := ∏ t : Fin 6, d.1 t ^ f t
  grind 16 <| (layersDown P.r (layers (P.wide + 4)) 0
    (join P.r (fun y => power (o.V y)) (point d.2.1), d.2.2, point d.2.1)).bind fun c =>
  (bottom P.r P.wide (fun l => power (P.power o l)) c).map fun b =>
  ⟨cat (P.r - 4) (drop 4 b.1) b.2.1, fun bit i => eqv 10 (cat 4 b.1 (drop P.high b.2.1)) i * eqv 6 b.2.2.1 bit, b.2.2.2⟩
@[inherit_doc link]
def linkSteps : List Step :=
  tested (.draw ((Decode.pi 6 (WordReading.map quad e4)).pair ((reads e2 P.r).pair (Decode.elem e2))) ::
    layerSteps P.r (layers (P.wide + 4)) 0 ++ bottomSteps P.r P.wide)

end Pub

/-! ## The circuit -/

section Zerocheck
variable {E S : Type} [Field E] [Algebra K E] [Fintype E] (B : Bool8 K E) (n : ℕ)
/-- The sample `v` at `p` is true of the slots `Z`. -/
def Sampled (p : ℕ → E) (v : E) (Z : ℕ → ℕ → W) : Prop :=
  ∑ i ∈ range (2 ^ 13), eqv 13 (drop n p) i * ∑ j ∈ range (2 ^ n), eqv n p j * algebraMap K E (Fields.word (Z j i).toNat) = v
/-- The point on rows that the point `ro` fixes. -/
def rowPoint (ro : ℕ → E) (k : ℕ) : E := if k = 0 then B.r0 else ro (n + k - 1)
/-- The zerocheck after the skipped round. The rounds on slots also run on `sum`, a random sum of the carried claims. The
prover then sends their values `M` at the new point, and `moved` gives the sum that they imply. -/
def middle {M : Type} (ro : ℕ → E) (skip sum : E) (moved : (ℕ → E) → M → E)
    (next : (rt zo zt zy : ℕ → E) → (Fin 4 → E) → E → M → Prot S) : Prot S :=
  let rt := rowPoint B n ro
  (boolRounds (fun k (c : E × E) (m : (E × E) × E × E) x => (eqStep ro k c.1 m.1 x, plainStep k c.2 m.2 x))
    (List.range n).reverse ((skip, sum), ro)).bind fun s₁ =>
  send ((E × M) × E × E) fun m => check (s₁.1.2 = moved s₁.2 m.1.2) <| draw E fun x =>
  (boolRounds (eqStep rt) (List.range 7).reverse
    (eqStep rt 7 (s₁.1.1 + m.1.1) m.2 x, Function.update rt 7 x)).bind fun s₂ =>
  (boolRounds laneStep (List.range 5).reverse (s₂.1, 0)).bind fun s₃ =>
  send (Fin 4 → E) fun f =>
  check ((∑ y ∈ range 32, eqv 5 s₃.2 y * B.zk y) * (f 0 * f 1 + f 2 * f 3) = s₃.1) <|
  next rt s₁.2 s₂.2 s₃.2 f m.1.1 m.1.2
/-- The closing rounds on the claim `sum`, where `wt` weighs the carried claims and `msg` adds the public message to
the constants. The last coin is `coin` of a draw from `C`. They leave a point on words and bits, and the value there. -/
def ending {C : Type} [Fintype C] [Nonempty C] (D : Drawn E) (zo : ℕ → E) (sum : E) (wt : (ℕ → E) → E)
    (msg : (ℕ → E) → E → E) (coin : C → E) (out : (ℕ → E) → E → S) : Prot S :=
  (boolRounds plainStep (List.range 19) (sum, 0)).bind fun s =>
  let p := s.2
  let sel := ∑ j ∈ range B.s, eqv n zo j
  let e0 := eqv 19 p 0
  send (E × E × E) fun v => draw E fun y =>
  (boolRounds plainStep (List.range' 1 19) (plainStep 0 (s.1 + (B.rr D p + wt p) * v.1 + sel * e0 * B.kr D) v.2 y,
    Function.update 0 0 y)).bind fun t =>
  send (E × E) fun m => check (t.1 = B.wrow D t.2 * (v.1 * m.1 + e0 * (sel * msg t.2 m.2))) <|
  draw C fun x => check ((1 + coin x) * m.1 + coin x * e0 * m.2 = ∑ i ∈ range (2 ^ 20), ∑ j ∈ range (2 ^ 20),
    eqv 20 t.2 i * eqv 20 (cat 6 (drop 13 p) (cat 13 p fun _ => coin x)) j * slotTable E B.c i j) <|
  ret (out p v.1)
end Zerocheck

namespace Pub
variable (P : Pub)
/-- The claim that the last 16 words of the slots hold the message representatives, and zero elsewhere. -/
def onMu {E : Type} [Field E] [Algebra K E] (cs cw : ℕ → E) : Link E where
  pl := cs
  wt b i := if 1008 ≤ i then eqv 4 cw (i - 1008) * algebraMap K E (Fields.word (2 ^ b)) else 0
  val := ∑ j ∈ range P.s, eqv P.n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K E (Fields.word (P.mu j i))
/-- The constants of the zerocheck. -/
def bool8 : Bool8 K E2 :=
  ⟨Fields.word 2, Fields.word 0x033ce8beddc8a656, Fields.cb 8, Fields.cb 16, Fields.cb 32, U, P.s, circuit, 0⟩

/-- The closing rounds. They leave a point on slots, a point on words and bits, and the value of the bits there. -/
def closing (l₀ l₁ : Link E2) (z : E2) (rt zo zt zy : ℕ → E2) (f : Fin 4 → E2) (cb : E2) (moved : Fin 2 → E2) :
    Prot ((ℕ → E2) × (ℕ → E2) × E2) :=
  draw (Fin 8 → E2) fun a => ending P.bool8 P.n ⟨P.bool8.lag z, point a, rt, zt, zy⟩ zo
    (a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + (a 6 * moved 0 + a 7 * moved 1))
    (fun p => a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 10 l₁ p) (fun _ x => x) id fun p v => (zo, p, v)

/-- The zerocheck of the circuit in all slots, which carries the two claims on the last words. -/
def boolean (l₀ : Link E2) : Prot ((ℕ → E2) × (ℕ → E2) × E2) :=
  ground 18 ((Fin P.n → E2) × (Fin 4 → E2)) fun c =>
  let l₁ := P.onMu (point c.1) (point c.2)
  ground 19 (Fin (P.n + 7) → E2) fun r => send (Fin 63 → E2) fun gs => ground 21 (E2 × (Fin 2 → E2)) fun zu => grind 16 <|
  middle P.bool8 P.n (point r) (P.bool8.skip gs zu.1) (zu.2 0 * l₀.val + zu.2 1 * l₁.val)
    (fun q (m : Fin 2 → E2) => zu.2 0 * eqPt P.n l₀.pl q * m 0 + zu.2 1 * eqPt P.n l₁.pl q * m 1) (P.closing l₀ l₁ zu.1)
@[inherit_doc boolean]
def booleanSteps : List Step :=
  let el := Decode.elem e2
  let many {M : Type} (c : ℕ) (d : Decode M) := (List.range c).flatMap fun _ => [Step.msg d, .draw el]
  tested ([.draw ((reads e2 P.n).pair (reads e2 4)), .draw (reads e2 (P.n + 7)), .msg (list e2 63),
    .draw (el.pair (reads e2 2))] ++ many P.n ((two e2).pair (two e2)) ++
    many 1 ((el.pair (reads e2 2)).pair (two e2)) ++ many 7 (two e2) ++ many 5 (three e2) ++
    [.msg (reads e2 4), .draw (reads e2 8)] ++ many 19 (two e2) ++ many 1 (three e2) ++ many 19 (two e2) ++
    many 1 (two e2))

/-- From a value of the bits to a linear claim on the words: 64 slices, and a random sum of their conjugates. -/
def switch (c : (ℕ → E2) × (ℕ → E2) × E2) : Prot (E2 × (ℕ → E2)) :=
  let rp := cat (P.n - 6) c.1 (cat 13 c.2.1 (drop (P.n - 6) c.1))
  send (Fin 64 → E2) fun s => check (∑ z : Fin 64, eqv 6 (drop 13 c.2.1) z * s z = c.2.2) <|
  ground (powG 6) (Fin 6 → E2) fun δ =>
  ret (∑ i ∈ range 64, eqv 6 (pt0 δ) i * ∑ z : Fin 64, algebraMap K E2 (Fields.β z) * s z ^ 2 ^ i,
    fun y => ∑ i ∈ range 64, eqv 6 (pt0 δ) i * eqPt (P.n + 13) (fun b => rp b ^ 2 ^ i) (bitsOf y))

/-! ## All rounds before the opening -/

/-- The rounds, their steps, and the grinding value of each run of draws. -/
def front : Prot (E2 × (ℕ → E2)) := P.ring.bind fun o => (P.link o).bind fun l => (P.boolean l).bind P.switch
@[inherit_doc front]
def steps : List Step :=
  P.ringSteps ++ P.linkSteps ++ P.booleanSteps ++ tested [.msg (list e2 64), .draw (reads e2 6)]
@[inherit_doc front]
def grinds : List ℕ :=
  [8, 8] ++ List.replicate (P.n + 8) 6 ++ 18 :: List.replicate (rounds P.linkSteps - 1) 16 ++ [18, 19, 21] ++
    List.replicate (rounds P.booleanSteps - 3) 16 ++ [powG 6]
/-- The sizes that occur. -/
def Ok : Prop := (P.n, P.r) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)] ∧ 1 ≤ P.s ∧ P.s ≤ 2 ^ P.n
end Pub

/-! ## What each part owes -/

/-- The error of each round. -/
abbrev κ : ENNReal := ENNReal.ofReal (1 / 2 ^ 142 : ℚ)
/-- If some signer's slot breaks a ring row, the ring rounds leave false sums. -/
def RingSound : Prop := ∀ (P : Pub) (z : ℕ → ℕ → W), P.Ok → (∃ j < P.s, ¬ P.Ring j (z j)) →
  Doomed κ (fun o => (∀ y t, o.V y t < 2 ^ 64) → P.Summed o z) P.ring
/-- False sums leave a false claim on the last words. -/
def LinkSound : Prop := ∀ (P : Pub) (o : Rows) (z : ℕ → ℕ → W), P.Ok → (∀ y t, o.V y t < 2 ^ 64) → ¬ P.Summed o z →
  Doomed κ (fun l => OnBlock P.n l z) (P.link o)
/-- If a slot breaks the circuit or holds another message representative, or the claim on the last words is false, then
the linear claim on the table is false. -/
def BooleanSound : Prop := ∀ (P : Pub) (l : Link E2) (T : ℕ → K), P.Ok →
  ¬ (OnBlock P.n l (slotOf P.n T) ∧ ∀ j < P.s, circuit.check (slotOf P.n T j) ∧ P.Mu j (slotOf P.n T j)) →
  Doomed κ (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) ((P.boolean l).bind P.switch)
/-- Each part takes exactly its steps. -/
def Shaped : Prop := ∀ P : Pub, P.Ok → Follows P.ring P.ringSteps ∧ (∀ o, Follows (P.link o) P.linkSteps) ∧
  (∀ l, Follows (P.boolean l) P.booleanSteps) ∧ Follows P.front P.steps ∧ P.grinds.length = rounds P.steps
/-- **Round-by-round soundness for one table,** of the rounds before the opening. -/
def FrontSound : Prop := ∀ (P : Pub) (T : ℕ → K), P.Ok → ¬ P.Holds T →
  Doomed κ (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) P.front

end Aggregate.Flat
