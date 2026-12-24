import Aggregate.Circuit.Statement.Fidelity.Distributions
import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
import Aggregate.Circuit.Statement.Fidelity.Runs
/-! # Joints between the parts of the inner verifier in the outer circuit

The outer circuit runs the inner verifier in parts, here with the 2,928 digest words of the ring digest. Each part
hands forms, which are linear combinations of witness words, to the next part, while the reference listing of the
inner verifier hands on claims over E4. This module says when forms hold such a claim. It also says what each part
must force so that the parts join: the arithmetic table and the link of sections 6 and 7, links 0 and 1, the Boolean
half and closing rounds of section 8, and the opening of section 9 of specs/aggregate-inner-proof.md. The map `φ`
carries the values of forms into E4. -/
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner

open Finset Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

/-- The model `X` and the map `φ` agree with the field tower: `laws` holds `Laws X lb` and `named` holds `Named X φ`. The
field `word` says that `X.wd n` equals `Fields.word n` for each `n < 2^64`. The field `limb` says that `φ` sends the
basis element `X.O.y i` of limb `i` to `Fields.Y ^ i` in E4 for each `i < 4`. -/
structure Tied (lb : R → ℕ → R) : Prop where
  laws : Laws X lb
  named : Named X φ
  word : ∀ n < 2 ^ 64, X.wd n = Fields.word n
  limb : ∀ i < 4, φ (X.O.y i) = Fields.Y ^ i

/-- The list `l` has exactly `n` forms, and the value in E4 of form `i` under `φ` and `σ` is `f i`, for each `i < n`. -/
def Vals (l : List (Lc R)) (n : ℕ) (f : ℕ → E4) : Prop :=
  l.length = n ∧ ∀ i < n, f i = Walk.val φ σ (l.getD i [])

/-- The list `l` has exactly `n` forms, and form `i` evaluates under `σ` to the word `f i` of K, for each `i < n`. -/
def Words (l : List (Lc R)) (n : ℕ) (f : ℕ → K) : Prop :=
  l.length = n ∧ ∀ i < n, ev σ (l.getD i []) = algebraMap K R (f i)

/-- A weight of an opening claim holds the table `f` on `n` bits. A weight `.eq p` does so if `p` holds a point `q` of `n`
coordinates and `f i = eq(q, i)` for each `i < 2^n`. A weight `.table w` does so if `w` holds the first `2^n` values
of `f`. -/
def Weighs (n : ℕ) : Weights R → (ℕ → E4) → Prop
  | .eq p, f => ∃ q, Vals φ σ p n q ∧ ∀ i < 2 ^ n, f i = eqv n q i
  | .table w, f => Vals φ σ w (2 ^ n) f

/-- The claim of forms `c` holds the opening claim `c'` of group `g` (section 9 of specs/aggregate-inner-proof.md). Its
column weight holds the column table on `g.kappa` bits, its bit weight the bit table on 6 bits, its row forms the row
point of `g.logMsg` coordinates, and its value form the claimed value. -/
def IsClaim (g : Inner.Group) (c : PcsClaim R) (c' : Inner.Claim E4) : Prop :=
  Weighs φ σ g.kappa c.wCol c'.wcol ∧ Weighs φ σ 6 c.wBit c'.wbit ∧
    Vals φ σ c.pRow g.logMsg c'.prow ∧ c'.val = Walk.val φ σ c.value

/-- The claim of forms `c` holds the claim `c'` of group `g`, whose column and bit weights are both `eq` at points. The
column weight is `eq` at forms that hold the column point of `g.kappa` coordinates, and the bit weight is `eq` at
forms that hold the bit point of 6 coordinates. The row forms hold the row point of `g.logMsg` coordinates, and the
value form holds the value. -/
def IsPoint (g : Inner.Group) (c : PcsClaim R) (c' : PointClaim E4) : Prop :=
  (∃ pc, c.wCol = .eq pc ∧ Vals φ σ pc g.kappa c'.pcol) ∧ (∃ pb, c.wBit = .eq pb ∧ Vals φ σ pb 6 c'.pbit) ∧
    Vals φ σ c.pRow g.logMsg c'.prow ∧ c'.val = Walk.val φ σ c.value

/-- The link `l` of forms holds the link `l'` of the inner verifier, with the program `w` for its weight. Its forms `tau`
hold the slot point of `n` coordinates, its base is word 7168, it has `logLen` word coordinates, and its value form
holds the link's value. For any forms `ps` of 6 and `pj` of `logLen` coordinates, `w ps pj` computes the weight of
`l'` extended to that bit point and word point. -/
def IsLink (n logLen : ℕ) (l : Top.Link R) (w : (ps pj : List (Lc R)) → M R (Lc R))
    (l' : Inner.Link E4) : Prop :=
  Vals φ σ l.tau n l'.pl ∧ l.base = 7168 ∧ l.logLen = logLen ∧ l'.val = Walk.val φ σ l.value ∧
    ∀ ps pj, pj.length = logLen → Spec X σ (w ps pj) fun r => ∀ s j, Vals φ σ ps 6 s →
      Vals φ σ pj logLen j → Walk.val φ σ r =
        ∑ b ∈ range 64, ∑ x ∈ range (2 ^ logLen), eqv 6 s b * eqv logLen j x * l'.wt b x

/-- The bit claim `c` on the plane block holds link 0 of the inner verifier, `l'`. Its row forms hold the slot point of
`n` coordinates and its value form the value. The weight of `l'` is `eq` at a bit point of 6 coordinates times `eq` at
a word point of 10 coordinates, which the bit and word forms of `c` hold. -/
def IsBlock (n : ℕ) (c : BitClaim R) (l' : Inner.Link E4) : Prop :=
  Vals φ σ c.row n l'.pl ∧ l'.val = Walk.val φ σ c.value ∧ ∃ b w, Vals φ σ c.bit 6 b ∧
    Vals φ σ c.word 10 w ∧ ∀ i < 64, ∀ x < 2 ^ 10, l'.wt i x = eqv 6 b i * eqv 10 w x

/-- The wiring claim of forms `w` holds the leaving claim `c` on table `k` (section 10 of specs/aggregate-inner-proof.md). The claim `c` has type `k`, the row
forms hold its row point of `D.rb k` coordinates, the column forms
its column point of `D.cb k` coordinates, and the value form its value. -/
def IsWire (D : Data E4) (k : Fin 5) (w : Wire R) (c : Leaving E4) : Prop :=
  c.ty = k ∧ Vals φ σ w.row (D.rb k) c.pr ∧ Vals φ σ w.col (D.cb k) c.pc ∧ c.val = Walk.val φ σ w.value

/-- The claim of forms `t` on the tables `T` and `Kc` holds the first leaving claim `c`, of type 0. The row forms hold the
row point of 20 coordinates. The 19 column forms list the word point `pj` (13) before the bit point `ps` (6), so the
column point of `c` is `ps`, then `pj`, then `t.lambda`. -/
def IsTable (t : TableClaim R) (c : Leaving E4) : Prop :=
  c.ty = 0 ∧ Vals φ σ t.row 20 c.pr ∧ t.col.length = 19 ∧
    Vals φ σ (t.col.drop 13 ++ t.col.take 13 ++ [t.lambda]) 20 c.pc ∧ c.val = Walk.val φ σ t.value

/-- The forms `v` hold the CLEAR region of half `π` without the words of `Kw` (step R8 of the arithmetic table). They hold
its first `v.length` words, which is at most `nclear`, and all its words from there on are zero. Every offset of `Kw`
lies at or after the end of `v`. -/
def IsRegion (Z : Statement) (t : Items K) (π : Fin 2) (v : List (Lc R)) : Prop :=
  Words σ v v.length ({ Z.M with kw := [] }.clearWord t π) ∧ v.length ≤ Z.M.nclear ∧
    (∀ j, v.length ≤ j → { Z.M with kw := [] }.clearWord t π j = 0) ∧ ∀ x ∈ Z.M.kw, v.length ≤ x.1

/-- The forms `bits` hold the `2^n` bits of the bitmap, as 1 at a set offset and 0 elsewhere. The forms `sBits` spell the
count `s` of used slots in `n + 1` bits, and `s < 2^(n + 1)`. -/
def IsCount (Z : Statement) (bits sBits : List (Lc R)) : Prop :=
  Tab σ bits (2 ^ Z.pins.n) (fun i => if i ∈ Z.M.bm then 1 else 0) ∧
    Spells σ sBits (Z.pins.n + 1) Z.M.s ∧ Z.M.s < 2 ^ (Z.pins.n + 1)

/-- The public forms `pub` and a possible claim on the message table agree with the message table of `Z`. With no claim,
`pub` holds 27 words, and row `j` of the table is these words for `j < s` and zero above. With a claim `c`, its slot
forms hold a point `zo` of `n` coordinates and its row forms a point `zc` of 20, and its value is `MM(zo, zc)`, the
extension of the message table there. -/
def IsMessages (Z : Statement) (pub : List (Lc R)) : Option (MessageClaim R) → Prop
  | none => ∃ w : ℕ → BitVec 64, Words σ pub 27 (fun i => word (w i).toNat) ∧
      ∀ j, ∀ i < 27, Z.msg j i = if j < Z.M.s then w i else 0
  | some c => ∃ zo zc, Vals φ σ c.slot Z.pins.n zo ∧ Vals φ σ c.row 20 zc ∧
      Walk.val φ σ c.value = ∑ j ∈ range (2 ^ Z.pins.n), eqv Z.pins.n zo j * msgAt (Z.msg j) zc

/-- The forms `cw` hold 2,928 digest words `w`, in a fixed order. For each spare slot `k < 16` and each word `x` of its
plane block that carries a digest word, that word equals `w` at its place. Blocks 7 to 14 of all sixteen slots come
first, then blocks 20 to 24 of the first eleven slots, and those latter blocks are zero in slots 11 to 15. -/
def IsDigest (Z : Statement) (cw : List (Lc R)) : Prop :=
  ∃ w : ℕ → K, Words σ cw 2928 w ∧ ∀ k < 16, ∀ x < 512, IsClear x →
    word (Z.l.clear k x).toNat =
      if x / 16 < 15 then w (16 * (8 * k + (x / 16 - 7)) + x % 16)
      else if k < 11 then w (16 * (128 + 5 * k + (x / 16 - 20)) + x % 16) else 0

variable {P G : Type} (p : Top.Pins) (Y : Parts R P G) (Z : Statement)

/-- This claims that the circuit's program `machine` for the ring check, the arithmetic table and the link matches the
listing's part `Z.parts.machine` on the transcript items `t`. It assumes that `c0` and `c1` hold the clear regions of
halves 0 and 1 and that `bits` and `sBits` hold the bitmap and the bits of `s`. Then the run follows the steps `ss`,
and its output holds the claim of link 0 on the plane block, the claim on `O2` and the claims on `O3`. It also holds
exactly four wiring claims, on `gamma`, `beta`, `alpha` and `omega`, which match the leaving claims of types 1 to 4. -/
def MachineOk (ss : List (Step K)) : Prop :=
  ∀ c0 c1 bits sBits, SpecT X σ (machine X.O p Y c0 c1 bits sBits) fun m r m' =>
    ∀ t, IsRegion σ Z t 0 c0 → IsRegion σ Z t 1 c1 → IsCount σ Z bits sBits →
      ∃ o, Runs X (Z.parts.machine t) ss m o m' ∧ IsBlock φ σ Z.pins.n r.1.l o.link0 ∧
        IsClaim φ σ Z.pins.g₁ (onC2 p r.1) o.onC2 ∧
        List.Forall₂ (IsClaim φ σ Z.pins.g₁) (r.2.c3.map (onC3 p)) (List.ofFn o.onC3) ∧
        (r.2.wires ++ [r.1.omega]).length = 4 ∧ ∀ k : Fin 4,
          IsWire φ σ Z.data k.succ ((r.2.wires ++ [r.1.omega]).getD k ⟨[], [], []⟩) (o.wires k)

/-- This claims that the circuit's program `pushLinks` builds links 0 and 1 as the listing does. It assumes that `l` holds
the claim of link 0 on the plane block and that `cw` holds the digest words. Then the run follows the listing's part
`Z.parts.link1` through the steps `ss`, and it returns two links `a` and `b`. Link `a` has 10 word coordinates and
matches link 0, link `b` has 9 and matches link 1, and both take their weight programs from `linkEval`. -/
def LinksOk (ss : List (Step K)) : Prop :=
  ∀ l cw, SpecT X σ (Y.pushLinks l cw) fun m r m' => ∀ l₀, IsBlock φ σ Z.pins.n l l₀ → IsDigest σ Z cw →
    ∃ l₁ a b, Runs X Z.parts.link1 ss m l₁ m' ∧ r.2 = [a, b] ∧
      IsLink X φ σ Z.pins.n 10 a (Y.linkEval r.1 (l.bit ++ l.word)) l₀ ∧
      IsLink X φ σ Z.pins.n 9 b (Y.linkEval r.1 (l.bit ++ l.word)) l₁

/-- Claims that the circuit's part for the Boolean half and the closing rounds (section 8 of specs/aggregate-inner-proof.md) matches the reference part, for any
program `w` that only adds rows. The hypotheses are these: the
links are `[a, b]` and hold links 0 and 1 with the programs `w 0` and `w 1`, `s.bind.tau` has exactly `n` forms,
`s.bind.tau` followed by `s.bind.pJ` holds the point `p₁` of `n + 13` coordinates, `cnt` holds `s`, and the public
forms agree with the message table. Then the reference part on these links, `p₁` and the value of `s.bind.value` runs
over the same steps `ss` with some output `o`. The main claim holds the point claim of group 0, and the table claim
holds the first leaving claim. A claim on the message table, if there is one, takes its slot point from the first `n`
coordinates of the main row point and its row point from the table claim. -/
def BooleanOk (ss : List (Step K)) : Prop :=
  ∀ s links cnt (w : ℕ → (ps pj : List (Lc R)) → M R (Lc R)),
    (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) →
    SpecT X σ (Y.boolean s links cnt w) fun m r m' => ∀ a b l₀ l₁ p₁, links = [a, b] →
      IsLink X φ σ Z.pins.n 10 a (w 0) l₀ → IsLink X φ σ Z.pins.n 9 b (w 1) l₁ →
      s.bind.tau.length = Z.pins.n → Vals φ σ (s.bind.tau ++ s.bind.pJ) (Z.pins.n + 13) p₁ →
      Holds X σ cnt Z.M.s → IsMessages φ σ Z s.pub r.message →
      ∃ o, Runs X (Z.parts.boolean l₀ l₁ p₁ (Walk.val φ σ s.bind.value)) ss m o m' ∧
        IsPoint φ σ Z.pins.g₀ r.main o.1 ∧ IsTable φ σ r.table o.2 ∧
        ∀ c ∈ r.message, c.slot = r.main.pRow.take Z.pins.n ∧ c.row = r.table.row

/-- States that the Boolean half, for any inputs and any program that only adds rows, leaves a claim on the message table.
Its slot point has `n` coordinates, and its row point has 20 coordinates and equals the row point of the table claim. -/
def LeavesMessage : Prop :=
  ∀ s links cnt (w : ℕ → (ps pj : List (Lc R)) → M R (Lc R)),
    (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) → SpecT X σ (Y.boolean s links cnt w) fun _ r _ =>
      ∃ c ∈ r.message, c.slot.length = Z.pins.n ∧ c.row.length = 20 ∧ c.row = r.table.row

/-- In the systems whose messages are public words of the statement, the Boolean half of the inner verifier leaves no
claim on the message table. This holds for every input whose weight programs `w` only add rows. -/
def LeavesNone : Prop :=
  ∀ s links cnt (w : ℕ → (ps pj : List (Lc R)) → M R (Lc R)),
    (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) →
    SpecT X σ (Y.boolean s links cnt w) fun _ r _ => r.message = none

/-- The trees `e` hold the opened rows `L`: for each opening, `e` has seen its row in its tree, and word `i` of that row
under `wd` is word `i` of the opening, or 0 past its end. -/
def Holding {Row : Type} (wd : Row → ℕ → K) (e : Trees K Row) (L : List (Opening K)) : Prop :=
  ∀ o ∈ L, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0

/-- Claims that the circuit's part for the opening (section 9 of specs/aggregate-inner-proof.md) matches the reference,
on the caps of the oracles O1, O2 and O3 as trees 1 to 3. The function `rd` reads the opened rows, and the caps of
trees from 4 on, from the part's output. Suppose the cap forms are words and each of the three caps has `7 * 2^tr`
words for its tree size. Then every row that `rd` reads lies in a tree from 1 on and opens against that tree's cap
under class `c` and `salt`. Moreover, for a point claim of group 0 and nine claims of group 1 held by the forms, and
trees `e` that have these caps from tree 4 on and hold the opened rows, the reference opening runs over the same steps
`ss`. -/
def OpeningOk (c : Ran.Class) (salt : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K))
    (ss : List (Step K)) : Prop :=
  ∀ cap1 main cap2 cap3 cs, SpecT X σ (Y.opening cap1 main cap2 cap3 cs) fun m g m' =>
    let caps (i : ℕ) := if i = 1 then cap1.map (vk σ) else if i = 2 then cap2.map (vk σ)
      else if i = 3 then cap3.map (vk σ) else (rd g).2 i
    (∀ a ∈ cap1 ++ cap2 ++ cap3, IsWord σ a) →
    (∀ i ∈ [1, 2, 3], ∃ tr ∈ (Ran.sizes Z)[i]?, (caps i).length = 7 * 2 ^ tr.1) →
    (∀ o ∈ (rd g).1, 1 ≤ o.tree ∧
      ∃ tr ∈ (Ran.sizes Z)[o.tree]?, Ran.Opens X c salt tr (caps o.tree) o) ∧
    ∀ (a : PointClaim E4) (cs' : Fin 9 → Inner.Claim E4) (Row : Type) [Inhabited Row]
      (wd : Row → ℕ → K) (e : Trees K Row) (out : List (Leaving E4)), IsPoint φ σ Z.pins.g₀ main a →
      List.Forall₂ (IsClaim φ σ Z.pins.g₁) cs (List.ofFn cs') → (∀ i, 4 ≤ i → e.cap i = caps i) →
      Holding wd e (rd g).1 → RunsQ X e (openingQ wd Ran.e4
        (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs' out) ss m out m'

end Aggregate.Iop.Fidelity.Top
