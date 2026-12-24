import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Circuit.Statement.Fidelity.Joint
import Aggregate.Unregistered.Statement.Fidelity.InnerDefs
import Aggregate.Unregistered.Statement.Fidelity.Ran
/-! # The joints between the parts of the inner verifier for unregistered keys

The outer circuit runs the inner verifier in parts, and each part passes linear forms in the witness to the next. This
module says when such forms hold a link, a claim, a region of CLEAR or the digest words, under the assignment `σ` and
the map `φ` into `E4`. It then states what the rows of each part must force so that the parts join into one run of the
inner verifier. The verifier is that of section 5 of specs/unregistered-keys.md. Where a name also exists
for the form with registered keys, the definition here takes its place. -/
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Finset Classical

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner (Items Leaving PointClaim)
open Aggregate.Iop.Inner.Any (linkBase linkLen rowsOf)
open Aggregate.Iop.Inner.XLink (cat frm)
open Aggregate.Iop.InnerGame.Any (openingQ)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

/-- The forms `l` and the program `w` hold `l'` as link `q` of the table of links in section 5 of specs/unregistered-keys.md. The forms give the slot point (`n`
coordinates) and the value of `l'`, and `l` has the base
`linkBase q` and `linkLen q` word coordinates. On forms `ps` and `pj` that hold a bit point of 6 coordinates and a
word point of `linkLen q` coordinates, the rows of `w` force its result to be the multilinear extension of the weight
`l'.wt` at these points. -/
def IsLink (n : ℕ) (q : Fin 4) (l : Top.Link R) (w : (ps pj : List (Lc R)) → M R (Lc R))
    (l' : Inner.Link E4) : Prop :=
  Vals φ σ l.tau n l'.pl ∧ l.base = linkBase q ∧ l.logLen = linkLen q ∧ l'.val = Walk.val φ σ l.value ∧
    ∀ ps pj, pj.length = linkLen q → Spec X σ (w ps pj) fun r => ∀ s j, Vals φ σ ps 6 s →
      Vals φ σ pj (linkLen q) j → Walk.val φ σ r =
        ∑ b ∈ range 64, ∑ x ∈ range (2 ^ linkLen q), eqv 6 s b * eqv (linkLen q) j x * l'.wt b x

/-- The claim `c` on the plane block holds `l'` as link 0. Its forms give the slot point (`n` coordinates) and the value
of `l'`, a bit point `b` of 6 coordinates and a word point `w` of 10. The weight of `l'` on bit i < 64 of word x <
2^14 is eq(b, i) times eq((w[0..8], 1, 1, 1, 1, w[8..10]), x). -/
def IsBlock (n : ℕ) (c : BitClaim R) (l' : Inner.Link E4) : Prop :=
  Vals φ σ c.row n l'.pl ∧ l'.val = Walk.val φ σ c.value ∧ ∃ b w, Vals φ σ c.bit 6 b ∧ Vals φ σ c.word 10 w ∧
    ∀ i < 64, ∀ x < 2 ^ 14, l'.wt i x = eqv 6 b i * eqv 14 (cat 8 w (cat 4 (fun _ => 1) (frm 8 w))) x

/-- The claim `c` on lane 31 holds `l'` as link 2. Its forms give the slot point (`n` coordinates) and the value of `l'`,
a bit point `b` of 6 coordinates and a word point `w` of 12. The weight of `l'` on bit i < 64 of word x < 2^12 is
eq(b, i) times eq(w, x). -/
def IsLane (n : ℕ) (c : BitClaim R) (l' : Inner.Link E4) : Prop :=
  Vals φ σ c.row n l'.pl ∧ l'.val = Walk.val φ σ c.value ∧ ∃ b w, Vals φ σ c.bit 6 b ∧ Vals φ σ c.word 12 w ∧
    ∀ i < 64, ∀ x < 2 ^ 12, l'.wt i x = eqv 6 b i * eqv 12 w x

/-- The forms `t` hold the leaving claim `c` of type 0, the claim on tables 8 and 9, with its row point of 20 coordinates
and its value. The list `t.col` has 20 forms, 14 for the word and then 6 for the bit. The column point of `c` has 21
coordinates: the 6 of the bit, the 14 of the word, then `t.lambda`. -/
def IsTable (t : TableClaim R) (c : Leaving E4) : Prop :=
  c.ty = 0 ∧ Vals φ σ t.row 20 c.pr ∧ t.col.length = 20 ∧
    Vals φ σ (t.col.drop 14 ++ t.col.take 14 ++ [t.lambda]) 21 c.pc ∧ c.val = Walk.val φ σ t.value

/-- The forms `v` hold the first words of the region CLEAR of half `π` for the clear items `t`, taken without the pairs of
Kw. The list has at most `Z.M.nclear` forms, and CLEAR without these pairs is zero from the end of the list on. Each
pair of Kw has its offset at or after the end of the list. -/
def IsRegion (Z : Digested) (t : Items K) (π : Fin 2) (v : List (Lc R)) : Prop :=
  Words σ v v.length ({ Z.M with kw := [] }.clearWord t π) ∧ v.length ≤ Z.M.nclear ∧
    (∀ j, v.length ≤ j → { Z.M with kw := [] }.clearWord t π j = 0) ∧ ∀ x ∈ Z.M.kw, v.length ≤ x.1

/-- The claim `c` on the record table is true. Its forms give a slot point `cs` of `Z.pins.n` coordinates and an address
point `cw` of 13. Its value is `Circuit.Unregistered.pt` on the rows `rowsOf Z.l` at these points, which is RT(cs, cw)
of section 4 of specs/unregistered-keys.md. -/
def IsPublic (Z : Digested) (c : MessageClaim R) : Prop :=
  ∃ cs cw, Vals φ σ c.slot Z.pins.n cs ∧ Vals φ σ c.row 13 cw ∧
    Walk.val φ σ c.value = Circuit.Unregistered.pt (algebraMap K E4 Circuit.xK) Z.pins.n (rowsOf Z.l) cs cw

/-- The forms `cw` hold 2,928 words `w`, and these are the digest words of `Z.l` in the order of the ring digest. For a
spare slot k < 16 and a word x < 512 of its plane block with `Inner.IsClear x`, put b = x div 16. Then `Z.l.clear k x`
is word 128 k + 16 (b - 7) + x mod 16 of `w` if b < 15, word 2,048 + 80 k + 16 (b - 20) + x mod 16 if b >= 15 and k <
11, and zero otherwise. -/
def IsDigest (Z : Digested) (cw : List (Lc R)) : Prop :=
  ∃ w : ℕ → K, Words σ cw 2928 w ∧ ∀ k < 16, ∀ x < 512, IsClear x →
    Fields.word (Z.l.clear k x).toNat =
      if x / 16 < 15 then w (16 * (8 * k + (x / 16 - 7)) + x % 16)
      else if k < 11 then w (16 * (128 + 5 * k + (x / 16 - 20)) + x % 16) else 0

variable {P G : Type} (p : Top.Pins) (Y : Parts R P G) (Z : Digested)

/-- The circuit's part for the arithmetic table and the link (sections 6 and 7 of specs/aggregate-inner-proof.md, as
changed for unregistered keys) follows the verifier. Assume that `c0` and `c1` hold the regions CLEAR of halves 0 and
1 for the clear items `t`. Then the rows force `Z.parts.machine t` to run on the steps `ss` from transcript state `m`
to `m'` with some output `o`. The part's forms hold link 0, link 2, the claim on O2, the claims on O3 and the four
claims on wirings of `o`, the claim on omega last. The values `o.u` and `o.u'` are the next two elements that the
transcript draws after `m'`. -/
def MachineOk (ss : List (Step K)) : Prop :=
  ∀ c0 c1, SpecT X σ (machine X.O p Y c0 c1) fun m r m' =>
    ∀ t, IsRegion σ Z t 0 c0 → IsRegion σ Z t 1 c1 →
      ∃ o, Runs X (Z.parts.machine t) ss m o m' ∧
        IsBlock φ σ Z.pins.n r.1.l o.link0 ∧ IsLane φ σ Z.pins.n r.1.a o.link2 ∧
        IsClaim φ σ Z.pins.g₁ (onC2 p r.1.toLinkOut) o.onC2 ∧
        List.Forall₂ (IsClaim φ σ Z.pins.g₁) (r.2.c3.map (onC3 p)) (List.ofFn o.onC3) ∧
        (r.2.wires ++ [r.1.omega]).length = 4 ∧ (∀ k : Fin 4,
          IsWire φ σ Z.data k.succ ((r.2.wires ++ [r.1.omega]).getD k ⟨[], [], []⟩) (o.wires k)) ∧
        o.u = elems X φ (ahead X [4, 4] m') 0 ∧ o.u' = elems X φ (ahead X [4, 4] m') 1

/-- The part `Y.pushLinks` draws two elements u and u' of four words each, which takes the transcript from `m` to `m'`.
The claim on the record table that it returns has the address point u'^(2^i) for i < 13 and the slot point u'^(2^(13 +
i)) for i < `Z.pins.n`, whatever its value is. Assume further that `l` holds `l₀` as link 0, that `a` holds `l₂` as
link 2, that `cw` holds the digest words, and that the claim on the record table is true. Then the part returns four
links, and with the programs `Y.linkEval` they hold `l₀`, link 1 at u, `l₂` and link 3 at u', in this order. -/
def LinksOk : Prop :=
  ∀ l a cw, SpecT X σ (Y.pushLinks l a cw) fun m r m' => ∃ ws, squeezes X [4, 4] m = some (ws, m') ∧
    Vals φ σ r.2.2.slot Z.pins.n (fun i => elems X φ ws 1 ^ 2 ^ (13 + i)) ∧
    Vals φ σ r.2.2.row 13 (fun i => elems X φ ws 1 ^ 2 ^ i) ∧
    ∀ l₀ l₂, IsBlock φ σ Z.pins.n l l₀ → IsLane φ σ Z.pins.n a l₂ → IsDigest σ Z cw → IsPublic φ σ Z r.2.2 →
      ∃ b : Fin 4 → Top.Link R, r.2.1 = List.ofFn b ∧ ∀ q, IsLink X φ σ Z.pins.n q (b q) (Y.linkEval r.1 q)
        (![l₀, Z.parts.link1 (elems X φ ws 0), l₂, Z.parts.link3 (elems X φ ws 1)] q)

/-- The circuit's part for the Boolean half and the closing rounds follows the verifier, for all weight programs `w` that
only add rows. Assume that `links` is four links which hold the links `l` with the programs `w`, and that `cnt` holds
the count `Z.l.s`. Assume also that `s.bind` holds the point `p₁` of the sample of O1, with `Z.pins.n` slot
coordinates and then 17 word coordinates. Then the rows force `Z.parts.boolean` to run on `l`, `p₁` and the value of
the sample, on the steps `ss` from `m` to `m'`, with some output `o`. The part's forms hold the claim of `o` on group
0 and its two claims on tables, the signature circuit's first and the block circuit's second. -/
def BooleanOk (ss : List (Step K)) : Prop :=
  ∀ s links cnt (w : ℕ → (ps pj : List (Lc R)) → M R (Lc R)),
    (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) →
    SpecT X σ (Y.boolean s links cnt w) fun m r m' => ∀ (a : Fin 4 → Top.Link R) l p₁, links = List.ofFn a →
      (∀ q, IsLink X φ σ Z.pins.n q (a q) (w q) (l q)) →
      s.bind.tau.length = Z.pins.n → Vals φ σ (s.bind.tau ++ s.bind.pJ) (Z.pins.n + 17) p₁ →
      Holds X σ cnt Z.l.s →
      ∃ o, Runs X (Z.parts.boolean l p₁ (Walk.val φ σ s.bind.value)) ss m o m' ∧
        IsPoint φ σ Z.pins.g₀ r.main o.1 ∧ IsTable φ σ r.sig o.2.1 ∧ IsTable φ σ r.block o.2.2

/-- For all weight programs `w` that only add rows, the two claims on tables that `Y.boolean` returns share one row part
of 20 forms and one form `lambda`. There are 17 forms `pj` and 6 forms `ps` from which both column parts are built.
The signature circuit's column part is pj[0..8], pj[12..17], the zero form, then `ps`. The block circuit's is
pj[0..7], pj[12..17], the zero form, the form `one X.O`, then `ps`. These are the column parts of claims 1 and 2 that
leave in section 5 of specs/unregistered-keys.md, with `ps` listed last. -/
def LeavesTwo : Prop :=
  ∀ s links cnt (w : ℕ → (ps pj : List (Lc R)) → M R (Lc R)),
    (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) → SpecT X σ (Y.boolean s links cnt w) fun _ r _ =>
      r.sig.row.length = 20 ∧ r.block.row = r.sig.row ∧ r.block.lambda = r.sig.lambda ∧
      ∃ pj ps : List (Lc R), pj.length = 17 ∧ ps.length = 6 ∧ r.sig.col = pj.take 8 ++ pj.drop 12 ++ [[]] ++ ps ∧
        r.block.col = pj.take 7 ++ pj.drop 12 ++ [[], one X.O] ++ ps

/-- The circuit's part for the opening follows the verifier, where `rd` reads from the part's output the opened rows and
the caps of all trees other than 1 to 3. Assume that `cap1`, `cap2` and `cap3`, the caps of O1, O2 and O3 (trees 1 to
3), are words and have seven words for each digest that `Ran.Any.sizes Z` fixes. Then each opened row names a tree
from 1 on that has a size, and it climbs under `salt` to the cap of that tree. Take further a claim `a` on group 0
that `main` holds, seven claims on group 1 that `cs` holds, trees `e` that have these caps from tree 4 on and hold the
opened rows, and any list `out` of leaving claims. Then `openingQ` runs over `e` on the steps `ss` from `m` to `m'`
and returns `out`. -/
def OpeningOk (c : Ran.Any.Class) (salt : ℕ → K) (rd : G → List (Paths.Opening K) × (ℕ → List K))
    (ss : List (Step K)) : Prop :=
  ∀ cap1 main cap2 cap3 cs, SpecT X σ (Y.opening cap1 main cap2 cap3 cs) fun m g m' =>
    let caps (i : ℕ) := if i = 1 then cap1.map (vk σ) else if i = 2 then cap2.map (vk σ)
      else if i = 3 then cap3.map (vk σ) else (rd g).2 i
    (∀ a ∈ cap1 ++ cap2 ++ cap3, IsWord σ a) →
    (∀ i ∈ [1, 2, 3], ∃ tr ∈ (Ran.Any.sizes Z)[i]?, (caps i).length = 7 * 2 ^ tr.1) →
    (∀ o ∈ (rd g).1, 1 ≤ o.tree ∧
      ∃ tr ∈ (Ran.Any.sizes Z)[o.tree]?, Ran.Any.Opens X c salt tr (caps o.tree) o) ∧
    ∀ (a : PointClaim E4) (cs' : Fin 7 → Inner.Claim E4) (Row : Type) [Inhabited Row]
      (wd : Row → ℕ → K) (e : Trees K Row) (out : List (Leaving E4)), IsPoint φ σ Z.pins.g₀ main a →
      List.Forall₂ (IsClaim φ σ Z.pins.g₁) cs (List.ofFn cs') → (∀ i, 4 ≤ i → e.cap i = caps i) →
      Holding wd e (rd g).1 → RunsQ X e (openingQ wd Ran.e4
        (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs' out) ss m out m'

end Aggregate.Iop.Fidelity.Top.Any
