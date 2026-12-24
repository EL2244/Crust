import Aggregate.Circuit.Statement.Fidelity.GadgetMeaning
import Aggregate.Circuit.Statement.Fidelity.Paths
import Aggregate.Circuit.Statement.Fidelity.TranscriptMeaning
/-! # What the circuit rows force for rounds, Merkle paths, caps and query indices

This module states what the circuit's rows force for the gadgets of the inner proof's opening. These gadgets are the
Plain rounds of section 1 of specs/aggregate-inner-proof.md, the fold of a list at a point, the climb of a Merkle
path to a cap, and the query indices of section 9 packed 21 bits to a word. It defines rounds on words, the climb and
opening of a row against a cap, and the sums that a query adds. The final statement `PathStmt` claims that each gadget
forces these facts for every model of the two fields and every assignment of words, under the hypotheses `Laws` and
`Shifts`. All fields have characteristic 2, and a digest is a function from places to words, read at places 0 to 6. -/

open Finset

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R)

/-- `Shifts` requires that `X.wd (2 ^ i)` times `X.wd (2 ^ j)` equals `X.wd (2 ^ (i + j))` whenever i + j < 64. It is one
more law on the model of words, besides those of `Laws`. -/
def Shifts : Prop := ∀ i j, i + j < 64 → X.wd (2 ^ i) * X.wd (2 ^ j) = X.wd (2 ^ (i + j))

/-- `Rounds n m h m' h' ys` says that n rounds of the form Plain lead from the machine `m` and claim `h` to the machine
`m'` and claim `h'`. Each round reads two elements c0 and c2 of four words, draws a challenge y of four words, and
sets the claim to c0 + y (claim + c2 + y c2). The list `ys` holds the challenges lowest first, so the first one drawn
is last. -/
def Rounds : ℕ → Mach K → R → Mach K → R → List R → Prop
  | 0, m, h, m', h', ys => m' = m ∧ h' = h ∧ ys = []
  | n + 1, m, h, m', h', ys => ∃ c0 c2 y m₁ rest, c0.length = 4 ∧ c2.length = 4 ∧
      ((m.element X c0).element X c2).squeeze X 4 = some (y, m₁) ∧ ys = rest ++ [elem X y] ∧
      Rounds n m₁ (elem X c0 + elem X y * (h + elem X c2 + elem X y * elem X c2)) m' h' rest

/-- `ClimbsBy node top steps x cur kids` says that the digest `cur` at index `x` climbs to the digest `top`, with the
steps and the nodes' word lists listed from the leaves up. A step `a` has 2^a children: the node's words `ws` number 7
* 2^a, `cur` equals their seven-word block at position x mod 2^a, and the climb goes on from `node ws` at index x /
2^a. With both lists empty, `cur` must equal `top` on all seven words, and lists of unequal length make the claim
false. -/
def ClimbsBy (node : List K → ℕ → K) (top : ℕ → K) : List ℕ → ℕ → (ℕ → K) → List (List K) → Prop
  | [], _, cur, [] => ∀ i < 7, cur i = top i
  | a :: steps, x, cur, ws :: kids => ws.length = 7 * 2 ^ a ∧
      (∀ i < 7, cur i = ws.getD (7 * (x % 2 ^ a) + i) 0) ∧
      ClimbsBy node top steps (x / 2 ^ a) (node ws) kids
  | _, _, _, _ => False

/-- `Opens` says that `row` at index `x` opens against `cap`, whose entries are in index order. The quotient `x /
2^(steps.sum)` must name an entry of `cap`. The inner hash of `row` under domain `dl`, salted with `salt` and `tag`,
must climb by `ClimbsBy` through `kids` to that entry, with nodes hashed under domain `dn`. -/
def Opens (salt : ℕ → K) (tag : K) (dl dn : ℕ) (steps : List ℕ) (cap : List (List K)) (x : ℕ)
    (row : List K) (kids : List (List K)) : Prop :=
  x / 2 ^ steps.sum < cap.length ∧ ClimbsBy (hashT X salt dn tag)
    (fun i => (cap.getD (x / 2 ^ steps.sum) []).getD i 0) steps x (hashT X salt dl tag row) kids

/-- An opened row of a Merkle tree. `tree` names the tree, `x` is the row's index, and `row` holds the row's words. `kids`
holds the words of the nodes above the row, lowest first. -/
structure Opening (K : Type) where
  (tree x : ℕ)
  row : List K
  kids : List (List K)

/-- `omega basis x` is cm(x): the sum of the words `basis` lists at the set bits i of `x`, for i below the length of
`basis`. With `basis` the Cantor basis cb_0, cb_1, ..., it is the point of row `x` of the code. -/
def omega (basis : List ℕ) (x : ℕ) : K :=
  ∑ i ∈ range basis.length, if x.testBit i then X.wd (basis.getD i 0) else 0

variable (σ : ℕ → K)

/-- `wordAt σ l i` is the element of the word field that form `i` of the list `l` takes under the assignment `σ`. A place
past the end of `l` reads as the empty form. -/
noncomputable def wordAt (l : List (Lc R)) (i : ℕ) : K := vk σ (l.getD i [])

open Classical in
/-- The number that the list of bit forms `b` spells under the words `σ`, lowest bit first. It is the sum of 2^i over the
places i below the length of `b` at which the form evaluates to 1. -/
noncomputable def spelled (b : List (Lc R)) : ℕ :=
  ∑ i ∈ range b.length, if evs σ b i = 1 then 2 ^ i else 0

/-- The opening that the words `σ` give to the recorded opening `o`. It keeps the tree of `o`, takes as index the number
that the bits of `o` spell, and reads the row and the words of each node above it through `vk`. -/
noncomputable def Opn.read (o : Opn R) : Opening K :=
  ⟨o.tree, spelled σ o.bits, o.row.map (vk σ), o.kids.map (List.map (vk σ))⟩

/-- `Sels σ ss es x` says that, step by step, the selectors of each step of width e name the e low bits x mod 2^e, after
which x is divided by 2^e for the next step. It holds once the steps run out, and fails if the selectors run out
first. -/
def Sels : List (List (Lc R)) → List ℕ → ℕ → Prop
  | _, [], _ => True
  | [], _ :: _, _ => False
  | s :: ss, e :: es, x => Sel σ s e (x % 2 ^ e) ∧ Sels ss es (x / 2 ^ e)

/-- `Fields X σ fs x` says that `x` is below 2^(21 |fs|) and that form k of `fs` holds the k-th field of 21 bits of `x`,
lowest first. -/
def Fields (fs : List (Lc R)) (x : ℕ) : Prop :=
  x < 2 ^ (21 * fs.length) ∧ ∀ k < fs.length, Holds X σ (fs.getD k []) (x / 2 ^ (21 * k) % 2 ^ 21)

/-- `rowSum` is what an opened row adds to the sum of the queries. For a row of words it sums each word c below `t.wd`
times its weight: `hi` at 0 times the column weight from `t.weights` if given, else `hi` at (`t.col0` + c) / l times
`lo` at (`t.col0` + c) mod l, where l is the least power of two at or above the length of `lo`. For a row of elements it sums each element, made of
four words low limb first, at place j times `hi` at j / l times `lo` at j mod l. -/
def rowSum (words : Bool) (t : Opened R) (lo hi : List (Lc R)) (row : List K) : R :=
  let l := pow2 lo.length
  if words then ∑ c ∈ range t.wd, algebraMap K R (row.getD c 0) * match t.weights with
    | some v => evs σ hi 0 * evs σ v c
    | none => evs σ hi ((t.col0 + c) / l) * evs σ lo ((t.col0 + c) % l)
  else ∑ j ∈ range ((t.wd + 3) / 4),
    elem X ((row.drop (4 * j)).take 4) * (evs σ hi (j / l) * evs σ lo (j % l))

/-- `PathBase σ wd Φ b p` says that the row of the path `p` has `wd` forms, each a word, and that its output `p.out` comes
from `b` by the steps `Φ` that run with the calls hashing the row. -/
def PathBase {β : Type} (wd : ℕ) (Φ : ℕ → List (Lc R) → β → β → Prop) (b : β) (p : Path R β) : Prop :=
  p.row.length = wd ∧ (∀ a ∈ p.row, IsWord σ a) ∧ After Φ ((wd - 1) / 16) 0 p.row b p.out

/-- `PathAt` says that the path `p` climbs at the index `x`. The hash of its row under the domain `dl` goes up through the
nodes `p.kids`, hashed under the domain `dn` with the salt and tag as words, by the widths `steps`, to the digest
`p.cur`. -/
def PathAt {β : Type} (salt : ℕ → Lc R) (tag : Lc R) (dl dn : ℕ) (steps : List ℕ) (p : Path R β)
    (x : ℕ) : Prop :=
  let h := fun dom => hashT X (fun l => vk σ (salt l)) dom (vk σ tag)
  ClimbsBy (h dn) (wordAt σ p.cur) steps x (h dl (p.row.map (vk σ))) (p.kids.map (List.map (vk σ)))

/-- The claims on the round gadgets. `turns` carries an invariant through a loop of turns and through a fold over a list;
`readRound` reads two elements and draws one challenge; `round` and `plain` make one and n rounds of `Rounds`.
`foldList` forces a list of 2^|r| entries and returns its multilinear extension at `r`, and `foldListWith` does the
same once `lo` is the eq table of the first min(|r|, 4) coordinates of `r`. -/
structure RoundClaims : Prop where
  turns : ∀ (ι α : Type) (f : α → ι → T R α) (I : List ι → Mach K → α → Prop) (l : List ι) (a : α),
    (∀ done i rest b, l = done ++ i :: rest →
      SpecT X σ (f b i) fun m c m' => I done m b → I (done ++ [i]) m' c) →
    (SpecT X σ (turnsT f l a) fun m r m' => I [] m a → I l m' r) ∧
      SpecT X σ (eachFoldT X.O l a f) fun m r m' => I [] m a → I l m' r
  readRound : SpecT X σ (readRound X.O) fun m r m' =>
    ∃ m₁ m₂, ReadE X σ m r.1 m₁ ∧ ReadE X σ m₁ r.2.1 m₂ ∧ ChalE X σ m₂ r.2.2 m'
  round : ∀ t, SpecT X σ (round X.O t) fun m r m' => Rounds X 1 m (ev σ t) m' (ev σ r.1) [ev σ r.2]
  plain : ∀ t n, SpecT X σ (plain X.O t n) fun m r m' =>
    Rounds X n m (ev σ t) m' (ev σ r.1) (r.2.map (ev σ))
  foldList : ∀ g r, Spec X σ (foldList X.O g r) fun c => g.length = 2 ^ r.length ∧
    ev σ c = ∑ j ∈ range (2 ^ r.length), eqv r.length (evs σ r) j * evs σ g j
  foldListWith : ∀ g r lo, Spec X σ (foldListWith X.O g r lo) fun c =>
    g.length = 2 ^ r.length ∧ lo.length = 2 ^ min r.length 4 ∧
    ((∀ i < lo.length, evs σ lo i = eqv (min r.length 4) (evs σ r) i) →
      ev σ c = ∑ j ∈ range (2 ^ r.length), eqv r.length (evs σ r) j * evs σ g j)

/-- The claims on Merkle paths. `first` and `climbPath` give a path whose row has `wd` words and an index x below 2^(sum
of steps) that its bits spell and at which it climbs, and `first` also has its selectors name x; `second`, given
selectors `g`, has the path climb at every index that `g` names. `selectCap` forces a group of 2^s cap entries and
bits that spell an n below 2^s with `cur` equal to entry n. `opens` says that a path at x ending at cap entry e opens
its row at x + 2^(sum of steps) e, and `spelled` reads back the number that bits spell. -/
structure PathClaims : Prop where
  first : ∀ (β : Type) salt tag dl dn wd steps (f : ℕ → List (Lc R) → β → M R β) Φ b,
    (∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) →
    Spec X σ (climbPathSel X.O salt tag dl dn wd steps none f b) fun p => PathBase σ wd Φ b p ∧
      ∃ x < 2 ^ steps.sum, Spells σ p.bits steps.sum x ∧ Sels σ p.sels steps x ∧
        PathAt X σ salt tag dl dn steps p x
  second : ∀ (β : Type) salt tag dl dn wd steps g (f : ℕ → List (Lc R) → β → M R β) Φ b,
    (∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) →
    Spec X σ (climbPathSel X.O salt tag dl dn wd steps (some g) f b) fun p => PathBase σ wd Φ b p ∧
      ∀ x, Sels σ g steps x → PathAt X σ salt tag dl dn steps p x
  climbPath : ∀ salt tag dl dn wd steps, Spec X σ (climbPath X.O salt tag dl dn wd steps) fun p =>
    p.row.length = wd ∧ (∀ a ∈ p.row, IsWord σ a) ∧
      ∃ x < 2 ^ steps.sum, Spells σ p.bits steps.sum x ∧ PathAt X σ salt tag dl dn steps p x
  selectCap : ∀ group cur, Spec X σ (selectCap X.O group cur) fun b => ∃ s, group.length = 2 ^ s ∧
    ∃ n < 2 ^ s, Spells σ b s n ∧ ∀ i < 7, wordAt σ cur i = wordAt σ (group.getD n []) i
  opens : ∀ (β : Type) salt tag dl dn steps (p : Path R β) (cap : List (List (Lc R))) x e,
    PathAt X σ salt tag dl dn steps p x → x < 2 ^ steps.sum → e < cap.length →
    (∀ i < 7, wordAt σ p.cur i = wordAt σ (cap.getD e []) i) →
    Opens X (fun l => vk σ (salt l)) (vk σ tag) dl dn steps (cap.map (List.map (vk σ)))
      (x + 2 ^ steps.sum * e) (p.row.map (vk σ)) (p.kids.map (List.map (vk σ)))
  spelled : ∀ (b : List (Lc R)) e, ∀ x < 2 ^ e, Spells σ b e x → spelled σ b = x

/-- The claims on index words. `indexFields` cuts bits that spell x into ceil(|bits| / 21) forms that hold x by `Fields`.
`bindIndex` forces ceil(|fields| / 3) words with values iw and widths of at most 21 bits, so that each field q holds
(iw(q mod |words|) >> 21 floor(q / |words|)) mod 2^width_q + fixed_q, as the query indices of section 9 of specs/aggregate-inner-proof.md. -/
structure IndexClaims : Prop where
  indexFields : ∀ bits, Spec X σ (indexFields X.O bits) fun fs =>
    fs.length = (bits.length + 20) / 21 ∧
      ∀ x < 2 ^ bits.length, Spells σ bits bits.length x → Fields X σ fs x
  bindIndex : ∀ words fields widths fixed, Spec X σ (bindIndex X.O words fields widths fixed) fun _ =>
    words.length = (fields.length + 2) / 3 ∧ widths.length = fields.length ∧
    fixed.length = fields.length ∧ (∀ w ∈ widths, w ≤ 21) ∧
    ∃ iw : ℕ → ℕ, (∀ a < words.length, Holds X σ (words.getD a []) (iw a)) ∧
      ∀ xs : ℕ → ℕ, (∀ q < fields.length, Fields X σ (fields.getD q []) (xs q)) →
        ∀ q < fields.length, xs q =
          iw (q % words.length) / 2 ^ (21 * (q / words.length)) % 2 ^ widths.getD q 0 + fixed.getD q 0

/-- `QueryClaim` states what the gadget checking a set of queries forces. The steps and cap bits add to the depth, and for
each of the t queries there is an index below 2^depth that its bits spell and its fields hold, with rows of each
tree's width and caps of 2^capb entries. Once the index's bits above its free bits equal the fixed high part of its
family and member, the row opens at that index in each tree. The returned sum starts at `u` and, query by query,
becomes `gamma` times the sum plus the product over b < n of (q_b + cm(x_q >> b)) plus the `rowSum` of each tree's
row. -/
def QueryClaim : Prop :=
  ∀ salt basis (s : QuerySet R) lo hi q gamma u,
    Spec X σ (checkQueries X.O salt basis s lo hi q gamma u) fun r =>
      let t := (strata s.fam).length
      s.steps.sum + s.capb = s.depth ∧ (∀ f ∈ s.fam, f ≤ s.capb) ∧ r.2.1.length = t ∧
      r.2.2.length = t ∧
      let rows := fun j (i : Fin s.trees.length) => ((r.2.2.getD j {}).rows.getD i []).map (vk σ)
      let kids := fun j (i : Fin s.trees.length) =>
        ((r.2.2.getD j {}).kids.getD i []).map (List.map (vk σ))
      ∃ xs : ℕ → ℕ,
        (∀ j < t, xs j < 2 ^ s.depth ∧ Spells σ (r.2.2.getD j {}).bits s.depth (xs j) ∧
          Fields X σ (r.2.1.getD j []) (xs j) ∧ ∀ i,
          (rows j i).length = s.trees[i].wd ∧ s.trees[i].cap.length = 2 ^ s.capb ∧
          (xs j / 2 ^ (freeBits s.depth s.fam).getD j 0 = ((strata s.fam).getD j (0, 0)).2 →
            Opens X (fun l => vk σ (salt l)) (vk σ s.tag) s.dl s.dn s.steps
              (s.trees[i].cap.map (List.map (vk σ))) (xs j) (rows j i) (kids j i))) ∧
        ev σ r.1 = (List.range t).foldl (fun a j => ev σ gamma * a +
          ∏ b ∈ range s.n, (evs σ q b + algebraMap K R (omega X basis (xs j >>> b))) +
          ∑ i, rowSum X σ s.words s.trees[i] lo hi (rows j i)) (ev σ u)

/-- `PathStmt` claims that for all fields K and R with a model `X` that meets `Laws` and `Shifts`, and for every
assignment `σ`, the claims `RoundClaims`, `PathClaims`, `IndexClaims` and `QueryClaim` all hold. -/
def PathStmt : Prop :=
  ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (σ : ℕ → K),
    Laws X lb → Shifts X → RoundClaims X σ ∧ PathClaims X σ ∧ IndexClaims X σ ∧ QueryClaim X σ

end Aggregate.Iop.Fidelity.Paths
