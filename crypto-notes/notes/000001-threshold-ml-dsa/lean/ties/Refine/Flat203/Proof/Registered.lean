import Refine.Flat203.Proof.Opening
import Aggregate.Registered.Statement
/-! # The check on registered keys, in the order of the code -/
noncomputable section
namespace Refine.Flat203.Reg
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Refine.Flat Refine.Flat.Tape
open Aggregate.Flat (cat Ext eqR after p)
open Aggregate.Flat3 (Frame Srt Val Dig nine five F9 G5)
open Aggregate.Registered (Pub Mid Out Rows OnEntries Coins Sys onPlace onShift position pointQ pointP field)
open Aggregate.Iop.Fields (K)

section Primes
variable {σ L F G : Type} [Field L] [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (T : Tape σ L) (A : Ext F) (B : Ext G) (P : Pub)

/-- The shown digest at a point. -/
def shownAt (ρ : G) : G := ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) * ∑ v ∈ range 4096,
  ρ ^ v * (algebraMap _ G (P.shown ci 0 v) + B.x * algebraMap _ G (P.shown ci 1 v))

/-- The claimed sums over keys with their coins, and the points and claims that the rounds on places leave. -/
structure Places (F G : Type) where
  (key φ ph : ℕ → F)
  mat : G
  ph' : ℕ → G
  cr : F
  cr' : G
@[inherit_doc Places]
def places : Soft σ (Places F G) := do
  let key ← many (T.readOf A) 7
  let mat ← T.readOf B
  let φ ← many (T.drawOf A) 7
  let o ← T.digitRounds B (List.range' 2 4).reverse (mat, 0)
  let t ← T.bothRounds A B true 0 (fun _ => after) (List.range 2).reverse ((∑ k ∈ range 7, φ k * key k, 0), o)
  pure ⟨key, φ, t.1.2, mat, t.2.2, t.1.1, t.2.1⟩

variable (x : Points F G) (pl : Places F G)
/-- The weights of the 13 segments. -/
def weightOf (k : ℕ) : F := let all := ∑ i ∈ range 256, onPlace x.rho x.xu i
  if k < 6 then pl.key k else if k < 12 then -all * algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (k - 6) else -all * A.x ^ 6
/-- The target of the records over F, and the factor of the digest. -/
def target : F := let set := ∑ j ∈ range P.s, eqR P.n x.xs j
  x.claim + 524091 * set * ∑ k ∈ range 5, pl.key k - set * ∑ k ∈ range 6, weightOf A x pl (6 + k) -
    A.x ^ 6 * eqR 8 x.xu 0 * pl.key 6
@[inherit_doc target]
def factor : G := (∑ ci ∈ range (2 ^ P.cut.lc), eqR P.cut.lc (fun k => x.yg (4 + k)) ci * B.x ^ (2 * ci)) * pl.mat -
  (∑ u ∈ range 256, eqR 8 x.yu u * x.rho' ^ (16 * u)) * ∑ f ∈ range P.cut.errors, if P.rounded then
    eqR P.n x.ys (P.s + f / P.cut.fr) * eqR (4 + P.cut.lc) x.yg (f % P.cut.fr) * (P.cut.dropped f).2 *
      B.x ^ ((P.cut.dropped f).1.val + 2 * P.cut.cipher f) * x.rho' ^ (f % 16) else 0
/-- The model's state before the second table. -/
def mid : Mid F G := ⟨x.rho, x.xs, x.xu, pl.φ, pl.ph, weightOf A x pl, x.rho', x.ys, x.yu, x.yg, pl.ph', pl.cr,
  target A P x pl, pl.cr', x.claim', factor B P x pl⟩

/-- The queries to tree 0 with their coins, and the rows and siblings that answer them. -/
structure Queried (F G : Type) where
  xs : List ℕ
  γ : F
  γ' : G
  (rows sibs : List Word)
/-- The row that answers query i. -/
def Queried.row (q : Queried F G) (i j : ℕ) : ℕ :=
  (((q.rows.drop (136 * (distinct q.xs).idxOf (q.xs.getD i 0))).take 136).getD j 0).val
variable (o : Mid F G) (q : Queried F G)
/-- What the opened rows add to the claims on the folds. -/
def fromRows : F := ∑ i ∈ range P.tq, q.γ ^ (i + 1) * ∑ c ∈ range 148, Pub.foldWeight A o c * (field (q.row i) (23 * c) 23 : F)
@[inherit_doc fromRows]
def fromRows' : G := ∑ i ∈ range P.tq, q.γ' ^ (i + 1) * ∑ c ∈ range 64, eqR 6 o.ph' c *
  ((field (q.row i) (3404 + 41 * c) 41 : G) + B.x * (field (q.row i) (3404 + 41 * (64 + c)) 41 : G))
/-- The claims before the rounds on the folds. -/
def start : F × G :=
  (o.cr + fromRows A P o q + q.γ ^ (P.tq + 1) * o.cv, o.cr' + fromRows' B P o q + q.γ' ^ (P.tq + 1) * o.cv')
/-- The queries, and the points and claims that the rounds on the folds leave. -/
structure Folds (F G : Type) extends Queried F G where
  xz : ℕ → F
  yz : ℕ → G
  claim : F
  claim' : G
/-- The queries under a nonce of g bits, for digests of hw words, and the rounds from the claims that first gives. -/
def folds (g hw : ℕ) (first : Queried F G → F × G) : Soft σ (Folds F G) := do
  T.grind g
  let w ← T.bare P.tq
  let γ ← T.drawOf A
  let γ' ← T.drawOf B
  let xs := w.map fun v => position v.val
  let rows ← T.hint ((distinct xs).length * 136)
  let sibs ← T.hint (siblings 23 (distinct xs) * hw)
  let q : Queried F G := ⟨xs, γ, γ', rows, sibs⟩
  let t ← T.bothRounds A B true 0 (fun _ => after) (List.range (P.n + 6)).reverse (((first q).1, 0), (first q).2, 0)
  pure ⟨q, t.1.2, t.2.2, t.1.1, t.2.1⟩

variable (f : Folds F G)
/-- The weights of entries and of records. -/
def onEntries : F := (∑ i ∈ range 256, eqR 8 (cat 6 f.xz o.ph) i * onPlace o.ρ o.xu i) *
  (∑ j ∈ range P.s, eqR P.n o.xs j * eqR P.n (fun k => f.xz (6 + k)) (P.index j)) + ∑ i ∈ range P.tq, f.γ ^ (i + 1) *
  ∏ b ∈ range (P.n + 6), (1 - f.xz b + f.xz b * algebraMap _ F (pointQ (f.xs.getD i 0) ^ 2 ^ b))
@[inherit_doc onEntries]
def onEntries' : G := (∑ i ∈ range 4096, eqR 12 (cat 6 f.yz o.ph') i * onShift o.ρ' o.yu o.yg i) *
  (∑ j ∈ range P.s, eqR P.n o.ys j * eqR P.n (fun k => f.yz (6 + k)) (P.index j)) + ∑ i ∈ range P.tq, f.γ' ^ (i + 1) *
  ∏ b ∈ range (P.n + 6), (1 - f.yz b + f.yz b * algebraMap _ G (pointP (f.xs.getD i 0) ^ 2 ^ b))
@[inherit_doc onEntries]
def onRecords : F := f.γ ^ (P.tq + 1) * ∑ y ∈ range (2 ^ (P.n + 2)),
  eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * eqR (P.n + 6) f.xz (16 * y)
@[inherit_doc onEntries]
def onRecords' : G := f.γ' ^ (P.tq + 1) * o.S * ∑ y ∈ range (2 ^ (P.n + 2)),
  eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) y * eqR (P.n + 6) f.yz (16 * y)
/-- The model's state after the rounds on the folds, for the long sums V. -/
def out (V : ℕ → ℕ → ℕ) : Out F G :=
  { o with
    V := V, xz := f.xz, yz := f.yz, be₀ := onEntries P o f, be₁ := onRecords P o f, be₀' := onEntries' P o f
    be₁' := onRecords' P o f }
/-- The long sums at their points. -/
def longF (V : ℕ → ℕ → ℕ) : F := ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => f.xz (P.e + k)) y * A.of (V y)
@[inherit_doc longF]
def longG (V : ℕ → ℕ → ℕ) : G := ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => f.yz (P.e + k)) y * B.of fun k => V y (9 + k)
end Primes

section Trees
variable {σ L : Type} [Field L] (T : Tape σ L)

/-- What the tree of powers leaves: the values ya with their coin, the end of the rounds on them, the value there, the
claim on bits and the claim on leaves. -/
structure Powers (L : Type) where
  ya : ℕ → L
  lt : L
  twisted : L × (ℕ → L)
  vb : L
  bits : BotOut L
  leaves : L × (ℕ → L)
/-- The tree of powers over 2^(e+1) places. -/
def powers (e : ℕ) : Soft σ (Powers L) := do
  let ya ← T.readEs 23
  let lt ← T.drawE
  let t ← T.plains (e + 6) (∑ a ∈ range 23, lt ^ a * ya a)
  let vb ← T.readE
  let n ← T.dense (e + 1) (layers 6) 5 (vb, t.2)
  let b ← T.bot (e + 1) 7 n
  let s ← T.leafRounds 11 b
  pure ⟨ya, lt, t, vb, b, s⟩
/-- The long sums from their low words and the words of their high bits. -/
def sumsOf (P : Pub) (low high : List Word) (y k : ℕ) : ℕ :=
  (if y < 2 ^ P.r ∧ k < 14 then (low.getD (14 * y + k) 0).val else 0) + if 9 ≤ k then
    2 ^ 64 * field (fun i => (high.getD i 0).val) ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0
/-- What the trees leave: a link with the three values on its sides, and the tree of powers. -/
structure Grown (L : Type) extends Linked L where
  vals : ℕ → L
  powers : Powers L
/-- The long sums and the trees, under a nonce of g bits. -/
def trees (P : Pub) (g : ℕ) : Soft σ (Grown L) := do
  let hx := P.e - 4
  let low ← T.words (14 * 2 ^ P.r)
  let high ← T.words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64)
  let V := sumsOf P low high
  T.grind g
  let η ← many T.drawWhole 14
  let τ ← many T.drawE P.r
  let n ← T.dense P.r (layers hx) 0 (ext P.r (fun y => ∏ t ∈ range 14, η t ^ V y t) τ, τ)
  let va ← T.readE
  let sg ← many T.drawE 2
  let c ← T.dense P.r (layers 12) (hx + 2)
    ((eqv 2 sg 0 + eqv 2 sg 2) * va + eqv 2 sg 1 * n.1 + eqv 2 sg 3, cat (P.r + hx) n.2 sg)
  let b ← T.bot P.r (hx + 10) c
  let v ← T.readEs 3
  let sd := eqv 2 (drop (hx + 8) b.word)
  Soft.need (b.value = sd 0 * v 0 + sd 1 * (1 + b.word 7) * v 1 + sd 2 * eqv 4 (drop 4 b.word) 0 * v 2)
  let t ← T.table (hx + 14) true b
  let w ← powers T (hx + 4)
  pure ⟨⟨V, η, b, t.1, t.2.1, t.2.2⟩, v, w⟩

namespace Grown
variable (l : Grown L) (r hx : ℕ)
/-- The point on the rows that the nodes serve. -/
def served : ℕ → L := cat hx (drop 8 l.bits.word) l.bits.row
/-- The three claims that leave. -/
def planes : Link L := ⟨cat (r + hx - 4) (drop 4 (l.served hx)) l.bits.word,
  fun bit i => eqv 10 (cat 4 (l.served hx) (drop 2 l.bits.word)) i * eqv 6 l.bits.bit bit, l.vals 0⟩
@[inherit_doc planes]
def entries : OnEntries L := ⟨cat 4 l.bits.word (l.served hx), drop 4 l.bits.word, l.bits.bit, l.vals 1⟩
@[inherit_doc planes]
def records : OnEntries L := ⟨cat 4 l.bits.word (l.served hx), fun _ => 1, l.bits.bit, l.vals 2⟩
variable [Fintype L] (o : Rows)
/-- The three tests on the tree of powers. -/
def Powered : Prop := let w := l.powers
  w.twisted.1 = ext2 (o.hx + 5) 5 (fun x g => ∑ a ∈ range 23, w.lt ^ a * o.twist l.point a x g) w.twisted.2 * (w.vb + 1) ∧
    w.bits.BitHolds (o.hx + 5) 7 o.digit ∧ w.leaves.1 = ext 13 (Rows.square l.eta) w.leaves.2
/-- The test on the leaves. -/
def Leaved : Prop := l.value = (ext (o.hx + 16) (o.first l.eta) l.point + eqv 2 (drop (o.hx + 14) l.point) 1 *
  (1 + l.point 13) * ∑ a ∈ range 23, l.powers.ya a ^ 2 ^ a) * ext (o.hx + 16) (o.second l.eta) l.point
end Grown

variable [Algebra K L] [Fintype L]
/-- The claims that the zerocheck carries: the link l, whose words are absorbed, and the sample v at the point u. -/
def carry (Y : L) (n s : ℕ) (w : ℕ → BitVec 64) (l : Link L) (u : ℕ → L) (v : L) (absorbed : List Word) : Carry L where
  links := 1
  sample := true
  val i := if i = 0 then l.val else v
  pl i := if i = 0 then l.pl else u
  weight a q := a 6 * Bool8.linkWeight 10 l q + a 5 * (Aggregate.Registered.bool8 Y s w).sampleWeight (drop n u) q
  msg := msgAt w
  absorbed := [absorbed]
end Trees

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)] (y : Sys) (P : Pub)
/-- The digests, states and values of the hash of the suite c. -/
abbrev DigOf : Type := Dig (F := Aggregate.Registered.frame c)
@[inherit_doc DigOf]
abbrev StOf : Type := St (F := Aggregate.Registered.frame c)
@[inherit_doc DigOf]
abbrev HashOf : Type := Cell (Srt (F := Aggregate.Registered.frame c)) → Val
variable (g : HashOf c)
/-- The tape of the suite. -/
abbrev tapeOf : Tape (StOf c) E := tapeWhole (F := Aggregate.Registered.frame c) g c.d fun w => c.limbs fun i => w i
/-- A root, and the sample's points on n bits of slots and wb bits of words with its value. -/
def sample (n wb : ℕ) : Soft (StOf c) (DigOf c × (ℕ → E) × (ℕ → E) × E) := do
  let root ← (tapeOf c g).words c.hw
  let slot ← many (tapeOf c g).drawE n
  let word ← many (tapeOf c g).drawE wb
  let v ← (tapeOf c g).readE
  pure (digOf (F := Aggregate.Registered.frame c) root, slot, word, v)
/-- The three claims on the second table. -/
def secondClaims (s : DigOf c × (ℕ → E) × (ℕ → E) × E) (k r : OnEntries E) (t : ℕ) : Claim E :=
  if t = 0 then ⟨s.2.1, s.2.2.1, fun b => algebraMap K E (Fields.word (2 ^ b)), s.2.2.2⟩
  else if t = 1 then ⟨k.entry, k.word, eqv 6 k.bit, k.val⟩ else ⟨r.entry, r.word, eqv 6 r.bit, r.val⟩
/-- The zerocheck, the opening of both tables and the test that nothing is left. -/
def rest (w : ℕ → BitVec 64) (s₁ s₂ : DigOf c × (ℕ → E) × (ℕ → E) × E) (l : Grown E) : Soft (StOf c) Unit :=
  letI := Aggregate.Registered.frame c; do
  let hx := P.e - 4
  let l₀ := l.planes P.r hx
  let z ← (tapeOf c g).half (Aggregate.Registered.bool8 c.Y P.s w) P.n
    (carry c.Y P.n P.s w l₀ (cat P.n s₁.2.1 s₁.2.2.1) s₁.2.2.2 (c.absorbed P.n l₀)) 0 0
  let v := y.levels.headD ⟨0, 0, 0, 0, 0⟩
  openingJoined g (tapeOf c g) ⟨y.n, 13, y.lo, 0, 1⟩ ⟨y.n + 6, 3, y.second.n, 3, 8⟩ P.slots y.first.rate y.first.queries
    y.second.rate y.second.queries (2 ^ (v.fold - 1) + 2 ^ (y.second.n + v.fold - (y.first.n + 1))) v y.levels.tail y.pow
    s₁.1 s₂.1 ⟨z.1, z.2.1, eqv 6 (drop 13 z.2.1), z.2.2⟩ (secondClaims c s₂ (l.entries hx) (l.records hx))
  fun s => Soft.need (s.rest = []) s
/-- The tests that the code makes at its end. -/
def Ends (rg : DigOf c) (o : Mid F9 G5) (f : Folds F9 G5) (l : Grown E) : Prop :=
  let rows := P.rows nine five (out P o f l.V)
  (Opens (F := Aggregate.Registered.frame c) g 0 23 136 (distinct f.xs) f.rows f.sibs rg ∧
    longF nine P f l.V = f.claim ∧ longG five P f l.V = f.claim') ∧ l.Powered rows ∧ l.Leaved rows
/-- The check after the known words, on the words w of the message and under the root rg of tree 0. -/
def check (w : ℕ → BitVec 64) (rg : DigOf c) : Soft (StOf c) Unit := do
  let _ ← (tapeOf c g).words 4
  let s₁ ← sample c g P.n 13
  let x ← (tapeOf c g).primes nine five true P.n (4 + P.cut.lc) c.g₂ 0 (shownAt five P)
  let pl ← places (tapeOf c g) nine five
  let s₂ ← sample c g (P.n + 6) 3
  let o := mid nine five P x pl
  let f ← folds (tapeOf c g) nine five P y.gr c.hw (start nine five P o)
  let l ← trees (tapeOf c g) P (P.top - c.less)
  rest c y P g w s₁ s₂ l
  Soft.need (Ends c P g rg o f l)

end Refine.Flat203.Reg
