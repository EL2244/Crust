import Block.Joined.Layout.Names
/-! # The value of each step as a formula in names, public signs and opened values -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Layout
open Classical Finset MoulinUnaided.Box Shared.Games
open MoulinTracked.Lines (p18)
open MoulinTracked.Signer (lines18)

/-- The values that the program opens. -/
inductive Lab | tie (m : Mask) | good (c : Cand) | o (x : Fin 2) | Y (l : Fin 6) | Δ (p : Spot) | cube (i : Trit)
deriving Fintype
/-- The kind, the parameter row, the opened squares, the toss that tests a dealing, the public signs, and all that was opened since. -/
structure View where (k : Kind) (r : Proof.Row) (sq : Sign → Fp) (g : Toss) (pub : p18.Public) (sh : Lab → Fp)
variable (V : View)
/-- The formula of a mask. -/
def cell (m : Mask) : Lin := atom (.cell (.mask m))
/-- The formula of a value with no square and no row. -/
def plain (p : Place) : Lin := atom (.cell (.plain p))
/-- The formula of a product. -/
def prod (p : Pr) : Lin := atom (.prod p)
/-- The opened tie to `m`. -/
abbrev View.tie (m : Mask) : Fp := V.sh (.tie m)

/-- A sign: its source over the root of the opened square. -/
def View.sign (s : Sign) : Lin := (root (V.sq s))⁻¹ • atom (.cell (.sign s))
/-- The bit of a sign. -/
def View.bit (s : Sign) : Lin := (2 : Fp)⁻¹ • (1 + V.sign s)
/-- The square of a value that is tied to a square mask. -/
def View.square (β : Blind) : Lin := let d := V.tie (.blind β)
  d ^ 2 • 1 + (2 * d) • cell (.blind β) + prod (.blind β)
/-- The product of two bits, from the square of their sum. -/
def View.both (β : Blind) (x y : Lin) : Lin := (2 : Fp)⁻¹ • (V.square β - x - y)
/-- The product of two values that are tied to a pair of masks. -/
def View.twins (r r' : Mask) (p : Pr) : Lin :=
  (V.tie r * V.tie r') • 1 + V.tie r • cell r' + V.tie r' • cell r + prod p
/-- The product of a row's key and one of its masks. -/
def View.rowProd (r : RowId) (l : Fin 3) (i : Fin r.size) : Lin :=
  prod (.row r l i) + (if (V.k.place i).val = 0 then 0 else V.tie (.key r (V.k.place i) l)) • cell (.mask r i)
/-- The first place of a row. -/
def RowId.first (r : RowId) : Fin r.size := ⟨0, by cases r <;> simp [RowId.size]⟩
/-- Value `l` of the row's key. -/
def alpha (r : RowId) (l : Fin 3) : Lin := cell (.key r r.first l)

/-- A number, with the products of its pairs of bits. -/
def View.num (n : NumId) : Num n.g Lin :=
  ⟨fun p => V.bit (.bit n p.1 p.2), fun i => V.both (.pair n i) (V.bit (.bit n i 1)) (V.bit (.bit n i 0))⟩
/-- The candidates of key generation that passed, in order. -/
def View.goods : List (Fin 6) := (List.finRange 6).filter fun c => V.sh (.good (.key c)) = 1
/-- The candidate that masks test `x` of the key. -/
def View.chosen (x : Fin 2) : Num 22 Lin := V.num (.cand (.key (V.goods.getD x 0)))
/-- The cap of test `x`. -/
def View.cap (x : Fin 2) : ℕ := ![V.r.cap0, V.r.cap1] x
/-- The segments of a comparison before its first round. -/
def View.start : Cmp → List (Lin × Lin)
  | .th i j => (List.finRange 23).reverse.map ((V.num (.U i (.ofNat 12 (min j 11)))).segment (lines18.threshold j))
  | .good c => (List.finRange 22).reverse.map ((V.num (.cand c)).segment Moulin.P)
  | .cap x s => let o := V.sh (.o x)
    (List.finRange 22).reverse.map ((V.chosen x).segment (if s = 0 then o.val + 1 else (o - V.cap x).val))
/-- One round, from segment `2 j` on. -/
def View.round (c : Cmp) (r : Fin 5) : ℕ → List (Lin × Lin) → List (Lin × Lin)
  | j, x :: y :: l => (x.1 + V.both (.round c r (.ofNat 12 j) 0) x.2 y.1,
      if l = [] then 0 else V.both (.round c r (.ofNat 12 j) 1) x.2 y.2) :: round c r (j + 1) l
  | _, l => l
/-- The segments before round `r`. -/
def View.segs (c : Cmp) : ℕ → List (Lin × Lin)
  | 0 => V.start c
  | r + 1 => V.round c (.ofNat 5 r) 0 (segs c r)
/-- The bit of a comparison. -/
def View.less (c : Cmp) : Lin := ((V.segs c 5).headD 0).1
/-- The products of top bits that need no join. -/
def given (x : Num 22 Lin) (T : Finset (Fin 7)) : Lin := if T = ∅ then 1 else if T = {1, 2} then x.pair 19
  else if T = {3, 4} then x.pair 20 else if T = {5, 6} then x.pair 21
  else ∑ j ∈ T, x.bit (.ofNat 22 ((37 + j) / 2), .ofNat 2 (37 + j))
/-- The products after `n` levels of joins. -/
def View.sets (i : Tn) (c : Fin 2) : ℕ → Finset (Fin 7) → Lin
  | 0, T => given (V.num (.cand (.try i c))) T
  | n + 1, T => (joinOf T).elim (sets i c 0 T) fun j => V.both (.join i c T) (sets i c n (T ∩ j.1)) (sets i c n (T ∩ j.2))
/-- One-hot bit `j`. -/
def View.hot (i : Tn) (c : Fin 2) (j : Fin 120) : Lin :=
  let ones : Finset (Fin 7) := {e | j.val.testBit e}; ∑ T with ones ⊆ T, (-1 : Fp) ^ #(T \ ones) • V.sets i c 2 T

/-- The cube of a source `a`, as `(a^2 - l) a + l a`. -/
def View.cube (i : Trit) : Lin := V.tie (.tw i) • atom (.cell (.source i)) + prod (.tw i)
/-- The trit of a source. -/
def View.trit (i : Trit) : Lin := (unity - unity ^ 2)⁻¹ •
  ((cubeRoot (V.sh (.cube i)))⁻¹ • atom (.cell (.source i)) - (cubeRoot (V.sh (.cube i)))⁻¹ ^ 2 • prod (.sq i))
/-- The key. -/
def View.s : Both Lin := keyOn V.trit
/-- A pair of vectors by its 2,816 places. -/
def whole (x : Both Lin) (c : ℕ) : Lin := if c < 1280 then nth x.1 c else nth x.2 (c - 1280)
/-- The transform of each polynomial. -/
def slots (x : Both Lin) : Both Lin := (ntts x.1, ntts x.2)
/-- The weighted sum over the polynomials of the products `p`. -/
def paired (a b : Fp) (p : ℕ → Lin) : Fin 256 → Lin :=
  a • ∑ j, poly (fun c : Fin (5 * 256) => p c) j + b • ∑ j, poly (fun c : Fin (6 * 256) => p (1280 + c)) j
/-- Slot `k` of a polynomial of the key times slot `255 - k`. -/
def View.mirror (c : ℕ) : Lin := let τ := Factors.gm (.ofNat 11 (c / 256)) (.ofNat 128 (min (c % 256) (255 - c % 256)))
  V.twins (.left τ) (.right τ) (.twin τ)
/-- The vector `Γ'` of the key, with the weights 1 and 16. -/
def View.gm (i : Fin 128) : Lin := nth (intt (paired 1 16 V.mirror)) i
/-- The mask of the key vector: the first three masks of each key row. -/
def masks : KeyVec Lin := fun b a => cell (.mask (.key b) (a.castLE (show 3 ≤ 9 by decide)))
/-- The values to which the tag row is tied: the key vector in key generation, and its mask in other runs. -/
def View.v : KeyVec Lin := if V.k = .keygen then .of V.s V.gm else masks
/-- Their tags, from the tag row. -/
def View.tags : KeyVec Lin := fun b c => let i (a : Fin 3) : Fin 2946 := ⟨3 * b + a, by omega⟩
  ∑ l, ∑ a, coords (Y ^ (l.val + a.val)) c • (V.tie (.mask .tag (i a)) • alpha .tag l + V.rowProd .tag l (i a))
/-- The name of each dealt value at the point 0. -/
def Kind.base (k : Kind) (p : Place) : Name := match k, p with
  | .keygen, p => .plain p
  | _, .inl (.inl x) => .mask (.mask (.key x.1) (x.2.castLE (show 3 ≤ 9 by decide)))
  | _, .inl (.inr (.inl l)) => .mask (.key .tag RowId.tag.first l)
  | .block, .inr l => .mask (.mask (.cover ⟨l / 3, by omega⟩ ⟨l % 3, by omega⟩) 0)
  | _, p => .plain p
/-- Its formula. -/
def View.base (p : Place) : Lin := atom (.cell (V.k.base p))
/-- The vector `s₂ + q qm`. -/
def View.rest : Vec 6 Lin := fun c => V.s.2 c + (q : Fp) • ∑ j, (2 : Fp) ^ j.val • V.bit (.qm c j)
/-- The value that test `x` of the key reads: the first entry of `Γ'`, or the sum of the squares of the others. -/
def View.tested (x : Fin 2) : Lin := if x = 0 then V.gm 0 else ∑ i, V.square (.gram i)
/-- The bit of test `x`. -/
def View.passes (x : Fin 2) : Lin :=
  V.less (.cap x 0) - V.less (.cap x 1) + if (V.sh (.o x)).val < V.cap x then 1 else 0

/-- The two sums of a line. -/
def View.short : p18.Line → Lin := Box.short V.pub (fun p => V.sign (.pt p)) fun x => V.sign (.own x.1 x.2)
def View.long : p18.Line → Lin := Box.long V.pub (fun p => V.sign (.pt p)) fun x => V.sign (.own x.1 x.2)
/-- Their product, the entry of the line. -/
def View.entry (l : p18.Line) : Lin := V.twins (.left (.line l)) (.right (.line l)) (.twin (.line l))
/-- A nonce coordinate: the mixed value times a sign. -/
def View.nx (v : Coord) : Lin := (root (V.sq (.sg v)))⁻¹ • (V.tie (.sg v) • atom (.cell (.sign (.sg v))) + prod (.sg v))
/-- The noise `E` of an attempt. -/
def View.gn (i : Tn) : Lin :=
  ∑ j, (2 : Fp) ^ (31 + min j.val 11) • V.less (.th i j) + ∑ j, (2 : Fp) ^ (j.val % 31) • V.bit (.nb i j)
/-- The first candidate of an attempt that passed. -/
def takenBy (sh : Lab → Fp) (i : Tn) : Option (Fin 2) :=
  if sh (.good (.try i 0)) = 1 then some 0 else if sh (.good (.try i 1)) = 1 then some 1 else none
/-- That candidate in the view. -/
abbrev View.taken (i : Tn) : Option (Fin 2) := takenBy V.sh i
/-- The transform of the nonce's product with the key mask. -/
def View.cross (i : Tn) : Fin 256 → Lin := paired V.r.sc1 V.r.sc2 fun c =>
  V.twins (.mask (.gate i) (.ofNat 3201 c)) (.copy (Tn.triple i) (Tn.slot i) (.ofNat 2816 c)) (.cross i (.ofNat 2816 c))
/-- Value `l` of the mask `φ`. -/
def veil (i : Tn) (l : Fin 3) : Lin := cell (.mask (.cover i (l.castLE (by decide))) 0)

/-- The value that mask `i` of a row is tied to. It is read only for masks that have a tie. -/
def View.masked : (r : RowId) → ℕ → Lin
  | .tag, i => V.v.at i
  | .key b, i => if i < 6 then nth (alpha .tag) (i - 3) else nth (V.tags b - fun a => plain (.inl (.inr (.inr (b, a))))) (i - 6)
  | .tie _, i => nth (if V.k = .keygen then V.s.1 else masks.s.1) i
  | .bits, i => nth V.passes i
  | .tz x, i => if i < 5 then nth (meet V.s.1 V.rest x ∘ .inl) i else nth (meet V.s.1 V.rest x ∘ .inr) (i - 5)
  | .gate t, i => if i < 2816 then whole (slots (Box.slice V.nx t)) i else if i < 3072 then nth (V.cross t) (i - 2816)
      else if i < 3200 then nth masks.gm (i - 3072) else V.gn t + (V.num (.cand (.try t ((V.taken t).getD 0)))).val
  | .cell t, i => nth (V.hot t ((V.taken t).getD 0)) i
  | .cover t g, _ => ext (veil t) (spot g)
  | _, _ => 0
/-- The value whose square a square mask serves. -/
def View.blinded : Blind → Lin
  | .pair n i => V.bit (.bit n i 1) + V.bit (.bit n i 0)
  | .round c r j s => let l := V.segs c r; let y := l.getD (2 * j + 1) 0
    (l.getD (2 * j) 0).2 + if s = 0 then y.1 else y.2
  | .join i c T => (joinOf T).elim 0 fun j => V.sets i c 1 (T ∩ j.1) + V.sets i c 1 (T ∩ j.2)
  | .gram i => V.gm i.succ
/-- The value that each mask is tied to. -/
def View.tiedTo : Mask → Lin
  | .key r _ l => alpha r l
  | .mask r i => V.masked r i
  | .blind β => V.blinded β
  | .left (.gm b i) => whole (slots V.s) (256 * b + i)
  | .right (.gm b i) => whole (slots V.s) (256 * b + (255 - i))
  | .left (.line l) => V.short l
  | .right (.line l) => V.long l
  | .sg v => Box.mixed V.entry v
  | .copy _ _ x => whole (turned (ntts masks.s.1), turned (ntts masks.s.2)) x
  | .tw i => prod (.sq i)
/-- The formula that each opening opens. -/
def View.told : Lab → Lin
  | .tie m => V.tiedTo m - cell m
  | .good c => V.less (.good c)
  | .o x => V.tested x + (V.chosen x).val
  | .Y l => said V.g V.base l
  | .Δ p => Auth.of V.v (alpha .tag) V.tags p - V.base (.inl p)
  | .cube i => V.cube i
end Block.Joined.Layout
