import Refine.Flat.Proof.Soft
import Aggregate.Flat.Statement.DigestRing
/-! # The rounds in the order of the code

The rounds are written once, over any transcript. Reads and draws come in the order in which the code makes them, and
values are the sums that the models write. All claims and points lie in one field L. Tests that the code makes at its
end are not made here. -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Soft
open Aggregate.Flat (cat Ext after)
open Aggregate.Iop.Fields (K)

/-- What the rounds need of a transcript. An element of the field of coins has small words, and any element of L has
whole words. -/
structure Tape (σ L : Type) where
  (small whole : ℕ)
  (el big : (ℕ → Word) → L)
  /-- Proof words that are absorbed, proof words that are not, and words that the verifier absorbs. -/
  (words hint : ℕ → Soft σ (List Word))
  absorb : List Word → Soft σ Unit
  /-- Drawn words, with no nonce, or after the nonce that new words owe. -/
  (bare coin : ℕ → Soft σ (List Word))
  /-- A named nonce, and one that only coins from a subfield take. -/
  (grind grindSub : ℕ → Soft σ Unit)
  drawMap : Soft σ (L → L)

/-- A list of words from place a on. -/
def wordsAt (w : List Word) (a : ℕ) : ℕ → Word := fun i => w.getD (a + i) 0
/-- A step n times. The values stand at 0 to n - 1, and zero after them. -/
def many {σ A : Type} [Zero A] (a : Soft σ A) : ℕ → Soft σ (ℕ → A)
  | 0 => pure 0
  | n + 1 => do let p ← many a n; let x ← a; pure (Function.update p n x)
/-- The extension of a table of 2^a values. -/
def ext {L : Type} [Field L] (a : ℕ) (H p : ℕ → L) : L := ∑ l ∈ range (2 ^ a), eqv a p l * H l

namespace Tape
variable {σ L : Type} [Field L] (T : Tape σ L)

/-! ## Elements -/

def readE : Soft σ L := do let w ← T.words T.small; pure (T.el (wordsAt w 0))
def readEs (n : ℕ) : Soft σ (ℕ → L) := do
  let w ← T.words (T.small * n); pure fun i => if i < n then T.el (wordsAt w (T.small * i)) else 0
def readWholes (n : ℕ) : Soft σ (ℕ → L) := do
  let w ← T.words (T.whole * n); pure fun i => if i < n then T.big (wordsAt w (T.whole * i)) else 0
/-- A list that comes limb by limb. -/
def readList (n : ℕ) : Soft σ (ℕ → L) := do
  let w ← T.words (T.small * n); pure fun i => if i < n then T.el fun l => w.getD (l * n + i) 0 else 0
def drawE : Soft σ L := do let w ← T.coin T.small; pure (T.el (wordsAt w 0))
def drawWhole : Soft σ L := do let w ← T.coin T.whole; pure (T.big (wordsAt w 0))
def readOf {R : Type} (A : Ext R) : Soft σ R := do let w ← T.words A.reads; pure (A.read fun i => w.getD i 0)
def drawOf {R : Type} (A : Ext R) : Soft σ R := do let w ← T.bare A.draws; pure (A.draw fun i => w.getD i 0)

/-! ## Round forms. Each gives the new claim and the draw. -/

def plain (c : L) : Soft σ (L × L) := do
  let m ← T.readEs 2; let y ← T.drawE; pure (m 0 + y * (c + m 1 + y * m 1), y)
def cubic (c : L) : Soft σ (L × L) := do
  let m ← T.readEs 3; let y ← T.drawE; pure (m 0 + y * (c + m 1 + m 2 + y * (m 1 + y * m 2)), y)
def eqRound (d : ℕ) (p c : L) : Soft σ (L × L) := do
  let m ← T.readEs d; let y ← T.drawE; pure (c + p * ∑ i ∈ range d, m i + ∑ i ∈ range d, m i * y ^ (i + 1), y)
def eqDiff (p c : L) : Soft σ (L × L) := do
  let m ← T.readEs 2; let y ← T.drawE; pure (c + p * m 0 + y * (m 0 + m 1 + y * m 1), y)
/-- A round form on the listed coordinates, each of which its draw replaces. -/
def along (round : L → L → Soft σ (L × L)) : List ℕ → L × (ℕ → L) → Soft σ (L × (ℕ → L))
  | [], st => pure st
  | k :: ks, st => do let o ← round (st.2 k) st.1; along round ks (o.1, Function.update st.2 k o.2)
def plains (n : ℕ) (c : L) : Soft σ (L × (ℕ → L)) := along (fun _ => T.plain) (List.range n) (c, 0)

/-! ## The rounds over the two primes -/

section Primes
variable {F G : Type} [CommRing F] [CommRing G] (A : Ext F) (B : Ext G) (dig : Bool)

/-- A step over the digest's field, which a form with no digest leaves out. -/
def ifDigest (a : Soft σ G) : Soft σ G := if dig then a else pure 0
def bothRounds (g : ℕ) (step : ℕ → F → F → F → F → F) :
    List ℕ → (F × (ℕ → F)) × G × (ℕ → G) → Soft σ ((F × (ℕ → F)) × G × (ℕ → G))
  | [], st => pure st
  | k :: ks, st => do
    let a ← T.readOf A; let b ← T.readOf A
    let c ← ifDigest dig (T.readOf B); let d ← ifDigest dig (T.readOf B)
    T.grind g
    let x ← T.drawOf A
    let y ← ifDigest dig (T.drawOf B)
    bothRounds g step ks ((step k st.1.1 a b x, Function.update st.1.2 k x), after st.2.1 c d y, Function.update st.2.2 k y)
def digitRounds : List ℕ → G × (ℕ → G) → Soft σ (G × (ℕ → G))
  | [], st => pure st
  | k :: ks, st => do
    let c ← T.readOf B; let d ← T.readOf B; let y ← T.drawOf B
    digitRounds ks (after st.1 c d y, Function.update st.2 k y)
end Primes

/-- What the rounds over the primes leave. -/
structure Points (F G : Type) where
  (rho xs xu : ℕ → F)
  claim : F
  rho' : G
  (ys yu yg : ℕ → G)
  claim' : G
/-- The first draws, then the rounds on n bits of a slot, 8 of a coefficient and db of a digit. The claim on the digest
starts at start of its point. -/
def primes {F G : Type} [CommRing F] [CommRing G] (A : Ext F) (B : Ext G) (dig : Bool) (n db g₂ g₃ : ℕ) (start : G → G) :
    Soft σ (Points F G) := do
  T.grind g₂
  let tf ← many (T.drawOf A) n
  T.grindSub g₂
  let ρ ← many (T.drawOf A) 8
  let ρ' ← ifDigest dig (T.drawOf B)
  let a ← T.bothRounds A B dig g₃ (fun k c m₁ m₂ x => c - tf k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range n).reverse
    ((0, 0), start ρ', 0)
  let b ← T.bothRounds A B dig g₃ (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)
  let c ← T.digitRounds B (if dig then (List.range db).reverse else []) (b.2.1, 0)
  pure ⟨ρ, a.1.2, b.1.2, b.1.1, ρ', a.2.2, b.2.2, c.2, c.1⟩

/-! ## Product trees. A point holds nr coordinates of the row and then those of the position. -/

def layer (nr np a : ℕ) (st : L × (ℕ → L)) : Soft σ (L × (ℕ → L)) := do
  let map ← T.drawMap
  let o ← along (T.eqRound (2 ^ a)) (layerCoords nr np) (map st.1, st.2)
  let v ← T.readWholes (2 ^ a)
  let y ← many T.drawE a
  need (map (∏ j ∈ range (2 ^ a), v j) = o.1)
  pure (ext a v y, shiftIn nr a o.2 y)
def dense (nr : ℕ) : List ℕ → ℕ → L × (ℕ → L) → Soft σ (L × (ℕ → L))
  | [], _, st => pure st
  | a :: as, np, st => do let o ← T.layer nr np a st; dense nr as (np + a) o
def bot (nr w : ℕ) (st : L × (ℕ → L)) : Soft σ (BotOut L) := do
  let map ← T.drawMap
  let o ← T.plains (w + 8) (map (st.1 + 1))
  let rb := o.2
  let nib : ℕ → L := fun k => if k < 3 then rb (w + 5 + k) else rb 4
  let word : ℕ → L := fun k => rb (5 + k)
  let row := st.2
  let g := nr - 3
  let m := nr + w - 5
  let p : ℕ → L := fun i => if i < g then row (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4)) else row (i - (m + 6))
  let table ← T.readWholes 1
  let data ← T.readE
  need (map (table 0 * data) = o.1)
  let a ← along T.eqDiff (List.range (nr + w + 4)) (data + ∏ b ∈ range 4, (1 + rb b), p)
  let v ← T.readEs 2
  let y ← many T.drawE 1
  need (v 0 * v 1 = a.1)
  let c ← along T.eqDiff (List.range (nr + w + 4)) (v 0 + y 0 * (v 0 + v 1), a.2)
  let x ← T.readEs 4
  let f : ℕ → L := fun b => 1 + rb b + rb b * x b
  need (y 0 * (f 0 * f 1 + f 2 * f 3) = c.1 + f 0 * f 1)
  let ν ← many T.drawE 2
  let q := c.2
  pure ⟨fun t => if t < 3 then q (m + 6 + t) else q (t - 3), fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    cat 2 ν (drop m q), ext 2 x ν, rb, drop nr row, cat 4 nib word, table 0⟩
/-- The rounds that take the claim on c nibble coordinates to one value of the table of leaves. -/
def leafRounds (c : ℕ) (o : BotOut L) : Soft σ (L × (ℕ → L)) := do
  need (∀ k < c, 1 + o.tp k + o.rt k ≠ 0)
  let map ← T.drawMap
  let s ← along (T.eqRound 4) (List.range c) (map (o.dv / ∏ k ∈ range c, (1 + o.tp k + o.rt k)),
    fun k => o.tp k * o.rt k / (1 + o.tp k + o.rt k))
  let h ← T.readWholes 4
  need (map (∏ b ∈ range 4, (1 + o.rb b * h b)) = s.1)
  let y ← many T.drawE 2
  pure (ext 2 h y, cat 2 y s.2)
/-- With two tables, more rounds split the value. The result holds the map under which the value is claimed. -/
def table (c : ℕ) (two : Bool) (o : BotOut L) : Soft σ (L × (ℕ → L) × (L → L)) := do
  let s ← T.leafRounds c o
  if two then do
    let map ← T.drawMap
    let t ← along (T.eqRound 2) (List.range (c + 2)) (map s.1, s.2)
    pure (t.1, t.2, map)
  else pure (s.1, s.2, id)

/-- What the link leaves: the rows, the bases, the claim on bits and the claim on leaves. -/
structure Linked (L : Type) where
  V : ℕ → ℕ → ℕ
  eta : ℕ → L
  bits : BotOut L
  value : L
  point : ℕ → L
  map : L → L
/-- The link on held keys: 2^r rows of d words, and trees over 2^w words. -/
def link (d r w g : ℕ) (two : Bool) : Soft σ (Linked L) := do
  let v ← T.words (d * 2 ^ r)
  let V (y t : ℕ) : ℕ := if y < 2 ^ r ∧ t < d then (v.getD (d * y + t) 0).val else 0
  T.grind g
  let η ← many T.drawWhole d
  let τ ← many T.drawE r
  let c ← T.dense r (layers (w + 4)) 0 (ext r (fun y => ∏ t ∈ range d, η t ^ V y t) τ, τ)
  let o ← T.bot r w c
  let t ← T.table (w + 4) two o
  pure ⟨V, η, o, t.1, t.2.1, t.2.2⟩
/-- The claim on the planes that the link hands on. -/
def Linked.planes (l : Linked L) (r high : ℕ) : Link L :=
  ⟨cat (r - 4) (drop 4 l.bits.row) l.bits.word,
    fun bit i => eqv 10 (cat 4 l.bits.row (drop high l.bits.word)) i * eqv 6 l.bits.bit bit, l.bits.value⟩
/-- The test on the leaves, which come from one table of 2^a entries or from two. -/
def Linked.Leaves (l : Linked L) (two : Bool) (a : ℕ) (H₁ H₂ : ℕ → L) : Prop :=
  l.map (ext a H₁ l.point * if two then ext a H₂ l.point else 1) = l.value

/-! ## The circuit -/

variable [Algebra K L] (B : Bool8 K L) (n : ℕ)

/-- The claims that the zerocheck carries: links first, and then a sample if there is one. Claim i has the value val i
at the slot point pl i. weight gives their weight on words and bits from the coins, msg the public message at a row
point, and absorbed the words that the verifier absorbs first. -/
structure Carry (L : Type) where
  links : ℕ
  sample : Bool
  val : ℕ → L
  pl : ℕ → ℕ → L
  weight : (ℕ → L) → (ℕ → L) → L
  msg : (ℕ → L) → L
  absorbed : List (List Word)
def Carry.count (C : Carry L) : ℕ := C.links + if C.sample then 1 else 0

def slotRounds (ro : ℕ → L) : List ℕ → (L × L) × (ℕ → L) → Soft σ ((L × L) × (ℕ → L))
  | [], st => pure st
  | k :: ks, st => do
    let m ← T.readEs 4; let x ← T.drawE
    slotRounds ro ks ((st.1.1 + ro k * m 0 + x * (m 0 + m 1 + x * m 1), m 2 + x * (st.1.2 + m 3 + x * m 3)),
      Function.update st.2 k x)
/-- What the zerocheck leaves. -/
structure Middle (L : Type) where
  (z cb : L)
  (rt zo zt zy f moved : ℕ → L)
/-- The zerocheck, with the grinding values gz and gk of its first point and of the skip. -/
def middle (C : Carry L) (gz gk : ℕ) : Soft σ (Middle L) := do
  C.absorbed.forM T.absorb
  T.grindSub gz
  let ro ← many T.drawE (n + 7)
  let rt : ℕ → L := fun k => if k = 0 then B.r0 else ro (n + k - 1)
  let gs ← T.readList 63
  T.grindSub gk
  let z ← T.drawE
  let u ← many T.drawE C.count
  let s₁ ← T.slotRounds ro (List.range n).reverse ((B.skip (fun i => gs i) z, ∑ i ∈ range C.count, u i * C.val i), ro)
  let cb ← T.readE
  let mv ← many T.readE C.count
  need (s₁.1.2 = ∑ i ∈ range C.count, u i * eqPt n (C.pl i) s₁.2 * mv i)
  let s₂ ← along T.eqDiff (List.range 8).reverse (s₁.1.1 + cb, rt)
  let s₃ ← along (fun _ => T.cubic) (List.range 5).reverse (s₂.1, 0)
  let f ← T.readEs 4
  need ((∑ y ∈ range 32, eqv 5 s₃.2 y * B.zk y) * (f 0 * f 1 + f 2 * f 3) = s₃.1)
  pure ⟨z, cb, rt, s₁.2, s₂.2, s₃.2, f, mv⟩
/-- The linear check and the closing rounds. They leave a point on words and bits, and the value there. -/
def ending (C : Carry L) (M : Middle L) : Soft σ ((ℕ → L) × L) := do
  let a ← many T.drawE (6 + C.links)
  let D : Drawn L := ⟨B.lag M.z, a, M.rt, M.zt, M.zy⟩
  let s ← T.plains 19 (a 0 * M.f 0 + a 1 * M.f 1 + a 2 * M.f 2 + a 3 * M.f 3 + a 4 * M.cb + a 5 * M.moved C.links +
    ∑ i ∈ range C.links, a (6 + i) * M.moved i)
  let p := s.2
  let sel := ∑ j ∈ range B.s, eqv n M.zo j
  let e0 := eqv 19 p 0
  let v ← T.readE
  let t ← T.plains 20 (s.1 + (B.rr D p + C.weight a p) * v + sel * e0 * B.kr D)
  let m ← T.readEs 2
  need (t.1 = B.wrow D t.2 * (v * m 0 + e0 * (sel * (m 1 + C.msg t.2))))
  let x ← T.drawE
  need ((1 + x) * m 0 + x * e0 * m 1 = ∑ i ∈ range (2 ^ 20), ∑ j ∈ range (2 ^ 20),
    eqv 20 t.2 i * eqv 20 (cat 6 (drop 13 p) (cat 13 p fun _ => x)) j * slotTable L B.c i j)
  pure (p, v)
/-- Both parts. They leave a point on slots, a point on words and bits, and the value of the bits there. -/
def half (C : Carry L) (gz gk : ℕ) : Soft σ ((ℕ → L) × (ℕ → L) × L) := do
  let M ← T.middle B n C gz gk
  let e ← T.ending B n C M
  pure (M.zo, e.1, e.2)

end Tape
end Refine.Flat
