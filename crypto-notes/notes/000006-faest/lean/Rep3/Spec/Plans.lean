import Rep3.Spec.Party
/-!
# The hypotheses of `Secure` can be met

Every valid listing has valid settings, the arithmetic of the implemented check is a valid plan, and the implemented form of the hash
is injective. The proofs are in `Rep3/Protocol/Plain.lean`, `Implemented.lean` and `ImplementedForm.lean`.

`Transcript.plan` follows the crate `tf-check` of the Rust implementation; nothing is proved about the Rust code.
* It is the code's plan for checks of at most `2^20` blocks. For more, the code would fold more than five times.
* Only the arithmetic is the code's. Its messages and streams are also padded, split and encoded differently from `Party.lean`,
  as `Test/Replay/Rep3.lean` shows.
* The code pads a layer of inversions or of χ to a multiple of eight lanes, and checks the padding as products of zeros. They count among `ps`.
* That `tf-rep3` records every product as `Transcript.Records` says is a hypothesis. `GatesFit` shows that its gates fit our listings.
-/
namespace Faest.Rep3.Three
open List (range)

/-- The elements of `F₁₆`, numbered by their coordinates. -/
def nibble (i : Nat) : K := Subfield.F16.decode ((range 4).map i.testBit)

/-- The product of these variables. -/
def monomial (l : List Nat) : Monomial := fun i => l.count i

/-! ## A simple plan for any products -/

def isSmall (ps : List Product) (t : Nat) : Bool := ps[t]?.any (·.field != .big)

/-- One relation for each small product, one variable for each weight, and one fold. -/
def plainPlan (ps : List Product) : Plan :=
  let grids := (ps.length + 63) / 64
  let relation (t : Nat) : Relation := if isSmall ps t then ⟨[(1, t)], [(cell (.x t), cell (.y t))]⟩ else ⟨[], []⟩
  { vars := grids + ps.length
    point := nibble
    grids := (range grids).map fun h => ⟨monomial [h], 1, fun a b => relation (64 * h + 8 * a + b)⟩
    singles := ((range ps.length).filter (!isSmall ps ·)).map fun t => (monomial [grids + t], t)
    folds := [{ k := 32, length := (grids + ps.length + 31) / 32 }] }

def plainSettings : Settings := ⟨0, fun _ => { shamir _ := true }, fun before => plainPlan (unchecked before)⟩

def PlainPlanValid : Prop := ∀ ps, (plainPlan ps).Valid ps

def SettingsExist : Prop := ∀ (L : Listing) P, L.Valid P → ∃ B₀, ∀ B, B₀ ≤ B → Choice.Valid ⟨L, plainSettings⟩ P B

/-! ## The implemented check -/

inductive Kind where | inversion | chi | product
  deriving DecidableEq

/-- The right-hand side of each relation of a gate, as a sum of `c x y` for numbered operands `x` and `y`. -/
def Kind.relations : Kind → List (List (K × Nat × Nat))
  | .inversion => [[(1, 0, 1)], [(1, 2, 3)], [(1, 4, 2), (K.w, 4, 3)], [(1, 5, 0)], [(1, 5, 1)]]
  | .chi => [[(1, 1, 0), (K.g, 1, 2), (K.w, 3, 2), (K.g * K.w, 3, 4)], [(1, 4, 0)]]
  | .product => [[(1, 0, 1)]]

/-- A recorded gate: its operands, and for each relation the field and the numbers of its products. -/
structure Recorded where
  operands : List Secret := []
  results : List (Subfield × List Nat) := []

/-- A basis of `F₁₆` over the field. -/
def packing : Subfield → List K | .F2 => [1, K.g, K.w, K.g * K.w] | .F4 => [1, K.w] | .F16 => [1] | .big => []

def Recorded.operand (e : Recorded) (n : Nat) : Secret := e.operands.getD n fun _ => 0
def Recorded.terms (e : Recorded) (r : Nat) : List (K × Nat) := e.results[r]?.elim [] fun z => (packing z.1).zip z.2
def Recorded.relation (e : Recorded) (k : Kind) (r : Nat) : Relation :=
  ⟨e.terms r, (k.relations.getD r []).map fun t => (fun M => t.1 * e.operand t.2.1 M, e.operand t.2.2)⟩

/-- Product number `t` multiplies `x` and `y` in `F`. -/
def Multiplies (ps : List Product) (t : Nat) (F : Subfield) (x y : Secret) : Prop :=
  ps[t]?.map (·.field) = some F ∧ x.OfOperands ∧ y.OfOperands ∧
    ∀ s : State, let M := Memory.load ps (· s); M (.x t) * M (.y t) = x M * y M

/-- What `tf-rep3` records. -/
inductive Recorded.Of (ps : List Product) : Kind → Recorded → Prop where
  | unused {k} : Of ps k {}
  | inversion {a b c d s t ab cd sc sd ta tb} : Multiplies ps ab .F16 a b → Multiplies ps cd .F4 c d → Multiplies ps sc .F4 s c →
    Multiplies ps sd .F4 s d → Multiplies ps ta .F16 t a → Multiplies ps tb .F16 t b →
    Of ps .inversion ⟨[a, b, c, d, s, t], [(.F16, [ab]), (.F4, [cd]), (.F4, [sc, sd]), (.F16, [ta]), (.F16, [tb])]⟩
  | chi {x₀ x₁ x₂ x₃ x₄ z₀ z₁ z₂ z₃ z₄} : Multiplies ps z₀ .F2 x₀ x₁ → Multiplies ps z₁ .F2 x₁ x₂ → Multiplies ps z₂ .F2 x₂ x₃ →
    Multiplies ps z₃ .F2 x₃ x₄ → Multiplies ps z₄ .F2 x₄ x₀ → Of ps .chi ⟨[x₀, x₁, x₂, x₃, x₄], [(.F2, [z₀, z₁, z₂, z₃]), (.F2, [z₄])]⟩
  /-- a scalar times up to four bits of a vector -/
  | product {F x} (y : Nat → Secret) (zs : List Nat) : Secret.OfOperands x → (∀ z ∈ zs, Multiplies ps z F x (y z)) →
    Of ps .product ⟨[x, combine (((packing F).zip zs).map fun t => (t.1, y t.2))], [(F, zs)]⟩

/-- The gates of one kind are stored in tiles of 512 lanes, with 64 gates in each lane. -/
structure Transcript where
  /-- in the order of their first use -/
  kinds : List Kind
  tiles : Kind → Nat
  gate : Kind → (tile lane n : Nat) → Recorded
  /-- the products in `K`, which form groups of 512 -/
  large : List Nat

/-- The entries of the first toss. A run is 128 consecutive lanes. -/
inductive Coin where | theta | run (n : Nat) | relation (k : Kind) (n : Nat) | tile (k : Kind) (n : Nat) | group (n : Nat)
  deriving DecidableEq

/-- The lane at each place of a block, and its weight. -/
def laneAt (place : Nat) : Nat := 128 * (place % 4) + place / 4
def laneCoins (place : Nat) : List Coin := .run (laneAt place / 128) :: List.replicate (laneAt place % 128) .theta

/-- A sum of `c x y`, in which two consecutive terms with the same `x` become `c x (y + (c' / c) y')`. -/
def collect : List (K × Nat × Nat) → List (K × Nat × List (K × Nat))
  | [] => []
  | [t] => [(t.1, t.2.1, [(1, t.2.2)])]
  | t :: u :: rest =>
    if t.2.1 = u.2.1 then (t.1, t.2.1, [(1, t.2.2), (u.1 * t.1.inverse, u.2.2)]) :: collect rest
    else (t.1, t.2.1, [(1, t.2.2)]) :: collect (u :: rest)

/-- Cut each block of 512 entries into `k` parts. -/
def blockFold (k blocks : Nat) : Fold := ⟨k, blocks * (512 / k), fun i l => 512 * (l / (512 / k)) + 512 / k * i + l % (512 / k)⟩

def blockFolds : (parts : List Nat) → (blocks : Nat) → List Fold
  | [], b => [blockFold 32 b]
  | k :: ks, b => if b ≤ 64 then [blockFold 32 b] else blockFold k b :: blockFolds ks ((b + k - 1) / k)

namespace Transcript
variable (T : Transcript) (w r : Nat → K)

def groups : Nat := (T.large.length + 511) / 512
def allTiles : List (Kind × Nat) := T.kinds.flatMap fun k => (range (T.tiles k)).map (k, ·)

def coins : List Coin := .theta :: (range T.groups).map .group ++
  (T.kinds.reverse.flatMap fun k => (range (T.tiles k)).map (.tile k) ++ (range k.relations.length).map (.relation k)) ++ (range 4).map .run

def weight (l : List Coin) : Monomial := monomial (l.map T.coins.idxOf)
def value (c : Coin) : K := w (T.coins.idxOf c)

/-- Steps V1 and V2. -/
def start : Plan where
  vars := T.coins.length
  point := nibble
  grids := T.allTiles.flatMap fun (k, tile) => (range 512).flatMap fun place => (range k.relations.length).map fun n =>
    ⟨T.weight (.tile k tile :: .relation k n :: laneCoins place), (k.relations.getD n []).length,
      fun a b => (T.gate k tile (laneAt place) (8 * a + b)).relation k n⟩
  singles := (range T.large.length).map fun n => (T.weight (.group (n / 512) :: laneCoins (n % 512)), T.large.getD n 0)
  folds := []

/-- The weighted sum of the relations of a gate. A tile gives one block for each term. -/
def terms (k : Kind) : List (K × Nat × List (K × Nat)) :=
  collect <| (range k.relations.length).flatMap fun n => (k.relations.getD n []).map fun t => (T.value w (.relation k n) * t.1, t.2)

def blocks : Nat := (T.allTiles.map fun t => match t.1 with | .inversion => 4 | .chi => 3 | .product => 1).sum + T.groups

/-- The factor that each block has in `u`. -/
def scales : List K := (T.allTiles.flatMap fun (k, tile) => (T.terms w k).map fun t => T.value w (.tile k tile) * t.1) ++
  (range T.groups).map fun n => T.value w (.group n)

/-- Step V3. -/
def vectors : Pairs :=
  let p := T.start
  let atPoint := (square (range 8)).map fun (a, b) => (p.basis 8 a (r 0) * p.basis 8 b (r 1), 8 * a + b)
  (T.allTiles.flatMap fun (k, tile) => (T.terms w k).flatMap fun t => (range 512).map fun place =>
    let folded (x : Nat) := combine (atPoint.map fun q => (q.1, (T.gate k tile (laneAt place) q.2).operand x))
    (combine [(T.value w (.tile k tile) * t.1 * productOf (laneCoins place) (T.value w), folded t.2.1)],
     combine (t.2.2.map fun y => (y.1, folded y.2)))) ++
  p.singles.flatMap fun s => weighted (p.weightOf w s.1) [(cell (.x s.2), cell (.y s.2))]

def plan : Plan := { T.start with
  rewrite w r _ := T.vectors w r
  folds := blockFolds [4, 8, 16, 32] T.blocks
  scale w l := if T.blocks ≤ 64 then (T.scales w).getD (l / 16) 1 else 1 }

/-- The transcript holds all the products `ps`, at any places. -/
structure Records (ps : List Product) : Prop where
  kinds : T.kinds.Nodup
  gates : ∀ k tile lane n, (T.gate k tile lane n).Of ps k
  all : ∀ t, t < ps.length → t ∈ T.large ∨ ∃ k ∈ T.kinds, ∃ tile < T.tiles k, ∃ lane < 512, ∃ n < 64, ∃ r < k.relations.length,
    t ∈ ((T.gate k tile lane n).terms r).map (·.2)

end Transcript

def ImplementedPlanValid : Prop := ∀ (T : Transcript) ps, T.Records ps → T.plan.Valid ps

/-! ## The implemented hash -/

/-- Coordinate `c` of an element with `k` coordinates `x`, in the code's basis, which is `1, w, w², w³` for `F₁₆`. -/
def codeCoord (k : Nat) (x : Nat → Bool) (c : Nat) : Bool :=
  if k = 4 then [x 0, x 1 ^^ x 2, x 1 ^^ x 3, x 3].getD c false else x c

/-- A layer of `count` masked products in each lane, listed lane by lane for each of them. The code hashes one row for each coordinate,
padded to words of 64 bits. -/
def slicedManner (shamir : Product → Bool) (k count lanes : Nat) : Manner :=
  let width := 64 * ((lanes + 63) / 64)
  { shamir, extra := count * k * (width - lanes)
    form v := (range (count * k * width)).map fun i =>
      i % width < lanes && codeCoord k (fun b => v.getD ((i / width / k * lanes + i % width) * k + b) false) (i / width % k) }

def ImplementedFormKeeps : Prop := ∀ shamir k count lanes, (slicedManner shamir k count lanes).Keeps (count * lanes * k)

end Faest.Rep3.Three
