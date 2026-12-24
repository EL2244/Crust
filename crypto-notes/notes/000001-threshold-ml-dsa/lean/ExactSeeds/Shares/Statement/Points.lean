import ExactSeeds.Statement.Protocol
import SeedEngine.Statement.Check
/-! # Runs on shares: rings, wires, places and streams

After the message the parties compute on *points* of degree `f`. Bits have points in a ring `E`, and residues modulo `p` and
modulo `q` have points in their own fields. Each of the three has a *check field*. This file holds the sizes and public rules of the
engine, the wires that batches and key generation hand over, the places of an attempt, and the streams. Panels read the online set, the
approvers, the place and, at Band, the places in doubt, but not the attempt. A block count may be 1.

| here | in `proofs/yedoma.md` |
|-|-|
| `Seat` | a slot of the test |
| `Place`, `Spot` | a place of Table 2; a place of any kind, those of the check among them |
| `One`, `Msg`, `Ver` | values at the places of one attempt, of a run, and of Verdict |
| `Hand` | the points of one party, or the values |
| `Seen`, `Sight` | a party's view of one attempt, and of a run |
| `most`, `deep`, `lay` | the cap on a run, a bound on levels, and the order of products | -/
noncomputable section
namespace ExactSeeds.Shares
open Classical Finset Function Common
open SeedEngine (Points Sets Nodes)

/-- The three rings of values: bits, residues modulo `p`, and residues modulo `q`. -/
inductive Rg | two | short | long
  deriving DecidableEq
instance : Fintype Rg := ⟨{.two, .short, .long}, fun x => by cases x <;> simp⟩
instance : Fintype Part := ⟨{.low, .kept, .fresh}, fun x => by cases x <;> simp⟩
@[reducible] def Rg.size : Rg → ℕ | .two => 2 | .short => 1021 | .long => q
instance (c : Rg) : NeZero c.size := ⟨by cases c <;> decide⟩
/-- The values of a ring. -/
abbrev Rg.V (c : Rg) := ZMod c.size

/-! ## Places, products and wires -/

/-- A slot of the test, by its part and number. -/
abbrev Seat (σ : Slots) := (P : Part) × Fin (σ.count P)
/-- Places on bits: a bit of `w₁`, and Mark. -/
inductive BitPlace (σ : Slots) | top (k : Fin (6 * 256)) (i : Fin 4) | mark (s : Seat σ)
/-- Places modulo `p`: Fetch, which is kept, and Shift. -/
inductive ShortPlace (σ : Slots) | fetch (s : Seat σ) (h : Fin s.1.height) | shift (s : Seat σ)
/-- Places modulo `q`. -/
inductive LongPlace | low (k : Fin (6 * 256)) | band (k : Fin (6 * 256)) | release (i : Fin (5 * 256))
instance (σ : Slots) : Fintype (BitPlace σ) := Fintype.ofEquiv _ (proxy_equiv% BitPlace σ)
instance (σ : Slots) : Fintype (ShortPlace σ) := Fintype.ofEquiv _ (proxy_equiv% ShortPlace σ)
instance : Fintype LongPlace := Fintype.ofEquiv _ (proxy_equiv% LongPlace)
/-- The places of Table 2 for one attempt, by ring. -/
@[reducible] def Place (σ : Slots) : Rg → Type | .two => BitPlace σ | .short => ShortPlace σ | .long => LongPlace
instance (σ : Slots) : (c : Rg) → Fintype (Place σ c) | .two | .short | .long => inferInstance
/-- The products of check 1 when it folds: three for each Mark; one for each part and `ι`, in which the rows of Fetch join;
and one for each slot and `h` of Shift. -/
@[reducible] def Product (σ : Slots) : Rg → Type
  | .two => Seat σ × Fin 3
  | .short => ((P : Part) × Fin P.width) ⊕ ((s : Seat σ) × Fin s.1.height)
  | .long => Empty
instance (σ : Slots) : (c : Rg) → Fintype (Product σ c) | .two | .short | .long => inferInstance

/-- Wires of bits. A slot belongs to an attempt (low part) or to a part of a nonce, which `x` names. -/
inductive BitWire
  | top (x : Name) (k : Fin (6 * 256)) (i : Fin 4) | rows (x : Name) (P : Part) (j h : ℕ)
  | columns (x : Name) (P : Part) (j l : ℕ) | lam (x : Name) (P : Part) (j : ℕ)
/-- Wires modulo `p`: the vectors `a` and `b`, the mask `ζ`, and the key. -/
inductive ShortWire
  | a (x : Name) (P : Part) (j h : ℕ) | b (x : Name) (P : Part) (j i : ℕ) | zeta (x : Name) (P : Part) (j : ℕ)
  | key₁ (i : Fin (5 * 256)) | key₂ (k : Fin (6 * 256))
/-- Wires modulo `q`: parts of nonces, gates, and the key. -/
inductive LongWire
  | kept (x : Name) (i : Fin (3 * 256)) | fresh (x : Name) (i : Fin (2 * 256)) | gate (x : Name) (k : Fin (6 * 256))
  | key₁ (i : Fin (5 * 256)) | key₂ (k : Fin (6 * 256))
/-- The addresses of carried and lasting wires, by ring. -/
@[reducible] def Wire : Rg → Type | .two => BitWire | .short => ShortWire | .long => LongWire
/-- The batch that gives a wire out, or none for the key. -/
def Wire.batch : (c : Rg) → Wire c → Option ℕ
  | .two, .top x .. | .two, .rows x .. | .two, .columns x .. | .two, .lam x .. => some x.1
  | .short, .a x .. | .short, .b x .. | .short, .zeta x .. => some x.1
  | .long, .kept x _ | .long, .fresh x _ | .long, .gate x _ => some x.1
  | _, _ => none
/-- Bit `i` of a value of the high bits. -/
def bitOf (w : ZMod 16) (i : Fin 4) : ZMod 2 := (w.val.testBit i).toNat
/-- The value of a wire, as the functionality for batches holds it, under the matrix `A` and the key `s`. -/
def Wire.value {ρ : Rule} (A : Mat) (s : Pair) (h : Held ρ) : (c : Rg) → Wire c → c.V
  | .two, .top x k i => bitOf (tops (A.app (modq (h.nonce x))) k) i
  | .two, .rows x P j n => (h.slot x P j).A n
  | .two, .columns x P j l => (h.slot x P j).B l
  | .two, .lam x P j => (h.slot x P j).lam
  | .short, .a x P j n => (h.slot x P j).a n
  | .short, .b x P j i => (h.slot x P j).b i
  | .short, .zeta x P j => (h.slot x P j).zeta
  | .short, .key₁ i => s.1 i
  | .short, .key₂ k => s.2 k
  | .long, .kept x i => h.kept x i
  | .long, .fresh x i => h.fresh x i
  | .long, .gate x k => h.gate x k
  | .long, .key₁ i => s.1 i
  | .long, .key₂ k => s.2 k

/-! ## The engine -/

/-- The rings, sizes and public rules of runs under the profile `Γ`, with the set `C⁺` of the proof. -/
structure Engine (Γ : Profile) where
  plus : Sets (Fin Γ.N) Γ.f
  /-- Points of bits, the bits among them, and an additive map back to bits, such as coordinate 0. -/
  E : Type
  [ringE : CommRing E]
  (bit : ZMod 2 →+* E) (prE : E →+ ZMod 2)
  (ptsE : Points (Fin Γ.N) E) (ptsP : Points (Fin Γ.N) Fp) (ptsQ : Points (Fin Γ.N) Fq)
  /-- The check fields, with their embeddings and nodes. -/
  K : Rg → Type
  [field : ∀ c, Field (K c)] [finite : ∀ c, Fintype (K c)]
  (embE : E →+* K .two) (embP : Fp →+* K .short) (embQ : Fq →+* K .long)
  node : ∀ c, ℕ → K c
  /-- Digests and MACs. `Sized` gives them 64 and 32 bytes. -/
  (Dg Mac : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac]
  /-- A cap on the attempts and on the gates of a run, and a bound on the number of levels. -/
  (most deep : ℕ)
  /-- The coins for weights, and the weight of each row, which reads the coins and its place alone (at Band the specification groups rows by their rank among
  the places in doubt). Where checks fold, the weight of a row of Fetch is `left` times `right`. -/
  Wt : Rg → Type
  [wt : ∀ c, Fintype (Wt c)] [wt' : ∀ c, Nonempty (Wt c)]
  weight : ∀ c, Wt c → Place Γ.σ c → K c
  left : Wt .short → Seat Γ.σ → K .short
  right : Wt .short → (P : Part) → Fin P.height → K .short
  /-- For runs of one attempt (`true`) and of several: the block counts of check 1, its rounds of levels after the last Mark or the
  count (3 in Table 2), and the positions of products and of `x₀`. -/
  (blocks : Bool → Rg → List ℕ) (levels : Bool → ℕ)
  lay : Bool → ∀ c, Option (Product Γ.σ c) → ℕ
  /-- The senders of Top, from `O` and `S`, one set for the four bits of a coefficient (under approval the specification lays the bits digit by digit and cuts
  them among panels), and the panels of Low, Band (which may read the places in doubt) and Release. -/
  tops : Finset (Fin Γ.N) → Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N)
  lows : Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N)
  bands : Finset (Fin Γ.N) → Finset (Fin (6 * 256)) → Fin (6 * 256) → Finset (Fin Γ.N)
  releases : Finset (Fin Γ.N) → Fin (5 * 256) → Finset (Fin Γ.N)

attribute [instance] Engine.ringE Engine.field Engine.finite Engine.dg Engine.dg' Engine.mac Engine.mac' Engine.wt Engine.wt'

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- The holders. -/
abbrev H (_ : Engine Γ) := Fin Γ.N
/-- The ring of points. -/
@[reducible] def P : Rg → Type | .two => G.E | .short => Fp | .long => Fq
instance : (c : Rg) → CommRing (G.P c) | .two | .short | .long => inferInstance
def pts : (c : Rg) → Points G.H (G.P c) | .two => G.ptsE | .short => G.ptsP | .long => G.ptsQ
def up : (c : Rg) → c.V →+* G.P c | .two => G.bit | .short => .id _ | .long => .id _
def pr : (c : Rg) → G.P c →+ c.V | .two => G.prE | .short => .id _ | .long => .id _
def emb : (c : Rg) → G.P c →+* G.K c | .two => G.embE | .short => G.embP | .long => G.embQ
/-- The points of holders in a check field. -/
def ptsK (c : Rg) : Points G.H (G.K c) where
  x j := G.emb c ((G.pts c).x j)
  apart j l h := by simpa using ((G.pts c).apart j l h).map (G.emb c)

/-- The rows under a check. In the short schedule, check 1 covers Top and the low part, and check 2 all other rows. -/
def Covers (short : Bool) : Check → (c : Rg) → Place Γ.σ c → Prop
  | .first, .two, _ | .first, .short, _ | .early, .two, .top .. | .second, .long, .low _ | .third, .long, .band _ => True
  | .early, .two, .mark x | .early, .short, .fetch x _ | .early, .short, .shift x => x.1 = .low
  | .second, .two, .mark x | .second, .short, .fetch x _ | .second, .short, .shift x => short ∧ x.1 ≠ .low
  | _, _, _ => False
/-- A panel: more than `f` members of the online set. -/
def Panel (O S : Finset G.H) : Prop := S ⊆ O ∧ Γ.f < #S
/-- The rules that the engine meets. -/
structure Valid : Prop where
  bits : ∀ v, G.prE (G.bit v) = v
  zero : ∀ c, (G.pts c).Slot 0
  nodes : ∀ c, Nodes (G.node c)
  /-- Rows of one check that are not all zero have the weighted sum zero with chance at most `2/k`. -/
  weights : ∀ short k c (d : Place Γ.σ c → c.V), d ≠ 0 → (∀ x, ¬ Covers short k c x → d x = 0) →
    mean (unif (G.Wt c)) (fun w => ind (∑ x, G.weight c w x * G.emb c (G.up c (d x)) = 0)) ≤ 2 / Fintype.card (G.K c)
  joined : Γ.fast = false → ∀ w s h, G.weight .short w (.fetch s h) = G.left w s * G.right w s.1 h
  /-- Check 1 has one or more levels of at most 8 blocks, which fit in its rounds and hold each product and `x₀` at a position of its
  own. Only in a run of one attempt, and only modulo `p`, may the first level stand beside the last Mark. -/
  folds : Γ.fast = false → ∀ one c, c ≠ .long → G.blocks one c ≠ [] ∧ (∀ b ∈ G.blocks one c, 1 ≤ b ∧ b ≤ 8) ∧
    (G.blocks one c).length ≤ G.deep ∧ (G.blocks one c).length ≤ G.levels one + (if one ∧ c = .short then 1 else 0) ∧
    Injective (G.lay one c) ∧ ∀ t, G.lay one c t < (G.blocks one c).prod
  /-- With no round of approval, all of `S` send Top if `O` is fixed, and else all of `O`. -/
  tops : ∀ O S k, S ⊆ O → #O = Γ.T → #S = Γ.approvers →
    G.Panel O (G.tops O S k) ∧ (Γ.approval = false → (if Γ.fixed then S else O) ⊆ G.tops O S k)
  /-- Under the late mark, a place of Low opens in the ideal engine once its panel has sent. -/
  lows : ∀ O k, #O = Γ.T → G.Panel O (G.lows O k) ∧ (Γ.late = true → ∀ S ⊆ O, G.lows O k ⊆ S → Γ.Opens O k S)
  bands : ∀ O D k, #O = Γ.T → G.Panel O (G.bands O D k)
  releases : ∀ O i, #O = Γ.T → G.Panel O (G.releases O i)

/-! ## Messages and streams -/

/-- All places of an attempt: those of Table 2, the kept values of level `t` at node `m + 1`, and Open. -/
inductive Spot | plain (c : Rg) (x : Place Γ.σ c) | level (c : Rg) (t : Fin G.deep) (m : Fin 14) | opened (c : Rg)
instance : Fintype G.Spot := Fintype.ofEquiv _ (proxy_equiv% G.Spot)
variable {G}
/-- What is sent at a place. -/
@[reducible] def Spot.V : G.Spot → Type | .plain c _ => c.V | .level c .. | .opened c => G.K c
/-- Where its points lie. -/
@[reducible] def Spot.P : G.Spot → Type | .plain c _ => G.P c | .level c .. | .opened c => G.K c
instance : (x : G.Spot) → CommRing x.V | .plain .. | .level .. | .opened _ => inferInstance
instance : (x : G.Spot) → Fintype x.V | .plain .. | .level .. | .opened _ => inferInstance
instance : (x : G.Spot) → CommRing x.P | .plain .. | .level .. | .opened _ => inferInstance
def Spot.pts : (x : G.Spot) → Points G.H x.P | .plain c _ => G.pts c | .level c .. | .opened c => G.ptsK c
def Spot.up : (x : G.Spot) → x.V →+* x.P | .plain c _ => G.up c | .level .. | .opened _ => .id _
def Spot.pr : (x : G.Spot) → x.P →+ x.V | .plain c _ => G.pr c | .level .. | .opened _ => .id _
variable (G)
/-- A value for each place of one attempt. -/
abbrev One := (x : G.Spot) → x.V
/-- A message or a reply, by the position of the attempt in the request. -/
abbrev Msg := Fin G.most → G.One
/-- An element of each check field. -/
abbrev Ver := (c : Rg) → G.K c
/-- The coins of a round: weights, and the coin of a level. -/
abbrev Coins := (c : Rg) → G.Wt c × G.K c
/-- An attempt or a gate as labels and names hold it: the digest of its batch and its index there. -/
abbrev Tag := G.Dg × ZMod (2 ^ 16)
/-- A blind for each of the two tested wires of each check field. -/
abbrev Blinds := (c : Rg) → Option Unit → G.K c

/-- All streams of runs. Masks, `x₀` (at the place of Open) and blinds lie under labels that name batch and attempt, and do not read
the request. Blinds have a position for each of the checks 1 to 3 and each target. Pads lie under the round and the digest of the
view, pads of Verdict under the digest and the target, and MACs under the name of the run and both ends. -/
structure Streams where
  mask : G.Tag → Sets G.H Γ.f → G.One
  blind : G.Tag → Sets G.H Γ.f → Fin 3 → G.H → G.Blinds
  pad : ZMod (2 ^ 16) → G.Dg → Sym2 G.H → G.Msg
  verdict : G.Dg → G.H → Sym2 G.H → G.Ver
  mac : G.Dg → G.H → G.H → G.Mac
instance : Fintype G.One := inferInstance
instance : Fintype G.Msg := inferInstance
instance : Fintype G.Ver := inferInstance
instance : Fintype G.Blinds := inferInstance
instance : Fintype G.Coins := inferInstance
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Fintype G.Streams := Fintype.ofEquiv _ (proxy_equiv% G.Streams)
instance : Nonempty G.Streams := ⟨⟨0, 0, 0, 0, 0⟩⟩
variable {G}
/-- The streams that honest parties read: those of `C⁺` and of honest pairs from `hid`, and all others from `known`. -/
def Streams.mix (C : Finset G.H) (hid known : G.Streams) : G.Streams where
  mask x U := if U = G.plus then hid.mask x U else known.mask x U
  blind x U := if U = G.plus then hid.blind x U else known.blind x U
  pad r g a := if ∀ j ∈ a, j ∉ C then hid.pad r g a else known.pad r g a
  verdict g v a := if ∀ j ∈ a, j ∉ C then hid.verdict g v a else known.verdict g v a
  mac g j v := if j ∉ C ∧ v ∉ C then hid.mac g j v else known.mac g j v

/-- The point of holder `j`, or at `none` the value, for the pieces `p`. -/
def drawn {R : Type} [CommRing R] (π : Points G.H R) : Option G.H → (Sets G.H Γ.f → R) → R
  | none, p => ∑ U, p U
  | some j, p => π.point 0 p j
variable (G) in
/-- An element for each carried or lasting wire: the points of one holder, or the values. -/
abbrev Wires := (c : Rg) → Wire c → G.P c
/-- The points of holder `j` on the polynomials of degree `f` that the values `v` and the points `named` of `C⁺` fix, or at `none` the
values. -/
def wires (v : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) : Option G.H → G.Wires
  | none => fun c w => G.up c (v c w)
  | some j => fun c w => (G.pts c).fill 0 G.plus.1 (G.up c (v c w)) (named · c w) j
end Engine
end ExactSeeds.Shares
