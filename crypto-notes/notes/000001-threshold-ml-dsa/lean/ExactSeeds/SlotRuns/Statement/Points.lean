import ExactSeeds.Shares.Statement.Forms
import SeedEngine.Statement.Spare
/-! # Runs on slots: rings, slots, wires, layouts, places and streams

This folder carries the runs of `ExactSeeds/Shares` to slots, after `proofs/exact-on-slots.md`. A wire keeps degree `f`, but its value may
stand at any of `κ` *slots*. With spare parties one message then carries a *bundle* of places, under *covers* in place of pads. Rings,
places, products, wires of bits and wires modulo `p` are those of `Shares`. With one slot at the point 0, no packed place, whole verdicts and
`direct` false, each step is that of `Shares`, up to the slots in the name of a run
(`Witness.EngineOneRuns`; no claim equates the two games). Table 2 is that of `proofs/yedoma.md`.

| here | in `proofs/exact-on-slots.md` |
|-|-|
| `Seat`; `Sl`, `base` | a test slot `j`; the slots `s` of the engine, and slot 1 |
| `Γ.σ`, `Slots`, `PerSlot` | the test slots, as in `Shares`; `G.slots` are those of the engine |
| `Place`, `Spot` | a place of Table 2; a place of any kind, those of the check among them |
| `Layout`, `admits`, `Plan` | the slots of one attempt, the rule for layouts, and the slots that a request names |
| `packs`, `pos`, `Packet` | the packed places, their positions in bundles, and a point for each bundle |
| `One`, `Msg`, `Ver` | values at the places of one attempt, of a run, and of Verdict |
| `Vd`, `cut` | the coordinates that a short verdict keeps |
| `Wires`, `Hand` | a point for each sharing; the points of one party in one slot, or the values |
| `Seen`, `Sight` | a party's view of one attempt, and of a run |
| `most`, `deep`, `room`, `lay` | the cap on a run, bounds on levels and on bundles, and the order of products in a slot | -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open SeedEngine (Points Sets Nodes)
export Shares (Rg Seat BitPlace ShortPlace LongPlace Place Product BitWire ShortWire bitOf)

/-! ## Wires and layouts -/

/-- Wires modulo `q`: parts of nonces, gates, the key, and the places of `x = (q - 1)/2 - 16 A y` of an attempt. -/
inductive LongWire
  | kept (x : Name) (i : Fin (3 * 256)) | fresh (x : Name) (i : Fin (2 * 256)) | gate (x : Name) (k : Fin (6 * 256))
  | key₁ (i : Fin (5 * 256)) | key₂ (k : Fin (6 * 256)) | scaled (x : Name) (k : Fin (6 * 256))
/-- The carried and lasting wires, by ring. -/
@[reducible] def Wire : Rg → Type | .two => BitWire | .short => ShortWire | .long => LongWire
/-- The batch that gives a wire out, or none for the key. -/
def Wire.batch : (c : Rg) → Wire c → Option ℕ
  | .two, .top x .. | .two, .rows x .. | .two, .columns x .. | .two, .lam x .. => some x.1
  | .short, .a x .. | .short, .b x .. | .short, .zeta x .. => some x.1
  | .long, .kept x _ | .long, .fresh x _ | .long, .gate x _ | .long, .scaled x _ => some x.1
  | _, _ => none
/-- The value of a wire, as the functionality for batches holds it, under the matrix `A` and the key `s`. Here `4190208` is `(q - 1)/2`. -/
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
  | .long, .scaled x k => 4190208 - 16 * A.app (modq (h.nonce x)) k

/-- The slots in which a run reads one attempt with its two parts: for each bit of `w₁`; for each test slot, those of its vectors modulo
`p`, of `ζ`, of its two vectors of bits and of `λ`; for each coefficient of the nonce; and for each place of Low and of Release. A place of
Low or Release that is not packed reads the nonce at `nonce`, and `x` at `low`. A packed one reads all its wires at `low` or `release`. -/
structure Layout (S : Type) where
  top : Fin (6 * 256) → Fin 4 → S
  (short zeta table lam : PerSlot S) (nonce : Fin (5 * 256) → S) (low : Fin (6 * 256) → S) (release : Fin (5 * 256) → S)
namespace Layout
variable {S : Type} {σ : Slots} (L : Layout S)
/-- A product of check 1 stands in the slot. The rows of Fetch join within a part and a slot. -/
def Has : (c : Rg) → Product σ c → S → Prop
  | .two, (x, _), t => L.table x.1 x.2 = t
  | .short, .inl ⟨P, _⟩, t => ∃ j : Fin (σ.count P), L.short P j = t
  | .short, .inr ⟨x, _⟩, t => L.short x.1 x.2 = t
/-- The ring has products in the slot. -/
def Busy (σ : Slots) (c : Rg) (t : S) : Prop := ∃ p : Product σ c, L.Has c p t
/-- The entries of a slot in check 1: its products, and `x₀` if it has any. -/
def Stands (c : Rg) (t : S) : Option (Product σ c) → Prop | none => L.Busy σ c t | some p => L.Has c p t
end Layout

/-! ## The engine -/

/-- The rings, slots, sizes and public rules of runs under the profile `Γ`, with the set `C⁺` of the proof. -/
structure Engine (Γ : Profile) where
  plus : Sets (Fin Γ.N) Γ.f
  /-- Points of bits, the bits among them, and an additive map back to bits, such as coordinate 0. -/
  E : Type
  [ringE : CommRing E] [finE : Fintype E]
  (bit : ZMod 2 →+* E) (prE : E →+ ZMod 2)
  (ptsE : Points (Fin Γ.N) E) (ptsP : Points (Fin Γ.N) Fp) (ptsQ : Points (Fin Γ.N) Fq)
  /-- The slots, apart from each other and from the points of all holders. -/
  Sl : Type
  [sl : Fintype Sl]
  base : Sl
  (slotsE : SeedEngine.Slots ptsE Sl) (slotsP : SeedEngine.Slots ptsP Sl) (slotsQ : SeedEngine.Slots ptsQ Sl)
  /-- The check fields, with their embeddings and nodes, and what Verdict keeps of each. -/
  K : Rg → Type
  [field : ∀ c, Field (K c)] [finite : ∀ c, Fintype (K c)]
  (embE : E →+* K .two) (embP : Fp →+* K .short) (embQ : Fq →+* K .long)
  node : ∀ c, ℕ → K c
  Vd : Rg → Type
  [vd : ∀ c, AddCommGroup (Vd c)] [vd' : ∀ c, Fintype (Vd c)]
  cut : ∀ c, K c →+ Vd c
  /-- Digests and MACs. `Sized` gives them 64 and 32 bytes. -/
  (Dg Mac : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac]
  /-- A cap on the attempts and on the gates of a run, and bounds on the number of levels and on the bundles of a ring in a round. -/
  (most deep room : ℕ)
  /-- The coins for weights, and the weight of each row, which reads the coins and its place alone (at Band the specification groups rows by their rank among
  the places in doubt). Where checks fold, the weight of a row of Fetch is `left` times `right`. -/
  Wt : Rg → Type
  [wt : ∀ c, Fintype (Wt c)] [wt' : ∀ c, Nonempty (Wt c)]
  weight : ∀ c, Wt c → Place Γ.σ c → K c
  left : Wt .short → Seat Γ.σ → K .short
  right : Wt .short → (P : Part) → Fin P.height → K .short
  /-- The rule for layouts, and whether Low reads `x` as a wire in place of `A y`. -/
  admits : Layout Sl → Prop
  [laid : Nonempty (Subtype admits)]
  direct : Bool
  /-- For runs of one attempt (`true`) and of several: the block counts of check 1, its rounds of levels after the last Mark or the
  count (3 in Table 2), both the same for all layouts, and the positions of products and of `x₀` in each slot. -/
  (blocks : Bool → Rg → List ℕ) (levels : Bool → ℕ)
  lay : Bool → Layout Sl → ∀ c, Sl → Option (Product Γ.σ c) → ℕ
  /-- The senders of Top, from `O` and `S`, one set for the four bits of a coefficient, and the panels of Low, Band (which may read the places in doubt) and Release, where these
  are not packed. -/
  tops : Finset (Fin Γ.N) → Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N)
  lows : Finset (Fin Γ.N) → Fin (6 * 256) → Finset (Fin Γ.N)
  bands : Finset (Fin Γ.N) → Finset (Fin (6 * 256)) → Fin (6 * 256) → Finset (Fin Γ.N)
  releases : Finset (Fin Γ.N) → Fin (5 * 256) → Finset (Fin Γ.N)
  /-- The packed places, and the sets of holders that have a key for covers. -/
  packs : ∀ c, Place Γ.σ c → Prop
  family : Finset (Finset (Fin Γ.N))
  /-- A point of `E` carries `wide` bits, on elements `θ` with coordinates `coordE`. -/
  wide : ℕ
  (θ : ℕ → E) (coordE : ℕ → E →+ ZMod 2)
  /-- The bundle and the coordinate of a packed place, from the packed places of its ring in the round and the home slots of all
  places. -/
  pos : ∀ c, Finset (Fin most × Place Γ.σ c) → (Fin most × Place Γ.σ c → Sl) → Fin most × Place Γ.σ c → Fin room × ℕ

attribute [instance] Engine.ringE Engine.finE Engine.sl Engine.field Engine.finite Engine.vd Engine.vd' Engine.dg Engine.dg'
  Engine.mac Engine.mac' Engine.wt Engine.wt' Engine.laid

namespace Engine
export Shares.Engine (Covers Uses Folds position pick tableRow mixed)
variable {Γ : Profile} (G : Engine Γ)
/-- The holders. -/
abbrev H (_ : Engine Γ) := Fin Γ.N
/-- The number `κ` of slots. -/
abbrev kappa : ℕ := Fintype.card G.Sl
/-- The ring of points. -/
@[reducible] def P : Rg → Type | .two => G.E | .short => Fp | .long => Fq
instance : (c : Rg) → CommRing (G.P c) | .two | .short | .long => inferInstance
instance : (c : Rg) → Fintype (G.P c) | .two | .short | .long => inferInstance
def pts : (c : Rg) → Points G.H (G.P c) | .two => G.ptsE | .short => G.ptsP | .long => G.ptsQ
def slots : (c : Rg) → SeedEngine.Slots (G.pts c) G.Sl | .two => G.slotsE | .short => G.slotsP | .long => G.slotsQ
def up : (c : Rg) → c.V →+* G.P c | .two => G.bit | .short => .id _ | .long => .id _
def pr : (c : Rg) → G.P c →+ c.V | .two => G.prE | .short => .id _ | .long => .id _
def emb : (c : Rg) → G.P c →+* G.K c | .two => G.embE | .short => G.embP | .long => G.embQ
/-- The points of holders in a check field, and the slots there. -/
def ptsK (c : Rg) : Points G.H (G.K c) where
  x j := G.emb c ((G.pts c).x j)
  apart j l h := by simpa using ((G.pts c).apart j l h).map (G.emb c)
def slotK (c : Rg) (t : G.Sl) : G.K c := G.emb c ((G.slots c).a t)
/-- The coordinates of a point, with their elements and the maps that read them. A residue has the one coordinate 0. -/
def width : Rg → ℕ | .two => G.wide | _ => 1
def theta : (c : Rg) → ℕ → G.P c | .two => G.θ | .short | .long => 1
def coord : (c : Rg) → ℕ → G.P c →+ c.V | .two => G.coordE | .short | .long => fun _ => .id _
/-- The layouts that the profile admits. -/
abbrev Lay := Subtype G.admits
/-- The slots that a request names, by position: a layout for each attempt, and a slot for each place of each gate. -/
structure Plan where (attempts : List G.Lay) (gates : List (Fin (6 * 256) → G.Sl))

/-- A panel: more than `f` members of the online set. -/
def Panel (O S : Finset G.H) : Prop := S ⊆ O ∧ Γ.f < #S
/-- What packed places ask for. All `M` preparers are online, `κ ≤ min(M - 2f, f + 1)`, each key for covers has `κ + 1` holders, and each
set of `M - f` holders has an *anchor*, a set of `κ` members that shares a key with each other holder. -/
structure Spare : Prop where
  all : Γ.T = Γ.M
  room : 2 * Γ.f + G.kappa ≤ Γ.M
  few : G.kappa ≤ Γ.f + 1
  keys : ∀ B ∈ G.family, #B = G.kappa + 1
  anchors : ∀ A : Finset G.H, Γ.M ≤ #A + Γ.f → ∃ O ⊆ A, #O = G.kappa ∧ ∀ j ∉ O, insert j O ∈ G.family
/-- The places that may be packed: Top after a round of approval, Fetch, Low and Release. -/
def Packable (Γ : Profile) : (c : Rg) → Place Γ.σ c → Prop
  | .two, .top .. => Γ.approval
  | .short, .fetch .. | .long, .low _ | .long, .release _ => True
  | _, _ => False
/-- The rules that the engine meets. -/
structure Valid : Prop where
  bits : ∀ v, G.prE (G.bit v) = v
  nodes : ∀ c, Nodes (G.node c)
  cut : ∀ c, Surjective (G.cut c)
  /-- Rows of one check that are not all zero have the weighted sum zero with chance at most `2/k`, whatever their slots. -/
  weights : ∀ short k c (d : Place Γ.σ c → c.V), d ≠ 0 → (∀ x, ¬ Covers short k c x → d x = 0) →
    mean (unif (G.Wt c)) (fun w => ind (∑ x, G.weight c w x * G.emb c (G.up c (d x)) = 0)) ≤ 2 / Fintype.card (G.K c)
  joined : Γ.fast = false → ∀ w s h, G.weight .short w (.fetch s h) = G.left w s * G.right w s.1 h
  /-- Check 1 has one or more levels of at most 8 blocks, which fit in its rounds and, in each slot, hold each product and `x₀` at a
  position of its own. Only in a run of one attempt, and only modulo `p`, may the first level stand beside the last Mark. -/
  folds : Γ.fast = false → ∀ one c, c ≠ .long → G.blocks one c ≠ [] ∧ (∀ b ∈ G.blocks one c, 1 ≤ b ∧ b ≤ 8) ∧
    (G.blocks one c).length ≤ G.deep ∧ (G.blocks one c).length ≤ G.levels one + (if one ∧ c = .short then 1 else 0) ∧
    ∀ (L : G.Lay) t, Set.InjOn (G.lay one L c t) {p | L.1.Stands c t p} ∧ ∀ p, L.1.Stands c t p → G.lay one L c t p < (G.blocks one c).prod
  /-- With no round of approval, all of `S` send Top if `O` is fixed, and else all of `O`. -/
  tops : ∀ O S k, S ⊆ O → #O = Γ.T → #S = Γ.approvers →
    G.Panel O (G.tops O S k) ∧ (Γ.approval = false → (if Γ.fixed then S else O) ⊆ G.tops O S k)
  /-- Under the late mark, a place of Low opens in the ideal engine once its panel has sent, or `M - κ + 1` parties if it is packed. -/
  lows : ∀ O k, #O = Γ.T → G.Panel O (G.lows O k) ∧ (Γ.late = true → ∀ S ⊆ O,
    (if G.packs .long (.low k) then Γ.M < #S + G.kappa else G.lows O k ⊆ S) → Γ.Opens O k S)
  bands : ∀ O D k, #O = Γ.T → G.Panel O (G.bands O D k)
  releases : ∀ O i, #O = Γ.T → G.Panel O (G.releases O i)
  packs : ∀ c x, G.packs c x → G.Spare ∧ Packable Γ c x
  coords : ∀ b < G.wide, ∀ b' < G.wide, ∀ v, G.coordE b (G.θ b' * G.bit v) = if b = b' then v else 0
  /-- Two places of one slot have two positions. The order serves each set of places, so `room` is a loose bound. -/
  pos : ∀ c D h, ∀ y ∈ D, (G.pos c D h y).2 < G.width c ∧ ∀ y' ∈ D, h y = h y' → G.pos c D h y = G.pos c D h y' → y = y'

/-! ## Messages and streams -/

/-- All places of an attempt: those of Table 2, the kept values of level `t` at node `m + 1`, and Open in each slot. -/
inductive Spot | plain (c : Rg) (x : Place Γ.σ c) | level (c : Rg) (t : Fin G.deep) (m : Fin 14) | opened (c : Rg) (s : G.Sl)
instance : Fintype G.Spot := Fintype.ofEquiv _ (proxy_equiv% G.Spot)
variable {G}
/-- What is sent at a place that is not packed, and the reply at any place. -/
@[reducible] def Spot.V : G.Spot → Type | .plain c _ => c.V | .level c .. | .opened c _ => G.K c
/-- Where its points lie. -/
@[reducible] def Spot.P : G.Spot → Type | .plain c _ => G.P c | .level c .. | .opened c _ => G.K c
instance : (x : G.Spot) → CommRing x.V | .plain .. | .level .. | .opened .. => inferInstance
instance : (x : G.Spot) → Fintype x.V | .plain .. | .level .. | .opened .. => inferInstance
instance : (x : G.Spot) → CommRing x.P | .plain .. | .level .. | .opened .. => inferInstance
def Spot.pts : (x : G.Spot) → Points G.H x.P | .plain c _ => G.pts c | .level c .. | .opened c _ => G.ptsK c
def Spot.slot : (x : G.Spot) → G.Sl → x.P | .plain c _ => (G.slots c).a | .level c .. | .opened c _ => G.slotK c
def Spot.up : (x : G.Spot) → x.V →+* x.P | .plain c _ => G.up c | .level .. | .opened .. => .id _
def Spot.pr : (x : G.Spot) → x.P →+ x.V | .plain c _ => G.pr c | .level .. | .opened .. => .id _
/-- The place is packed. Levels and Open never are. -/
def Spot.Packed : G.Spot → Prop | .plain c x => G.packs c x | _ => False
variable (G)
/-- A value for each place of one attempt. -/
abbrev One := (x : G.Spot) → x.V
/-- A message at places that are not packed, or a reply, by the position of the attempt in the request. -/
abbrev Msg := Fin G.most → G.One
/-- A point for each bundle. -/
abbrev Packet := (c : Rg) → Fin G.room → G.P c
/-- What Verdict keeps of an element of each check field. -/
abbrev Ver := (c : Rg) → G.Vd c
/-- The coins of a round: weights, and the coin of a level. -/
abbrev Coins := (c : Rg) → G.Wt c × G.K c
/-- An attempt or a gate as labels and names hold it: the digest of its batch and its index there. -/
abbrev Tag := G.Dg × ZMod (2 ^ 16)
/-- A blind for each tested wire of each check field: one for each slot, and one for the summed wire. -/
abbrev Blinds := (c : Rg) → Option G.Sl → G.K c

/-- All streams of runs. Masks, each `x₀` (at its place of Open) and blinds lie under labels that name batch and attempt, and do not read
the request. Blinds have a position for each of the checks 1 to 3 and each target. Pads and covers lie under the round and the digest of
the view, pads of Verdict under the digest and the target, and MACs under the name of the run and both ends. -/
structure Streams where
  mask : G.Tag → Sets G.H Γ.f → G.One
  blind : G.Tag → Sets G.H Γ.f → Fin 3 → G.H → G.Blinds
  pad : ZMod (2 ^ 16) → G.Dg → Sym2 G.H → G.Msg
  verdict : G.Dg → G.H → Sym2 G.H → G.Ver
  mac : G.Dg → G.H → G.H → G.Mac
  cover : ZMod (2 ^ 16) → G.Dg → Finset G.H → G.Packet
instance : Fintype G.One := inferInstance
instance : Fintype G.Msg := inferInstance
instance : Fintype G.Packet := inferInstance
instance : Fintype G.Ver := inferInstance
instance : Fintype G.Blinds := inferInstance
instance : Fintype G.Coins := inferInstance
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Fintype G.Streams := Fintype.ofEquiv _ (proxy_equiv% G.Streams)
instance : Nonempty G.Streams := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
variable {G}
/-- The streams that honest parties read: those of `C⁺`, of honest pairs and of keys for covers with no corrupt holder from `hid`, and all
others from `known`. -/
def Streams.mix (C : Finset G.H) (hid known : G.Streams) : G.Streams where
  mask x U := if U = G.plus then hid.mask x U else known.mask x U
  blind x U := if U = G.plus then hid.blind x U else known.blind x U
  pad r g a := if ∀ j ∈ a, j ∉ C then hid.pad r g a else known.pad r g a
  verdict g v a := if ∀ j ∈ a, j ∉ C then hid.verdict g v a else known.verdict g v a
  mac g j v := if j ∉ C ∧ v ∉ C then hid.mac g j v else known.mac g j v
  cover r g B := if Disjoint B C then hid.cover r g B else known.cover r g B

/-- The point of holder `j` on the sharing at the slot `a`, or at `none` the value, for the pieces `p`. -/
def drawn {R : Type} [CommRing R] (π : Points G.H R) (a : R) : Option G.H → (Sets G.H Γ.f → R) → R
  | none, p => ∑ U, p U
  | some j, p => π.point a p j
variable (G) in
/-- An element for each sharing of a carried or lasting wire: the points of one holder, or the values. -/
abbrev Wires := (c : Rg) → Wire c → G.Sl → G.P c
/-- The points of holder `j` on the polynomials of degree `f` that the values `v` and the points `named` of `C⁺` fix, slot by slot, or at
`none` the values. All sharings of a wire hold one value. -/
def wires (v : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) : Option G.H → G.Wires
  | none => fun c w _ => G.up c (v c w)
  | some j => fun c w t => (G.pts c).fill ((G.slots c).a t) G.plus.1 (G.up c (v c w)) (named · c w t) j
end Engine
end ExactSeeds.SlotRuns
