import ExactSeeds.SlotRuns.Statement.Points
/-! # Runs on slots: forms, rows and checks of one attempt

A *hand* holds an element for each wire and mask in one slot. A form is a sum of *parts*, one for each slot, and the part of a slot
reads the hand of this slot only. On the points of a party a part gives this party's point on a sharing in its slot. On values the parts
sum to the value of the form, so the same text defines the true reply.

Each place has a *home* slot, which holds its products, its mask and its public summands. So all factors of a product are read in
one slot (L1). A packed place reads all its wires at home. Other places read `λ`, `ζ`, the nonce, the gate and the key modulo `q` in
slots of their own. The check has a part, an `x₀` and a place of Open for each slot with products (R6). -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open SeedEngine (Points Sets Triple)

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- What a party holds in public on one attempt of a run: the names of the attempt, of its parts and of its gate, its label, its
layout and the slots of its gate, `c~` and `c`, the places in doubt, the replies so far, and the weights and coins of the levels. -/
structure Seen where
  (name kept fresh gate : Name) (tag : G.Tag) (lay : G.Lay) (gateAt : Fin (6 * 256) → G.Sl) (ct : Bytes) (c : Chal)
  (doubt : Finset (Fin (6 * 256))) (got : G.One) (wt : (c : Rg) → G.Wt c) (z : (c : Rg) → ℕ → G.K c)
/-- An element for each wire, and for the mask at each place, in one slot. The mask at a place of Open is its `x₀`. -/
structure Hand where (wire : (c : Rg) → Wire c → G.P c) (mask : (x : G.Spot) → x.P)
/-- A hand for each slot. -/
abbrev Hands := G.Sl → G.Hand
variable {G}
/-- The hands of holder `o`, or of values, on the attempt with the label `x`. A mask has the same pieces in all slots. -/
def hand (u : G.Wires) (t : G.Streams) (x : G.Tag) (o : Option G.H) : G.Hands :=
  fun a => ⟨(u · · a), fun y => drawn y.pts (y.slot a) o fun U => y.up (t.mask x U y)⟩

/-! ## Forms on one hand -/

namespace Seen
variable (A : Mat) (s : G.Seen) (u : G.Hand)
/-- The name under which the test slots of a part stand. -/
def owner : Part → Name | .low => s.name | .kept => s.kept | .fresh => s.fresh
/-- The reply `w₁*` to Top. -/
def tops : Tops := fun k => ∑ i : Fin 4, 2 ^ i.val * ((s.got (.plain .two (.top k i))).val : ZMod 16)
/-- `e*[h, ι]`: `c s₂` on the low part, and `c s₁` on the parts of the nonce, modulo `p`. -/
def shifts : Part → ℕ → ℕ → Fp
  | .low => pick (scale s.c fun k => u.wire .short (.key₂ k)) 64
  | .kept => pick (keptOf (scale s.c fun i => u.wire .short (.key₁ i))) 32
  | .fresh => pick (freshOf (scale s.c fun i => u.wire .short (.key₁ i))) 32
/-- The form of Fetch, `ψ_h = Σ_ι b[ι] e*[h, ι]`. -/
def inner (x : Seat Γ.σ) (h : ℕ) : Fp := ∑ i ∈ range x.1.width, u.wire .short (.b (s.owner x.1) x.1 x.2 i) * s.shifts u x.1 h i
/-- The wire `Y[h]` that Fetch keeps: its mask plus its reply. -/
def fetched (x : Seat Γ.σ) (h : Fin x.1.height) : Fp := u.mask (.plain .short (.fetch x h)) + s.got (.plain .short (.fetch x h))
/-- The factors of product `i` of Mark: `A[h]` and the sum of `B` over row `h`, for the `i`-th row that is not constant. -/
def markPair (x : Seat Γ.σ) (i : Fin 3) : G.E × G.E :=
  let v := s.got (.plain .short (.shift x))
  ((mixed v)[i.val]?.map fun h => (u.wire .two (.rows (s.owner x.1) x.1 x.2 h),
    ∑ l ∈ tableRow v h, u.wire .two (.columns (s.owner x.1) x.1 x.2 l))).getD 0
/-- The wire of a coefficient of the nonce. -/
def nonceWire (i : Fin (5 * 256)) : LongWire := if h : i.val < 768 then .kept s.kept ⟨i, h⟩
  else .fresh s.fresh ⟨i - 768, by have := i.2; omega⟩
/-- The nonce. -/
def nonce : Vec 5 Fq := fun i => u.wire .long (s.nonceWire i)
/-- The products of a form. With `cubic`, Shift reads the forms `ψ_h` in place of the wires `Y[h]`, and has degree three. -/
def cross (cubic : Bool) : (c : Rg) → Place Γ.σ c → G.P c
  | .two, .mark x => ∑ i, (s.markPair u x i).1 * (s.markPair u x i).2
  | .short, .fetch x h => s.inner u x h
  | .short, .shift x => ∑ h : Fin x.1.height,
      u.wire .short (.a (s.owner x.1) x.1 x.2 h) * if cubic then s.inner u x h else s.fetched u x h
  | _, _ => 0
/-- The summands of a form that are linear in wires. -/
def line : (c : Rg) → Place Γ.σ c → G.P c
  | .two, .top k i => u.wire .two (.top s.name k i)
  | .two, .mark x => u.wire .two (.lam (s.owner x.1) x.1 x.2) +
      ∑ h ∈ range 34 with tableRow (s.got (.plain .short (.shift x))) h = range 32, u.wire .two (.rows (s.owner x.1) x.1 x.2 h)
  | .short, .fetch .. => 0
  | .short, .shift x => u.wire .short (.zeta (s.owner x.1) x.1 x.2)
  | .long, .low k => (if G.direct then u.wire .long (.scaled s.name k) else -16 * A.app (s.nonce u) k) * (16 : Fq)⁻¹ +
      scale s.c (fun k => u.wire .long (.key₂ k)) k + u.wire .long (.gate s.gate k)
  | .long, .band k => if k ∈ s.doubt then u.wire .long (.gate s.gate k) else 0
  | .long, .release i => s.nonce u i + scale s.c (fun i => u.wire .long (.key₁ i)) i
/-- The public summand of a form. At Low, `4190208` is `(q - 1)/2`. -/
def known : (c : Rg) → Place Γ.σ c → G.P c
  | .long, .low k => (((if G.direct then 0 else 4190208) - (s.tops k).val) * (16 : Fq)⁻¹ : Fq)
  | _, _ => 0
end Seen
/-- The mask of a place: only Fetch is kept. -/
def Hand.masked (u : G.Hand) : (c : Rg) → Place Γ.σ c → G.P c
  | .short, .fetch x h => u.mask (.plain .short (.fetch x h))
  | _, _ => 0

/-! ## Parts in slots -/

namespace Seen
variable (A : Mat) (s : G.Seen) (u : G.Hands)
/-- The home slot of a place. -/
def home : (c : Rg) → Place Γ.σ c → G.Sl
  | .two, .top k i => s.lay.1.top k i
  | .two, .mark x => s.lay.1.table x.1 x.2
  | .short, .fetch x _ | .short, .shift x => s.lay.1.short x.1 x.2
  | .long, .low k => s.lay.1.low k
  | .long, .band k => s.gateAt k
  | .long, .release i => s.lay.1.release i
/-- The slot of a wire that places read apart from their home, unless they are packed. -/
def apart : (c : Rg) → Wire c → Option G.Sl
  | .two, .lam _ P j => s.lay.1.lam P j
  | .short, .zeta _ P j => s.lay.1.zeta P j
  | .long, .kept _ i => s.lay.1.nonce ⟨i, by have := i.2; omega⟩
  | .long, .fresh _ i => s.lay.1.nonce ⟨768 + i, by have := i.2; omega⟩
  | .long, .gate _ k => s.gateAt k
  | .long, .key₁ _ | .long, .key₂ _ => G.base
  | _, _ => none
/-- The slot in which the place `x` reads the wire `w`. -/
def slot (c : Rg) (x : Place Γ.σ c) (c' : Rg) (w : Wire c') : G.Sl :=
  if G.packs c x then s.home c x else (s.apart c' w).getD (s.home c x)
/-- The wires that the place `x` reads in the slot `t`, and zeros for all others. -/
def only (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.Hand := ⟨fun c' w => if s.slot c x c' w = t then (u t).wire c' w else 0, 0⟩
/-- The summands of degree at most one of the form less the mask and less `e`, in the slot `t`. -/
def less (c : Rg) (x : Place Γ.σ c) (e : G.P c) (t : G.Sl) : G.P c :=
  s.line A (s.only u c x t) c x + if s.home c x = t then s.known c x - (u t).masked c x - e else 0
/-- The products of the form in the slot `t`. -/
def crossAt (cubic : Bool) (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := if s.home c x = t then s.cross (u t) cubic c x else 0
/-- The part in the slot `t` of the form less the mask. -/
def part (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := s.crossAt u Γ.fast c x t + s.less A u c x 0 t

/-! ## Checks -/

/-- The summands of degree at most one of the row `φ - μ - e` of a place, in a slot. -/
def rest (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := s.less A u c x (G.up c (s.got (.plain c x))) t
/-- The part of the row in a slot. The row of Shift reads the wires `Y[h]` in all schedules. -/
def row (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := s.crossAt u false c x t + s.rest A u c x t
/-- The two factors of a product in the slot `t`, with the weights. -/
def factors (t : G.Sl) : (c : Rg) → Product Γ.σ c → G.K c × G.K c
  | .two, (x, i) => (G.weight .two (s.wt .two) (.mark x) * G.embE (s.markPair (u t) x i).1, G.embE (s.markPair (u t) x i).2)
  | .short, .inl ⟨P, i⟩ => (∑ j ∈ ({j | s.lay.1.short P j.val = t} : Finset (Fin (Γ.σ.count P))),
        G.left (s.wt .short) ⟨P, j⟩ * G.embP ((u t).wire .short (.b (s.owner P) P j i)),
      ∑ h, G.right (s.wt .short) P h * G.embP (s.shifts (u t) P h i))
  | .short, .inr ⟨x, h⟩ => (G.weight .short (s.wt .short) (.shift x) * G.embP ((u t).wire .short (.a (s.owner x.1) x.1 x.2 h)),
      G.embP (s.fetched (u t) x h))
/-- *Batch.* In each slot `X` holds the left factors and `x₀`, `Y` the right factors, and `Z` is minus the weighted sum of the summands of
degree at most one. A row has one weight in all slots. -/
def batch (one : Bool) (c : Rg) : Triple G.Sl (G.K c) where
  X t n := ∑ p with s.lay.1.Stands c t p ∧ G.lay one s.lay c t p = n, p.elim ((u t).mask (.opened c t)) fun p => (s.factors u t c p).1
  Y t n := ∑ p with s.lay.1.Stands c t p ∧ G.lay one s.lay c t p = n, p.elim 0 fun p => (s.factors u t c p).2
  Z t := -∑ x, G.weight c (s.wt c) x * G.emb c (s.rest A u c x t)
/-- The wire `G'(ν m)` of level `t`, for `m ≥ 1`: its mask plus its reply, in the first slot. -/
def levelWire (c : Rg) (t m : ℕ) : G.K c :=
  if h : t < G.deep ∧ m - 1 < 14 then
    (u G.base).mask (.level c ⟨t, h.1⟩ ⟨m - 1, h.2⟩) + s.got (.level c ⟨t, h.1⟩ ⟨m - 1, h.2⟩) else 0
/-- The claim after `t` levels. -/
def folded (one : Bool) (c : Rg) : ℕ → Triple G.Sl (G.K c)
  | 0 => s.batch A u one c
  | t + 1 => (folded one c t).next (G.node c) ((G.blocks one c).getD t 0) ((G.blocks one c).drop (t + 1)).prod G.base
      (s.levelWire u c t) (s.z c t)
/-- The *term* at a place, slot by slot and before the Lagrange weights: the form less the mask. On values its sum over the slots is the
true reply. -/
def term (one : Bool) : (x : G.Spot) → G.Sl → x.P
  | .plain c x, a => s.part A u c x a
  | .level c t m, a => (s.folded A u one c t).part (G.node c) ((G.blocks one c).getD t 0) ((G.blocks one c).drop (t + 1)).prod
      (G.node c (m + 1)) a - if a = G.base then (u a).mask (.level c t m) else 0
  | .opened c t, a => if a = t then (s.folded A u one c (G.blocks one c).length).X t 0 else 0
/-- The tested wires by their parts in slots: each `X_s - x_s` and `Σ_s (x_s Y_s - Z_s)` after the folds, and else the weighted sum of
the rows, with the weights `w`. -/
def tested (one : Bool) (k : Check) (w : (c : Rg) → G.Wt c) (c : Rg) (i : Option G.Sl) (a : G.Sl) : G.K c :=
  if Folds Γ k c then (s.folded A u one c (G.blocks one c).length).tested (fun t => s.got (.opened c t)) i a
  else if i = none then ∑ x with Covers (Γ.fast && one) k c x, G.weight c (w c) x * G.emb c (s.row A u c x a) else 0

/-! ## What a place reads -/

/-- The wires in the forms of Fetch. -/
def Fetches (x : Seat Γ.σ) (w : ShortWire) : Prop :=
  (∃ i < x.1.width, w = .b (s.owner x.1) x.1 x.2 i) ∨ if x.1 = .low then ∃ k, w = .key₂ k else ∃ i, w = .key₁ i
/-- The wires in the form or the row of a place. The key modulo `q` is read on the polynomial of the place only. -/
def Touches : (c : Rg) → Place Γ.σ c → Wire c → Prop
  | .two, .top k i, w => w = .top s.name k i
  | .two, .mark x, w => w = .lam (s.owner x.1) x.1 x.2 ∨ (∃ h < 34, w = .rows (s.owner x.1) x.1 x.2 h) ∨
      ∃ l < 32, w = .columns (s.owner x.1) x.1 x.2 l
  | .short, .fetch x _, w => s.Fetches x w
  | .short, .shift x, w => w = .zeta (s.owner x.1) x.1 x.2 ∨ (∃ h < x.1.height, w = .a (s.owner x.1) x.1 x.2 h) ∨ s.Fetches x w
  | .long, .low k, w => (if G.direct then w = .scaled s.name k else ∃ i, w = s.nonceWire i) ∨ w = .gate s.gate k ∨
      ∃ k', k'.divNat = k.divNat ∧ w = .key₂ k'
  | .long, .band k, w => w = .gate s.gate k
  | .long, .release i, w => w = s.nonceWire i ∨ ∃ i', i'.divNat = i.divNat ∧ w = .key₁ i'
end Seen
end Engine
end ExactSeeds.SlotRuns
