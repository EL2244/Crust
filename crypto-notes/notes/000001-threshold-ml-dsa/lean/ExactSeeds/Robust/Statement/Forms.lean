import ExactSeeds.Robust.Statement.Points
/-! # The robust form on points: forms, rows, checks and audits

A *hand* holds an element for each wire and mask of one attempt in one slot. A form is a sum of *parts*, one for each slot, and the part of
a slot reads the hand of this slot only. Each place has a *home* slot, which holds its products, its mask and its public summands. Only
`λ` and `ζ` are read in slots of their own. Low, Band and Release read all their wires in the slot of the residues of the attempt.

A *test* is a check of a run or an audit. It covers rows of up to five attempts, on the masks and blinds of the first. If it folds, it
has a part, an `x₀` and a place of Open for each slot with products. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open SeedEngine (Triple)
open RobustTools (Quad)
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (pick tableRow mixed)

/-- The rows under a check. Check 1 is `first`, on all rows of the rings `two` and `short`, or in Table 2 `early`, on all rows up to Shift on the nonce. `second` covers Low, and in Table 2 the last Mark, and `third` covers Band. -/
def Covers {σ : Slots} (short : Bool) : Check → (c : Rg) → Place σ c → Prop
  | .first, .two, _ | .first, .short, _ | .early, .short, _ | .early, .two, .top .. | .second, .long, .low _ | .third, .long, .band _ => True
  | .early, .two, .mark x => x.1 = .low
  | .second, .two, .mark x => short ∧ x.1 ≠ .low
  | _, _, _ => False
/-- The rows of Top and of the low part. -/
def LowPart {σ : Slots} : (c : Rg) → Place σ c → Prop
  | .two, .top .. => True
  | .two, .mark x | .short, .fetch x _ | .short, .shift x => x.1 = .low
  | _, _ => False
/-- The rows of a refused attempt that no passed check covers. After a mark on the low part they read no wire of the kept part. -/
def Refusal.Left {Γ : Profile} (y : Refusal Γ) : (c : Rg) → Place Γ.σ c → Prop :=
  match y.view.getLast? with
  | some (.low _) => Covers y.req.short .second
  | some (.band _) => Covers y.req.short .third
  | _ => if y.view.length = 3 then LowPart else Covers y.req.short .first

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- What a party holds in public on one attempt: the names of the attempt, of its parts and of its gate, its label, its layout and the slot
of its residues, `c~` and `c`, the places in doubt, the replies so far, and the weights and coins of the levels on its masks. -/
structure Seen where
  (name kept fresh gate : Name) (tag : G.Tag) (lay : G.Lay) (slot : G.Sl) (ct : Bytes) (c : Chal)
  (doubt : Finset (Fin (6 * 256))) (got : G.One) (wt : (c : Rg) → G.Wt c) (z : (c : Rg) → ℕ → G.K c)
/-- An element for each wire, and for the mask at each place, in one slot. The mask at a place of Open is its `x₀`. -/
structure Hand where (wire : (c : Rg) → Wire c → G.P c) (mask : (x : G.Spot) → x.P)
variable {G}
/-- The hand of a store on the attempt `s` in the slot `t`. -/
def Store.hand (h : G.Store) (s : G.Seen) (t : G.Sl) : G.Hand := ⟨(h.wire · · t), (h.mask s.tag · t)⟩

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
/-- The wire `Y[h]` that Fetch keeps: its mask plus its reply. -/
def fetched (x : Seat Γ.σ) (h : Fin x.1.height) : Fp := u.mask (.plain .short (.fetch x h)) + s.got (.plain .short (.fetch x h))
/-- The factors of product `i` of Mark: `A[h]` and the sum of `B` over row `h`, for the `i`-th row that is not constant. -/
def markPair (x : Seat Γ.σ) (i : ℕ) : G.E × G.E :=
  let v := s.got (.plain .short (.shift x))
  ((mixed v)[i]?.map fun h => (u.wire .two (.rows (s.owner x.1) x.1 x.2 h),
    ∑ l ∈ tableRow v h, u.wire .two (.columns (s.owner x.1) x.1 x.2 l))).getD 0
/-- The number of products of a form, and their factors: `b[ι]` and `e*[h, ι]` at Fetch, and `a[h]` and `Y[h]` at Shift. -/
def count : (c : Rg) → Place Γ.σ c → ℕ
  | .two, .mark _ => 3 | .short, .fetch x _ => x.1.width | .short, .shift x => x.1.height | _, _ => 0
def pair : (c : Rg) → Place Γ.σ c → ℕ → G.P c × G.P c
  | .two, .mark x, i => s.markPair u x i
  | .short, .fetch x h, i => (u.wire .short (.b (s.owner x.1) x.1 x.2 i), s.shifts u x.1 h i)
  | .short, .shift x, h => (u.wire .short (.a (s.owner x.1) x.1 x.2 h), if k : h < x.1.height then s.fetched u x ⟨h, k⟩ else 0)
  | _, _, _ => 0
/-- The products of a row. -/
def cross (c : Rg) (x : Place Γ.σ c) : G.P c := ∑ n ∈ range (count c x), (s.pair u c x n).1 * (s.pair u c x n).2
/-- The place of Fetch whose form `ψ_h` stands for the right factor of product `h` in a Shift of degree three. -/
def inner : (c : Rg) → Place Γ.σ c → ℕ → Option (Place Γ.σ c)
  | .short, .shift x, h => if k : h < x.1.height then some (.fetch x ⟨h, k⟩) else none
  | _, _, _ => none
/-- The products of a form. With `cubic`, Shift reads the forms `ψ_h` in place of the wires `Y[h]`. -/
def products (cubic : Bool) (c : Rg) (x : Place Γ.σ c) : G.P c := ∑ n ∈ range (count c x), (s.pair u c x n).1 *
  (((inner c x n).filter fun _ => cubic).map (s.cross u c)).getD (s.pair u c x n).2
/-- The nonce. -/
def nonce : Vec 5 Fq := fun i => if h : i.val < 768 then u.wire .long (.kept s.kept ⟨i, h⟩)
  else u.wire .long (.fresh s.fresh ⟨i - 768, by have := i.2; omega⟩)
/-- The summands of a form that are linear in wires. -/
def line : (c : Rg) → Place Γ.σ c → G.P c
  | .two, .top k i => u.wire .two (.top s.name k i)
  | .two, .mark x => u.wire .two (.lam (s.owner x.1) x.1 x.2) +
      ∑ h ∈ range 34 with tableRow (s.got (.plain .short (.shift x))) h = range 32, u.wire .two (.rows (s.owner x.1) x.1 x.2 h)
  | .short, .fetch .. => 0
  | .short, .shift x => u.wire .short (.zeta (s.owner x.1) x.1 x.2)
  | .long, .low k => -16 * A.app (s.nonce u) k * (16 : Fq)⁻¹ + scale s.c (fun k => u.wire .long (.key₂ k)) k + u.wire .long (.gate s.gate k)
  | .long, .band k => if k ∈ s.doubt then u.wire .long (.gate s.gate k) else 0
  | .long, .release i => s.nonce u i + scale s.c (fun i => u.wire .long (.key₁ i)) i
/-- The public summand of a form. At Low, `4190208` is `(q - 1)/2`. -/
def known : (c : Rg) → Place Γ.σ c → G.P c
  | .long, .low k => ((4190208 - (s.tops k).val) * (16 : Fq)⁻¹ : Fq)
  | _, _ => 0
end Seen
/-- The mask of a place: only Fetch is kept. -/
def Hand.masked (u : G.Hand) : (c : Rg) → Place Γ.σ c → G.P c
  | .short, .fetch x h => u.mask (.plain .short (.fetch x h))
  | _, _ => 0

/-! ## Parts in slots -/

namespace Seen
variable (A : Mat) (s : G.Seen) (h : G.Store)
/-- The home slot of a place. -/
def home : (c : Rg) → Place Γ.σ c → G.Sl
  | .two, .top k i => s.lay.1.top k i
  | .two, .mark x => s.lay.1.table x.1 x.2
  | .short, .fetch x _ | .short, .shift x => s.lay.1.short x.1 x.2
  | .long, _ => s.slot
/-- The slot of a wire that is read apart from the home of its place. -/
def apart : (c : Rg) → Wire c → Option G.Sl
  | .two, .lam _ P j => s.lay.1.lam P j
  | .short, .zeta _ P j => s.lay.1.zeta P j
  | _, _ => none
/-- The wires that the place `x` reads in the slot `t`, and zeros for all others. -/
def only (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.Hand :=
  ⟨fun c' w => if (s.apart c' w).getD (s.home c x) = t then h.wire c' w t else 0, 0⟩
/-- The summands of degree at most one of the form less the mask and less `e`, in the slot `t`. -/
def less (c : Rg) (x : Place Γ.σ c) (e : G.P c) (t : G.Sl) : G.P c :=
  s.line A (s.only h c x t) c x + if s.home c x = t then s.known c x - (h.hand s t).masked c x - e else 0
/-- The part in the slot `t` of the form less the mask. -/
def part (cubic : Bool) (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c :=
  (if s.home c x = t then s.products (h.hand s t) cubic c x else 0) + s.less A h c x 0 t
/-- The summands of degree at most one of the row `φ - μ - e` of a place, in a slot. -/
def rest (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := s.less A h c x (G.up c (s.got (.plain c x))) t
/-- The part of the row in a slot. The row of Shift reads the wires `Y[h]` in all schedules. -/
def row (c : Rg) (x : Place Γ.σ c) (t : G.Sl) : G.P c := (if s.home c x = t then s.cross (h.hand s t) c x else 0) + s.rest A h c x t
/-- The products of a place for an account, on the home slot, with the factor `k`. Where `wire` gives a form for an inner place, it stands
for the right factor. -/
def prods {η : Type} (get : η → G.Store) (c : Rg) (x : Place Γ.σ c) (k : G.K c) (wire : Place Γ.σ c → Option (η → G.K c)) :
    List ((η → G.K c) × (η → G.K c)) :=
  (List.range (count c x)).map fun n => (fun v => k * G.emb c (s.pair ((get v).hand s (s.home c x)) c x n).1,
    ((inner c x n).bind wire).getD fun v => G.emb c (s.pair ((get v).hand s (s.home c x)) c x n).2)
end Seen

/-! ## Checks and audits -/

variable (G) in
/-- A test: the number of online parties, the mode, the position of its blinds, whether it may fold, its attempts, and the rows that it
covers. The replies, weights and coins of its levels stand with the first attempt. -/
structure Test where
  (T : ℕ) (mode : Mode) (use : Fin 4) (folds : Prop) (seen : Fin 5 → G.Seen) (covers : Fin 5 → (c : Rg) → Place Γ.σ c → Prop)
namespace Test
variable (A : Mat) (x : G.Test) (h : G.Store)
def au : Bool := x.mode = .audit
def blocks (c : Rg) : List ℕ := G.blocks x.T x.mode c
/-- The test has rows in the ring. -/
def Uses (c : Rg) : Prop := ∃ i y, x.covers i c y
/-- It folds on bits and modulo `p` only. -/
def Folds (c : Rg) : Prop := x.folds ∧ c ≠ .long ∧ x.Uses c
/-- A product of a covered row stands in the slot. -/
def Has (i : Fin 5) : (c : Rg) → Product Γ.σ c → G.Sl → Prop
  | .two, (y, _), t => x.covers i .two (.mark y) ∧ (x.seen i).lay.1.table y.1 y.2 = t
  | .short, .inl ⟨P, _⟩, t => ∃ j n, x.covers i .short (.fetch ⟨P, j⟩ n) ∧ (x.seen i).lay.1.short P j = t
  | .short, .inr ⟨y, _⟩, t => x.covers i .short (.shift y) ∧ (x.seen i).lay.1.short y.1 y.2 = t
def Busy (c : Rg) (t : G.Sl) : Prop := ∃ i p, x.Has i c p t
/-- The entries of a slot: its products, and `x₀` if it has any. -/
def Stands (c : Rg) (t : G.Sl) : Option (Fin 5 × Product Γ.σ c) → Prop | none => x.Busy c t | some p => x.Has p.1 c p.2 t
/-- The two factors of a product in the slot `t`, with the weights. -/
def factors (t : G.Sl) (i : Fin 5) : (c : Rg) → Product Γ.σ c → G.K c × G.K c :=
  let s := x.seen i; let u := h.hand s t; let w := (x.seen 0).wt
  fun
  | .two, (y, n) => (G.weight .two (w .two) i (.mark y) * G.embE (s.markPair u y n).1, G.embE (s.markPair u y n).2)
  | .short, .inl ⟨P, n⟩ => (∑ j ∈ ({j | s.lay.1.short P j.val = t} : Finset (Fin (Γ.σ.count P))),
        G.left (w .short) i ⟨P, j⟩ * G.embP (u.wire .short (.b (s.owner P) P j n)), ∑ m, G.right (w .short) i P m * G.embP (s.shifts u P m n))
  | .short, .inr ⟨y, n⟩ => (G.weight .short (w .short) i (.shift y) * G.embP (u.wire .short (.a (s.owner y.1) y.1 y.2 n)),
      G.embP (s.fetched u y n))
/-- *Batch.* In each slot `X` holds the left factors and `x₀`, `Y` the right factors, and `Z` is minus the weighted sum of the summands of degree
at most one. A row has one weight in all slots. -/
def batch (c : Rg) : Triple G.Sl (G.K c) :=
  let at' (t n) : Finset _ := {p | x.Stands c t p ∧ G.lay x.T x.mode (fun i => (x.seen i).lay) c t p = n}
  { X t n := ∑ p ∈ at' t n, p.elim (h.mask (x.seen 0).tag (.opened x.au c t) t) fun p => (x.factors h t p.1 c p.2).1
    Y t n := ∑ p ∈ at' t n, p.elim 0 fun p => (x.factors h t p.1 c p.2).2
    Z t := -∑ i, ∑ y with x.covers i c y, G.weight c ((x.seen 0).wt c) i y * G.emb c ((x.seen i).rest A h c y t) }
/-- The wire `G'(ν m)` of level `t`, for `m ≥ 1`: its mask plus its reply, in the first slot. -/
def levelWire (c : Rg) (t m : ℕ) : G.K c :=
  if k : t < G.deep ∧ m - 1 < 14 then
    h.mask (x.seen 0).tag (.level x.au c ⟨t, k.1⟩ ⟨m - 1, k.2⟩) 0 + (x.seen 0).got (.level x.au c ⟨t, k.1⟩ ⟨m - 1, k.2⟩) else 0
/-- The claim after `t` levels. -/
def folded (c : Rg) : ℕ → Triple G.Sl (G.K c)
  | 0 => x.batch A h c
  | t + 1 => (folded c t).next (G.node c) ((x.blocks c).getD t 0) ((x.blocks c).drop (t + 1)).prod 0 (x.levelWire h c t) ((x.seen 0).z c t)
/-- Entry `k` of `X_s` and of `Y_s` at node `m + 1` of level `t`. -/
def atNode (c : Rg) (t m : ℕ) (s : G.Sl) (k : ℕ) : G.K c × G.K c :=
  let at' (X : ℕ → G.K c) := SeedEngine.fold (G.node c) ((x.blocks c).getD t 0) ((x.blocks c).drop (t + 1)).prod X (G.node c (m + 1)) k
  (at' ((x.folded A h c t).X s), at' ((x.folded A h c t).Y s))
/-- The tested wires by their parts in slots: each `X_s - x_s` and `Σ_s (x_s Y_s - Z_s)` after the folds, and else the weighted sum of the
rows, with the weights `w`. -/
def tested (w : (c : Rg) → G.Wt c) (c : Rg) (i : Option G.Sl) (s : G.Sl) : G.K c :=
  if x.Folds c then (x.folded A h c (x.blocks c).length).tested (fun t => (x.seen 0).got (.opened x.au c t)) i s
  else if i = none then ∑ n, ∑ y with x.covers n c y, G.weight c (w c) n y * G.emb c ((x.seen n).row A h c y s) else 0
/-- With no fold, the part of the tested wire in the slot `s` as an inner form of an account. -/
def summed (w : (c : Rg) → G.Wt c) (c : Rg) (s : G.Sl) : Quad G.Store (G.K c) :=
  ⟨(univ.filter fun p : Fin 5 × Place Γ.σ c => x.covers p.1 c p.2 ∧ (x.seen p.1).home c p.2 = s).toList.flatMap fun p =>
      (x.seen p.1).prods id c p.2 (G.weight c (w c) p.1 p.2) fun _ => none,
    fun h => ∑ n, ∑ y with x.covers n c y, G.weight c (w c) n y * G.emb c ((x.seen n).rest A h c y s)⟩
end Test
end Engine
end ExactSeeds.Robust
