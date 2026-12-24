import ExactSeeds.Shares.Statement.Points
/-! # Runs on shares: forms, rows and checks of one attempt

Each function takes a *hand*, an element for each wire and mask. On the points of a party it gives this party's point. On
values it gives the value, so the same text defines the true reply. -/
noncomputable section
namespace ExactSeeds.Shares
open Classical Finset Function Common
open SeedEngine (Points Sets Triple)

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- What a party holds in public on one attempt of a run: the names of the attempt, of its parts and of its gate, its label, `c~`
and `c`, the places in doubt, the replies so far, and the weights and coins of the levels. -/
structure Seen where
  (name kept fresh gate : Name) (tag : G.Tag) (ct : Bytes) (c : Chal) (doubt : Finset (Fin (6 * 256)))
  (got : G.One) (wt : (c : Rg) → G.Wt c) (z : (c : Rg) → ℕ → G.K c)
/-- An element for each wire, and for the mask at each place. The mask at Open is `x₀`. -/
structure Hand where (wire : G.Wires) (mask : (x : G.Spot) → x.P)
variable {G}
/-- The hand of holder `o`, or of values, on the attempt with the label `x`. -/
def hand (u : G.Wires) (t : G.Streams) (x : G.Tag) (o : Option G.H) : G.Hand :=
  ⟨u, fun y => drawn y.pts o fun U => y.up (t.mask x U y)⟩

/-- The entry of `e` at the place `(h, ι)`. -/
def pick {n : ℕ} (e : Vec n Fp) (width h i : ℕ) : Fp := if k : width * h + i < n * 256 then e ⟨_, k⟩ else 0
/-- Row `h` of the table that Mark reads at the reply `v`: the `l < 32` that it refuses. -/
def tableRow (v : Fp) (h : ℕ) : Finset ℕ := {l ∈ range 32 | Table (((32 * h + l : ℕ) : Fp) + v)}
/-- The rows that are not constant. -/
def mixed (v : Fp) : List ℕ := (List.range 34).filter fun h => tableRow v h ≠ ∅ ∧ tableRow v h ≠ range 32

namespace Seen
variable (A : Mat) (s : G.Seen) (u : G.Hand)
/-- The name under which the slots of a part stand. -/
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
/-- The nonce. -/
def nonce : Vec 5 Fq := fun i => if h : i.val < 768 then u.wire .long (.kept s.kept ⟨i, h⟩)
  else u.wire .long (.fresh s.fresh ⟨i - 768, by have := i.2; omega⟩)
/-- The products of a form. With `cubic`, Shift reads the forms `ψ_h` in place of the wires `Y[h]`, and has degree three. -/
def cross (cubic : Bool) : (c : Rg) → Place Γ.σ c → G.P c
  | .two, .mark x => ∑ i, (s.markPair u x i).1 * (s.markPair u x i).2
  | .short, .fetch x h => s.inner u x h
  | .short, .shift x => ∑ h : Fin x.1.height,
      u.wire .short (.a (s.owner x.1) x.1 x.2 h) * if cubic then s.inner u x h else s.fetched u x h
  | _, _ => 0
/-- The part of degree one of a form. At Low, `4190208` is `(q - 1)/2`. -/
def line : (c : Rg) → Place Γ.σ c → G.P c
  | .two, .top k i => u.wire .two (.top s.name k i)
  | .two, .mark x => u.wire .two (.lam (s.owner x.1) x.1 x.2) +
      ∑ h ∈ range 34 with tableRow (s.got (.plain .short (.shift x))) h = range 32, u.wire .two (.rows (s.owner x.1) x.1 x.2 h)
  | .short, .fetch .. => 0
  | .short, .shift x => u.wire .short (.zeta (s.owner x.1) x.1 x.2)
  | .long, .low k => (4190208 - 16 * A.app (s.nonce u) k - (s.tops k).val) * (16 : Fq)⁻¹ +
      scale s.c (fun k => u.wire .long (.key₂ k)) k + u.wire .long (.gate s.gate k)
  | .long, .band k => if k ∈ s.doubt then u.wire .long (.gate s.gate k) else 0
  | .long, .release i => s.nonce u i + scale s.c (fun i => u.wire .long (.key₁ i)) i
end Seen
/-- The mask of a place: only Fetch is kept. -/
def Hand.masked (u : G.Hand) : (c : Rg) → Place Γ.σ c → G.P c
  | .short, .fetch x h => u.mask (.plain .short (.fetch x h))
  | _, _ => 0

/-! ## Checks -/

/-- The check has rows in the ring. -/
def Uses (Γ : Profile) (short : Bool) (k : Check) (c : Rg) : Prop := ∃ x, Covers (Γ := Γ) short k c x
/-- Check 1 folds on bits and modulo `p`, unless the profile takes the form for `3f + 1` parties. No other check folds. -/
def Folds (Γ : Profile) (k : Check) (c : Rg) : Prop := Γ.fast = false ∧ k = .first ∧ c ≠ .long
/-- The position of the blinds of a check. -/
def position : Check → Fin 3 | .first | .early => 0 | .second => 1 | .third => 2

namespace Seen
variable (A : Mat) (s : G.Seen) (u : G.Hand)
/-- The part of degree one of the row `φ - μ - e` of a place. -/
def rest (c : Rg) (x : Place Γ.σ c) : G.P c := s.line A u c x - u.masked c x - G.up c (s.got (.plain c x))
/-- The row. That of Shift reads the wires `Y[h]` in all schedules. -/
def row (c : Rg) (x : Place Γ.σ c) : G.P c := s.cross u false c x + s.rest A u c x
/-- The two factors of a product, with the weights. -/
def factors : (c : Rg) → Product Γ.σ c → G.K c × G.K c
  | .two, (x, i) => (G.weight .two (s.wt .two) (.mark x) * G.embE (s.markPair u x i).1, G.embE (s.markPair u x i).2)
  | .short, .inl ⟨P, i⟩ => (∑ j, G.left (s.wt .short) ⟨P, j⟩ * G.embP (u.wire .short (.b (s.owner P) P j i)),
      ∑ h, G.right (s.wt .short) P h * G.embP (s.shifts u P h i))
  | .short, .inr ⟨x, h⟩ => (G.weight .short (s.wt .short) (.shift x) * G.embP (u.wire .short (.a (s.owner x.1) x.1 x.2 h)),
      G.embP (s.fetched u x h))
/-- *Batch.* `X` holds the left factors and `x₀`, `Y` the right factors, and `Z` is minus the weighted sum of the parts of degree one. -/
def batch (one : Bool) (c : Rg) : Triple Unit (G.K c) where
  X _ n := ∑ t with G.lay one c t = n, t.elim (u.mask (.opened c)) fun t => (s.factors u c t).1
  Y _ n := ∑ t with G.lay one c t = n, t.elim 0 fun t => (s.factors u c t).2
  Z _ := -∑ x, G.weight c (s.wt c) x * G.emb c (s.rest A u c x)
/-- The wire `G'(ν m)` of level `t`, for `m ≥ 1`: its mask plus its reply. -/
def levelWire (c : Rg) (t m : ℕ) : G.K c :=
  if h : t < G.deep ∧ m - 1 < 14 then u.mask (.level c ⟨t, h.1⟩ ⟨m - 1, h.2⟩) + s.got (.level c ⟨t, h.1⟩ ⟨m - 1, h.2⟩) else 0
/-- The claim after `t` levels. -/
def folded (one : Bool) (c : Rg) : ℕ → Triple Unit (G.K c)
  | 0 => s.batch A u one c
  | t + 1 => (folded one c t).next (G.node c) ((G.blocks one c).getD t 0) ((G.blocks one c).drop (t + 1)).prod ()
      (s.levelWire u c t) (s.z c t)
/-- The *term* at a place before its Lagrange weight: the form less the mask. On values it is the true reply. -/
def term (one : Bool) : (x : G.Spot) → x.P
  | .plain c x => s.cross u Γ.fast c x + s.line A u c x - u.masked c x
  | .level c t m => (s.folded A u one c t).part (G.node c) ((G.blocks one c).getD t 0) ((G.blocks one c).drop (t + 1)).prod
      (G.node c (m + 1)) () - u.mask (.level c t m)
  | .opened c => (s.folded A u one c (G.blocks one c).length).X () 0
/-- The tested wires: `X - x` and `xY - Z` after the folds, and else the weighted sum of the rows, with the weights `w`. -/
def tested (one : Bool) (k : Check) (w : (c : Rg) → G.Wt c) (c : Rg) (i : Option Unit) : G.K c :=
  if Folds Γ k c then (s.folded A u one c (G.blocks one c).length).tested (fun _ => s.got (.opened c)) i ()
  else if i = none then ∑ x with Covers (Γ.fast && one) k c x, G.weight c (w c) x * G.emb c (s.row A u c x) else 0
end Seen
end Engine
end ExactSeeds.Shares
