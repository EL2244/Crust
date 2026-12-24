import SeedEngine.Statement.Rules

/-! # The engine on seeds: constructors of wires

The sources of section 1 of `proofs/seed-engine.md`, masks, the wires `μ + e`, sums and public maps, each as a wire in normal
form. `WireLaws` says what each holds at a holder and as a value. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Kind
variable {H σ : Type} {k k' k'' : Kind H σ}

/-- The identity. -/
def Map.refl (k : Kind H σ) : k.Map k := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

/-- One public map after another. -/
def Map.trans (m : k.Map k') (m' : k'.Map k'') : k.Map k'' :=
  ⟨m'.map.comp m.map, fun j y => (congrArg m'.map (m.point j y)).trans (m'.point j _),
    fun s y => (congrArg m'.map (m.slot s y)).trans (m'.slot s _), fun y hy => m'.value _ (m.value y hy)⟩

/-- The sum of two public maps. -/
def Map.add (m m' : k.Map k') : k.Map k' :=
  ⟨m.map + m'.map, fun j y => by simp [m.point, m'.point, mul_add], fun s y => by simp [m.slot, m'.slot, mul_add],
    fun y hy => k'.W.add_mem (m.value y hy) (m'.value y hy)⟩

/-- A public coefficient. -/
def Map.times (k : Kind H σ) (c : k.W) : k.Map k :=
  ⟨.mulLeft c, fun _ _ => mul_left_comm _ _ _, fun _ _ => mul_left_comm _ _ _, fun _ hy => k.W.mul_mem c.2 hy⟩

/-- `pr` is one to one on values. This holds for bits, values modulo 16, residues and whole values. -/
def Exact (k : Kind H σ) : Prop := ∀ w ∈ k.W, k.pr w = 0 → w = 0

/-- Products respect `pr`. This holds for each kind that is checked in a ring. -/
def Respects (k : Kind H σ) : Prop := ∀ w ∈ k.W, ∀ w' ∈ k.W, k.pr w = 0 → k.pr (w * w') = 0

/-- The map respects `pr`. -/
def Map.Respects (m : k.Map k') : Prop := ∀ w ∈ k.W, k.pr w = 0 → k'.pr (m.map w) = 0
end Kind

namespace Setting.Wire
variable {G : Setting} [G.Chosen] {k k' : Kind G.H G.σ}

/-- A value from seeds alone. -/
def seeds (s : G.σ) (piece : G.Sets → G.Stream → G.Vals → G.Replies → k.W) : G.Wire k :=
  ⟨s, fun U t x e => piece U t x e, fun _ _ _ => none, fun _ _ _ => none, 0, fun _ _ _ _ => SetLike.coe_mem _, fun _ => k.W.zero_mem⟩

/-- The sum of pieces over a family of sets. -/
def family (s : G.σ) (F : G.Sets → Prop) (g : G.Stream → k.W) : G.Wire k := seeds s fun U t _ _ => if F U then g t else 0

/-- *Drawn:* all sets give a piece. -/
def drawn (s : G.σ) (g : G.Stream → k.W) : G.Wire k := family s (fun _ => True) g

/-- *Known to `j`:* the sets without `j` give a piece. -/
def known (s : G.σ) (j : G.H) (g : G.Stream → k.W) : G.Wire k := family s (fun U => j ∉ U.1) g

/-- *Of a set:* the holders of one seed compute the value from its stream, carried values that they all know, and replies. -/
def ofSet (s : G.σ) (U₀ : G.Sets) (g : G.Stream → G.Vals → G.Replies → k.W) : G.Wire k :=
  seeds s fun U t x e => if U = U₀ then g t x e else 0

/-- A mask with the pieces `m`, which is known to its owner if it has one. -/
def mask (s : G.σ) (owner : Option G.H) (m : G.Stream → k.V) : G.Wire k :=
  family s (fun U => ∀ j, owner = some j → j ∉ U.1) fun t => ⟨k.up (m t), k.up_mem _⟩

/-- A public constant. -/
def public' (s : G.σ) (c : G.Replies → k.W) : G.Wire k :=
  ⟨s, 0, fun _ _ _ => none, fun _ _ _ => none, fun e => c e, fun _ _ _ _ => k.W.zero_mem, fun _ => SetLike.coe_mem _⟩

/-- The identity at one name, and no map at the others. -/
def single {N : G.S → Type} (s : G.S) (c : N s) : (s' : G.S) → N s' → G.Replies → Option ((G.kind s').Map (G.kind s)) :=
  update (fun _ _ _ => none) s fun c' _ => if c' = c then some (.refl _) else none

/-- *Carried.* -/
def carry (slot : G.σ) (s : G.S) (c : G.Car s) : G.Wire (G.kind s) :=
  ⟨slot, 0, single s c, fun _ _ _ => none, 0, fun _ _ _ _ => (G.kind s).W.zero_mem, fun _ => (G.kind s).W.zero_mem⟩

/-- *Lasting.* -/
def last (s : G.S) (l : G.Las s) : G.Wire (G.kind s) :=
  ⟨G.lasSlot s l, 0, fun _ _ _ => none, single s l, 0, fun _ _ _ _ => (G.kind s).W.zero_mem, fun _ => (G.kind s).W.zero_mem⟩

/-- The sum of two wires in one slot. -/
def add (w w' : G.Wire k) : G.Wire k where
  slot := w.slot
  piece := w.piece + w'.piece
  carried s c e := Option.merge .add (w.carried s c e) (w'.carried s c e)
  lasting s l e := Option.merge .add (w.lasting s l e) (w'.lasting s l e)
  const := w.const + w'.const
  piece_mem U t x e := k.W.add_mem (w.piece_mem U t x e) (w'.piece_mem U t x e)
  const_mem e := k.W.add_mem (w.const_mem e) (w'.const_mem e)

/-- A public map of a wire, which may read replies. -/
def map (w : G.Wire k) (m : G.Replies → k.Map k') : G.Wire k' where
  slot := w.slot
  piece U t x e := (m e).map (w.piece U t x e)
  carried s c e := (w.carried s c e).map (·.trans (m e))
  lasting s l e := (w.lasting s l e).map (·.trans (m e))
  const e := (m e).map (w.const e)
  piece_mem U t x e := (m e).value _ (w.piece_mem U t x e)
  const_mem e := (m e).value _ (w.const_mem e)

/-- *Mask plus reply:* the wire `μ + e` of an input or a kept place. -/
def held (p : G.Place) (s : G.σ) (owner : Option G.H) (m : G.Stream → (G.kind (G.sort p)).V) : G.Wire (G.kind (G.sort p)) :=
  (mask s owner m).add (public' s fun e => ⟨(G.kind _).up (e p), (G.kind _).up_mem _⟩)
end Setting.Wire

open Setting in
/-- **What the constructors hold,** at each holder and as values. A mask and a wire `μ + e` have one value in all slots. Their points
in another slot than that of the place follow from the laws on families, sums and constants. -/
def WireLaws : Prop := ∀ (G : Setting) (P : G.Program) (o : Option G.H) (h : G.Hand) (e : G.Replies),
  (∀ (k : Kind G.H G.σ) s F (g : G.Stream → k.W),
    P.wire (.family s F g) o h e = k.pts.at (k.slot s) o fun U => if F U then g (h.t U) else 0) ∧
  (∀ (k : Kind G.H G.σ) s U₀ (g : G.Stream → G.Vals → G.Replies → k.W), P.wire (.ofSet s U₀ g) o h e =
    k.pts.at (k.slot s) o fun U => if U = U₀ then g (h.t U) (P.within U.1 h.vals) e else 0) ∧
  (∀ p j value s, P.role p = .input j value → s = P.maskSlot p ∨ o = none →
    P.wire (.held p s (some j) (P.mask p)) o h e = P.masked p o h + (G.kind _).up (e p)) ∧
  (∀ p S φ s, P.role p = .kept S φ → s = P.maskSlot p ∨ o = none →
    P.wire (.held p s none (P.mask p)) o h e = P.masked p o h + (G.kind _).up (e p)) ∧
  (∀ p S φ j s, P.role p = .loose S φ j → s = P.maskSlot p ∨ o = none →
    P.wire (.mask s none (P.mask p)) o h e = P.masked p o h) ∧
  (∀ slot s c, P.wire (.carry slot s c) o h e = h.car s c) ∧ (∀ s l, P.wire (.last s l) o h e = h.las s l) ∧
  (∀ (k : Kind G.H G.σ) s (c : G.Replies → k.W), P.wire (.public' s c) o h e = c e) ∧
  (∀ (k : Kind G.H G.σ) (w w' : G.Wire k), w.slot = w'.slot → P.wire (w.add w') o h e = P.wire w o h e + P.wire w' o h e) ∧
  ∀ (k k' : Kind G.H G.σ) (w : G.Wire k) (m : G.Replies → k.Map k'), P.wire (w.map m) o h e = (m e).map (P.wire w o h e)

end SeedEngine
