import LargeTables.Statement.Programs.Keys
import LargeTables.Statement.Wire.Game

/-! # Frazil for large groups on the engine: the lists of key generation, and what a party keeps

The four lists of section 5 of proofs/frazil-large.md stand outside the engine. A list works as there: each party sends its points and a MAC toward
each other, and the coordinator hands out the points of d + 1 holders and one sum.

* The MACs of honest pairs are random functions of their labels, and those with a corrupt end are left out, as on messages. A label holds the number of the list,
  the last digests and all slots that were shown, in place of their hash.
* The weights come from a random oracle on the last digest of the second batch, where proofs/frazil-large.md hashes this digest once more.
* List 4 packs t in bundles of κ_z slots, where that file takes all κ. The matrix is uniform and apart from its seed, and no test is made on it. -/
noncomputable section
namespace LargeTables.Run
open Common Finset Function Classical SeedEngine LargeTables.Setting
open MoulinTables (Name Item)
open LargeTables.Wire (Mine KeyPoints)

namespace Frame
variable {p : Profile} (F : Frame p)
/-- The entries of the four lists: e and the wire of D₁ and D₂; the comparisons, v and v'; the seed; and t. A list leaves the others zero. -/
structure Entries where
  (e : F.Keys → F.long.P := 0) (d : F.long.P := 0) (less : F.bits.P := 0) (v : Fin 12 → F.long.P := 0) (v' : Fin 12 → Fq := 0)
  (seed : Fin F.bits.d → F.bits.P := 0) (t : Vec 6 Fq := 0)
/-- The label of a list. -/
structure Label where (number : ℕ) (first : F.Dg) (second : Option F.Dg := none) (shown : List (F.σ → F.Entries) := [])
/-- The weights c_k. -/
abbrev Weights := Fin 12 → Entry → Fq
/-- The oracles of key generation. -/
inductive Table | mac (l : F.Label) (sender receiver : p.Party) (y : F.Entries) | weights (g : F.Dg)
variable {F}
abbrev Table.Val : F.Table → Type | mac .. => F.Mac | weights _ => Weights
def Table.law : (z : F.Table) → PMF z.Val | mac .. | weights _ => unif _
/-- The entries at a holder or at a slot, from the points y of the holders that are shown, each at its degree. -/
def Entries.at (y : p.Party → F.Entries) (z : p.Party ⊕ F.σ) : F.Entries :=
  let f' := F.setting.f'; let B := z.elim F.bits.pts.x F.bits.slots.a; let L := z.elim F.long.pts.x F.long.slots.a
  let res (d : ℕ) (g : p.Party → Fq) := ∑ l ∈ F.shown d, F.ptsQ.weight (z.elim F.ptsQ.x F.slotsQ.a) (F.shown d) l * g l
  { e t := F.long.extend (F.shown f') (fun l => (y l).e t) L, d := F.long.extend (F.shown p.f) (fun l => (y l).d) L
    less := F.bits.extend (F.shown f') (fun l => (y l).less) B, v k := F.long.extend (F.shown f') (fun l => (y l).v k) L
    v' k := res f' fun l => (y l).v' k, seed t := F.bits.extend (F.shown p.f) (fun l => (y l).seed t) B
    t i := res (f' + Fintype.card F.σ - 1) fun l => (y l).t i }
/-- The point on an output. -/
def point (o : F.setting.Outs) (ρ : Rg) (x : F.Wires ρ) : (F.kind ρ).P := ((o ρ x).map (·.2)).getD 0

/-! ## The points that a party lists, from the outputs o₁ and o₂ of the two batches -/
variable (o₁ o₂ : F.setting.Outs)
def firstList : F.Entries := let lane (i : Bool) := F.long.inn (Pi.single (F.lane (F.maskLane i) .long) 1)
  { e t := point o₁ .long (.packed t) + point o₁ .long (.r t)
    d := point o₁ .long .masks + lane false * point o₁ .long (.gram 0) + lane true * point o₁ .long .squares }
def secondList (c : Weights) : F.Entries :=
  { less := (lin (fun g => wire (.compareGate g)) F.compare.out).at (point o₂ .bit)
    v k := ∑ e, (c k e).val * point o₁ .long (.equal e) + point o₁ .long (.m k)
    v' k := ∑ e, c k e * (F.toQ (point o₂ .res (.copy e)) + 4) + F.toQ (point o₁ .res (.m k)) }
def thirdList : F.Entries := { seed t := point o₁ .bit (.seed t) }
def fourthList (A : Mat) (j : p.Party) : F.Entries :=
  let t : Vec 6 Fq := A.app (fun i => F.toQ (point o₂ .res (.copy (.inl i)))) + fun i => F.toQ (point o₂ .res (.copy (.inr i)))
  { t i := if F.κz ∣ i.val then ∑ ς, ∑ l : Fin (6 * 256) with l.val = i.val + ς.val, F.slotsQ.basis (F.zslot ς) (F.ptsQ.x j) * t l else 0 }

/-! ## What the slots y of a list show -/
variable (y : F.σ → F.Entries)
def opened : F.Opened := (fun t s => (y s).e t, (y F.base).d)
/-- The tests on list 2: the key test, and the tie between the two forms of the key. -/
def Passes (o : F.Opened) : Prop :=
  (∀ i, F.bits.out (y (F.maskAt i).1).less (F.maskAt i).2 + (if o.number i < cap i then 1 else 0) = 1) ∧
  ∀ k, ((F.long.out ((y F.base).v k) (F.lane F.first .long)).val : Fq) = (y F.base).v' k
def seedOf : Rho := F.seed (F.toK (F.bits.glue (y F.base).seed))
def imageOf : Vec 6 Fq := fun l => ∑ ς with ς.val = l.val % F.κz, ∑ i : Fin (6 * 256) with i.val + ς.val = l.val, (y (F.zslot ς)).t i
/-- The points of the key that a party stores, beside s modulo 2^17. -/
def keyOf : KeyPoints F.rings := ⟨fun ς i => F.toQ (point o₂ .res (.turn ς i)), fun k => point o₁ .long (.gram k)⟩

/-! ## Items -/
variable (F) in
/-- The name of an item: the last digest of its batch, and its index. -/
def name (g : F.Dg) (a : F.Index) : Name := (Fintype.equivFin F.Dg g).val * F.most + a
/-- The items of a batch. A batch of attempts has one coin for each attempt. -/
def Order.items (g : F.Dg) : F.Order → List Item
  | .attempts _ n => ((List.finRange F.most).filter (·.val < n)).flatMap fun a => [.attempt (F.name g a), .coin (F.name g a)]
  | .kits _ n => ((List.finRange F.most).filter (·.val < n)).map fun a => .kit (F.name g a)
  | _ => []
/-- What a party keeps of a pass with the last digest g and the outputs o. -/
def learn (m : Mine F.rings) (g : F.Dg) (o : F.setting.Outs) : F.Order → Mine F.rings :=
  let put {β : Type} (old : Name → β) (new : F.Index → β) : Name → β := fun n => if h : ∃ a, n = F.name g a then new h.choose else old n
  let whole (x : Fin F.bits.d → F.BitWire) : F.K := F.toK (F.bits.glue fun t => point o .bit (x t))
  fun
  | .attempts .. => { m with
      attempt := put m.attempt fun a =>
        { x₁ i := point o .short (.x (F.spot a).1 (.inl i)), x₂ i := point o .short (.x (F.spot a).1 (.inr i)), u k := point o .short (.u (F.uAt (a, k)).1)
          μ i := F.toQ (point o .res (.mu a i)), blind l := whole (.blind a l) }
      places := put m.places fun a => some ⟨fun _ => pos .short (F.spot a).2, fun _ => pos .short (F.spot a).2, fun k => F.lane (F.uAt (a, k)).2 .short⟩
      coin := put m.coin fun a => whole (.toss a) }
  | .kits .. => { m with
      kit := put m.kit fun a => ⟨point o .long (.rho (F.rhoAt a).1), point o .long (.cover a), fun b => F.toK (algebraMap _ _ (point o .bit (.verdict a b)))⟩
      lane := put m.lane fun a => F.lane (F.rhoAt a).2 .long }
  | _ => m
/-- The integers that an honest dealer draws, r under 2^33 and m under 2^56, in both rings. -/
def masks : PMF F.setting.Priv := (fun y : (F.Keys × F.σ × F.bits.Lane → Fin (2 ^ 33)) × (Fin 12 → Fin (2 ^ 56)) =>
  ((fun i => (y.1 i).val, fun k => (y.2 k).val), (fun i => (y.1 i).val, fun k => (y.2 k).val))) <$> unif _
end Frame

end LargeTables.Run
