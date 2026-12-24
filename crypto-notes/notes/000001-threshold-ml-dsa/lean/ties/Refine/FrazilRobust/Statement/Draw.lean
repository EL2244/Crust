import Refine.FrazilRobust.Statement.Items
import Refine.Frazil.Statement.Draw
import RobustTables.Statement.Setting
import Rust.FrazilRobust.Funs.Draw
/-! # The points that a holder draws from pieces, and those of a response

The paragraph on the program in section 5 of specs/frazil-robust.md. Pieces and forms are those of Refine.Frazil, over
all sets. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open _root_.MoulinCores (Chal)

/-- The streams of the batch with the name rid. -/
abbrev Streams := Refine.Frazil.Source
section
variable (σ : Streams) (p : Profile)
/-- μ at place i of attempt y, at the point 0 and in the lane of the place. -/
def muAt (y i : ℕ) : Fq := σ.overQ 0 (σ.residue · (muString p y i))
def muLane (y i : ℕ) : Fq := σ.overQ (i % lanes p + 1) (σ.residue · (muString p y i))
/-- r in a slot, and its form modulo P. -/
def rAt (slot y i : ℕ) : GR σ.deg 17 := σ.overG 17 slot (σ.r y i)
def rScaled (y i : ℕ) : Fp := σ.overM P 0 fun a => near P (σ.r y i a : ZMod (2 ^ 17))
/-- The mask of kit y, and the form ϱ of its pieces scaled to 2^22, modulo 2^32. -/
def maskOf (y : ℕ) : Fp := σ.overM P 0 (σ.value P · (4 * kitAt y))
def turnOf (slot y : ℕ) : GR σ.deg 32 := σ.overG 32 slot (σ.piece P (2 ^ 22) (4 * kitAt y) (4 * kitAt y + 2))
/-- x holds the points of attempt y, or of kit y, of a batch on κ slots. -/
structure DrewAttempt (κ y : ℕ) (x : draw.OfAttempt) : Prop where
  mask : nats x.mask.val = residues 1280 (muAt σ p y)
  lanes : nats x.lanes.val = residues 1280 (muLane σ p y)
  r : nats x.r.val = planes 256 (rAt σ (y % κ) y)
  u : nats x.u.val = residues 256 (rScaled σ y)
def DrewKit (κ y : ℕ) (x : draw.OfKit) : Prop :=
  x.mask.val = (maskOf σ y).val ∧ nats x.scaled.val = coordsG σ.deg 32 (turnOf σ (y % κ) y) ++ List.replicate (8 - σ.deg) 0
end
/-- The point of μ + c s₁ at place i, from the points s of s₁ in each of κ lanes and the points μ, each in its lane. -/
def placeOf (κ : ℕ) (s : ℕ → Vec 5 Fq) (μ : Vec 5 Fq) (c : Chal) : Vec 5 Fq := fun i => μ i + Common.scale c (s (i.val % κ)) i
/-- A list of 1,280 numbers as a vector, a vector as its list, and a list of 256 integers as a challenge. -/
def asVec (l : List ℕ) : Vec 5 Fq := fun i => l[i.val]!
def asList (v : Vec 5 Fq) : List ℕ := List.ofFn fun i => (v i).val
def asChal (l : List ℤ) : Chal := fun i => l[i.val]!

variable [X : Ext]
/-- **One pass over the seeds for each slot gives these points,** for up to 1,024 items with numbers under 2^20. -/
def Draws : Prop := ∀ aes, Sound aes → ∀ k p (rid : Digest) (κ : Usize) (a b : Slice Usize), Fit k → Robust p → Serves k.terms p →
  0 < κ.val → κ.val ≤ p.slots.val → a.val.length + b.val.length ≤ 1024 → (∀ y ∈ a.val ++ b.val, y.val < 2 ^ 20) →
  let σ := ofBatch aes k (bytes rid.val)
  draw.items k p (rid, κ) a b ⦃ x y => List.Forall₂ (DrewAttempt σ p κ.val) (nats a.val) x.val ∧
    List.Forall₂ (DrewKit σ κ.val) (nats b.val) y.val.val ⦄

omit X in
/-- **The points of a response,** for a challenge with entries -1, 0 and 1. -/
def Responds : Prop := Words64 → ∀ (s : Slice (alloc.vec.Vec U32)) (c : Slice I64) (μ : Slice U32), 0 < s.val.length →
  (∀ v ∈ s.val, Sized 1280 q v.val) → Sized 1280 q μ.val → c.val.length = 256 → (∀ x ∈ ints c.val, |x| ≤ 1) →
  draw.response s c μ ⦃ r => nats r.val.val =
    asList (placeOf s.val.length (fun l => asVec (nats (s.val[l]!).val)) (asVec (nats μ.val)) (asChal (ints c.val))) ⦄

omit X in
open _root_.MoulinTables _root_.RobustTables in
/-- **These are the points of (Z2) in the model.** -/
def PlacesJoined : Prop := ∀ (π : MoulinTables.Profile) (Y : Firm π) (C : Finset π.Party) (k m : Wire.Named Y.R) s₁ μ c (j : π.Party)
  (x : ℕ → Vec 5 Fq), 0 < π.T - π.f → (∀ l : Fin (π.T - π.f), x l = fun i => Y.R.ptsQ.fill (Y.R.lanes.x l) C (s₁ i) (k.s₁ l · i) j) →
  Firm.places C k m s₁ μ c j = placeOf (π.T - π.f) x
    (fun i => ∑ l with l.val = i.val % (π.T - π.f), Y.R.ptsQ.fill (Y.R.lanes.x l) C (μ i) (m.μ · i) j) c

end Refine.FrazilRobust
