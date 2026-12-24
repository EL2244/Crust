import Refine.SeedEngineFirm.Statement.Sweep
import RobustTools.Statement.Keys
import Rust.SeedEngineSpot.Funs
/-! # Points that fit

The paragraph on fit in section 2 of specs/exact-robust.md. Points modulo 2^n are read in n bits. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset Polynomial
open seed_engine.firm.fit (At)

/-- Lane by lane, the values y of the holders in S lie on a polynomial of degree f, at the points x. -/
def OnCurve {R : Type} [CommRing R] (x : ℕ → R) (f count S : ℕ) (y : ℕ → List R) : Prop :=
  ∀ i < count, ∃ g : R[X], g.natDegree ≤ f ∧ ∀ l ∈ members S, g.eval (x l) = (y l).getD i 0
/-- The points y of the holders in S fit. -/
def Lie (t : keys.Terms) (ring : Ring) (count S : ℕ) (y : ℕ → Vec) : Prop :=
  let f := t.f.val; let m := degreeOf t
  match ring with
  | .Residue => OnCurve pointQ f count S (y · |>.qs)
  | .F => OnCurve (inF <| pointQ ·) f count S (y · |>.fs)
  | .Short => OnCurve pointS f count S (y · |>.ss)
  | .P26 => OnCurve (inP <| pointS ·) f count S (y · |>.ts)
  | .Z n | .L n => OnCurve (pointZ m n.val) f count S (y · |>.ls n.val)
  | .Large => OnCurve Large.pointP f count S (y · |>.larges)
  | .Large6 => OnCurve (Large.inSix <| Large.pointP ·) f count S (y · |>.large6s)
  | _ => OnCurve (pointE m) f count S (y · |>.ks)
/-- S is a set of 2f + 1 or more of the holders H whose points fit. -/
def Quorum (t : keys.Terms) (ring : Ring) (count H : ℕ) (y : ℕ → Vec) (S : ℕ) : Prop :=
  S &&& H = S ∧ 2 * t.f.val < (members S).card ∧ Lie t ring count S y
/-- The greatest such set, if there is one. -/
def agreed (t : keys.Terms) (ring : Ring) (count H : ℕ) (y : ℕ → Vec) : Option ℕ :=
  if h : ∃ S, Quorum t ring count H y S ∧ ∀ S', Quorum t ring count H y S' → S' &&& S = S' then some h.choose else none
/-- The point at which a polynomial is read, and the first f + 1 members of a set. -/
def pointAt (t : keys.Terms) : At → Weights
  | .Holder v => holderAt (degreeOf t) v.val
  | .Slot s => slotAt t s.val
def panelOf (t : keys.Terms) (S : ℕ) : Finset ℕ := ((listed S).take (t.f.val + 1)).toFinset
/-- The values at the point a of the polynomials through the first f + 1 points. -/
def through (t : keys.Terms) (ring : Ring) (count S : ℕ) (y : ℕ → Vec) (a : Weights) : Vec :=
  let x := holderAt (degreeOf t)
  combine ring count (panelOf t S) (fun j => prodOn ((panelOf t S).erase j) fun l => (a - x l) * (x j - x l)⁻¹) y
/-- The vectors hold the points y of the holders H, rising. -/
def ArePoints (t : keys.Terms) (ring : Ring) (count H : ℕ) (d : List store.Data) (y : ℕ → Vec) : Prop :=
  List.Forall₂ (fun a l => IsVec (degreeOf t) (degreeOf t) ring count a (y l) ∧ (y l).There) d (listed H)
/-- The rings and sizes that the calls take. -/
structure Fitting (t : keys.Terms) (ring : Ring) (count H : ℕ) : Prop where
  terms : Valid t
  holders : H < 2 ^ t.n.val
  ring : RingOk ring ∧ Served ring
  count : 0 < count ∧ count < cap

/-- **fits, read and agree.** Residues modulo q are read also at the slot after the last. agree is claimed among 3f + 1 holders or fewer. -/
def FitCalls : Prop := Words64 → ∀ t ring (count : Usize) (H : U32) (d : Slice store.Data) y, Fitting t ring count.val H.val →
  ArePoints t ring count.val H.val d.val y →
  firm.fit.fits t ring count H d ⦃ r => (r = true ↔ Lie t ring count.val H.val y) ⦄ ∧
  (∀ a, H.val ≠ 0 → (match a with | .Holder v => v.val < t.n.val | .Slot s => s.val < t.slots.val ∨ ring = .Residue ∧ s.val = t.slots.val) →
    firm.fit.read t ring count H d a ⦃ r => IsVec (degreeOf t) (degreeOf t) ring count.val r (through t ring count.val H.val y (pointAt t a)) ⦄) ∧
  (∀ S : U32, S.val &&& H.val = S.val → firm.fit.kept H S d ⦃ r => ArePoints t ring count.val S.val r.val y ⦄) ∧
  ((members H.val).card ≤ 3 * t.f.val + 1 → firm.fit.agree t ring count H d ⦃ r => r.map (·.val) = agreed t ring count.val H.val y ⦄)

/-- **agree gives none unless each holder has one point,** on all inputs. -/
def FitCounts : Prop := ∀ t ring count (H : U32) (d : Slice store.Data), d.val.length ≠ (members H.val).card →
  firm.fit.agree t ring count H d ⦃ r => r = none ⦄

/-- **Among 3f + 1 holders or fewer, a quorum lies in one greatest quorum,** and a curve is a polynomial of the model. -/
def Agreed : Prop := (∀ t ring count H y, Fitting t ring count H → (members H).card ≤ 3 * t.f.val + 1 →
    ∀ S, Quorum t ring count H y S → ∃ G ∈ agreed t ring count H y, Quorum t ring count H y G ∧ S &&& G = S) ∧
  ∀ n ≤ 32, ∀ (R : Type) [CommRing R] (π : SeedEngine.Points (Fin n) R) (x : ℕ → R), (∀ j, π.x j = x j) → ∀ f count, ∀ S < 2 ^ n, ∀ y,
    OnCurve x f count S y ↔ ∀ i < count, RobustTools.Lies π (among n S) f fun l => (y l).getD i 0

end Refine.SeedEngineFirm
