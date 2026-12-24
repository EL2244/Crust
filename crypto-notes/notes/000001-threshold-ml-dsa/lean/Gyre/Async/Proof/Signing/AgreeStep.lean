import Gyre.Async.Proof.Signing.AgreeVals
import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {s : Sid ℕ (V L)}
variable {st : Step} {pub : Pub ℕ (V L)}

theorem gap_vals {K A : Type} [CommRing K] [CommRing A] [Algebra K A] (fs : List (Form K A Wire)) (a : K)
    (want : ℕ → A) (xj x0 d : Wire → A) (hw : ∀ u (h : u < fs.length), fs[u].ev x0 = want u) :
    (fs.zipIdx.map fun (φ, u) => (⟨φ.lin, φ.cst + a • (want u - φ.ev (x0 + d))⟩ : Form K A Wire)).map (·.ev (xj + a • d)) =
      fs.map (·.ev xj) := by
  refine List.ext_getElem (by simp) fun u h1 h2 => ?_
  have hu : u < fs.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, ← hw u hu]
  exact patch_ev _ _ _ _ _

theorem wires_deals {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {s : Sid P A} {pub pub' : Pub P A} (h : pub'.deals = pub.deals) : c.wires .none s pub' = c.wires .none s pub := by
  funext pt; simp only [Ctx.wires, h]
theorem wires_lin {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {s : Sid P A} {pub : Pub P A} (pt d : ℕ → Header P A → Val → A) (a : K) :
    c.wires .none s pub (fun i H v => pt i H v + a • d i H v) = c.wires .none s pub pt + a • c.wires .none s pub d :=
  funext fun w => wire_moved c s _ _ pt d a w

theorem open_gap {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c c' : Ctx K A P}
    {s : Sid P A} {pub : Pub P A} {st : Step} (hs : Both.Same c c') (h1 : pub.deals = [pub.deal])
    (hst : (∃ k, st = .pre k) ∨ st.attemptNo ≠ none) (hm : c.modeOn .none s pub st ≠ .mul) {a : K} {want : ℕ → A}
    {y : Wire → A} {pj p0 d pt pt' : ℕ → Header P A → Val → A}
    (hf : c'.circ.forms s (c.shapeOn .none s pub) (formMsg pub st) pub.vals st =
      (c.circ.forms s (c.shapeOn .none s pub) (formMsg pub st) pub.vals st).zipIdx.map fun (φ, u) =>
        ⟨φ.lin, φ.cst + a • (want u - φ.ev y)⟩)
    (hy : y = c.wires .none s pub fun i H v => p0 i H v + (1 : K) • d i H v)
    (hw : ∀ u (h : u < (c.stepVals .none s pub st p0).length), (c.stepVals .none s pub st p0)[u] = want u)
    (h : c.wires .none s pub pt = c.wires .none s pub pj)
    (h' : c.wires .none s pub pt' = c.wires .none s pub fun i H v => pj i H v + a • d i H v) :
    c'.stepVals .none s pub st pt' = c.stepVals .none s pub st pt := by
  have hm' : c'.modeOn .none s pub st ≠ .mul := by obtain ⟨e, rfl⟩ := hs.eq; exact hm
  rw [stepVals_forms h1 hst hm', stepVals_forms h1 hst hm, same_shapeOn hs, hf, same_wires hs, h, h', hy, wires_lin,
    wires_lin, one_smul]
  refine gap_vals _ _ _ _ _ _ fun u hu => ?_
  rw [← hw u (by rw [stepVals_forms h1 hst hm, List.length_map]; exact hu)]
  simp only [stepVals_forms h1 hst hm, List.getElem_map]

end Gyre.Async.Base
