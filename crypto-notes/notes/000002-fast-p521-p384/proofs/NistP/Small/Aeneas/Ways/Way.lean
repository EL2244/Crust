import NistP.Small.Aeneas.Ways.Kits
import NistP.Small.Aeneas.Glue.Fine
import NistP.Small.Aeneas.Glue.Way
import NistP.Small.Aeneas.Layouts
import NistP.Small.Aeneas.Writers
/-! # What is checked on a dump under a method -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Layout Param

def Way {C} (K : Kit C) (Q : NistP.Params) (D : Dump) : Prop :=
  (0 < D.method ∧ D.method ≤ 10) ∧ allOk (D.chosen 0) K.f.bits.val K.f.entry.val (K.f.kind matches .Ifma384 | .Ifma521) ∧ (Sane D ∧ Sane D.swap ∧ shape D.form = shape K.D.form ∧ D.form.entryClass = K.D.form.entryClass) ∧ fineWindows D ∧
  (∃ l ∈ bestOf K.f.kind, Fit Q (K.f.unit.val == 1) false K.f.entry.val K.f.least.val l D) ∧
  Shadow.programsOk (Shadow.abs K.f) D (40880 - (Seam.words D 0 + 7) / 8 * 8 - Seam.words D 1) (D.constants.take 50)
instance {C} (K : Kit C) (Q D) : Decidable (Way K Q D) := by unfold Way; infer_instance

theorem combs_under {f} {D E : Dump} (l : D.combs.length = 4) (h : Shadow.Ok f D) : Shadow.combOk f (D.under E) 0 ∧ Shadow.combOk f (D.under E) 1 ∧ Shadow.combOk f (D.under E) 3 := by
  have e (i) (hi : i < 4) (n : i ≠ 2) : Shadow.combOk f (D.under E) i = Shadow.combOk f D i := by
    have a : (D.under E).comb i = D.comb i := by simp [Dump.under, Dump.comb, List.getElem?_append_left (l ▸ hi)]
    have b : (D.under E).writers.getD i [] = D.writers.getD i [] := by simp [Dump.under, List.getElem?_set_ne n.symm]
    simp only [Shadow.combOk, Shadow.shapeOf, a, b]; rfl
  rw [e 0 (by decide) (by decide), e 1 (by decide) (by decide), e 3 (by decide) (by decide)]; exact h.2

/-- All that the theorems on the crate take of such a dump -/
def Passes {C} (K : Kit C) (Q : NistP.Params) (D : Dump) : Prop :=
  Way K Q D ∧ D.Fine C K.R ∧ Shadow.combOk (Shadow.abs K.f) D 0 ∧ Shadow.combOk (Shadow.abs K.f) D 1 ∧ Shadow.combOk (Shadow.abs K.f) D 3

theorem laysBy384 (cpu k) (o : Offers k) {D : Dump} (c : Sane D) (h : shape D.form = shape (kit384 cpu k).D.form) (ec : D.form.entryClass = (kit384 cpu k).D.form.entryClass) : let K := (kit384 cpu k).by cpu D; Lays P384 D K.X K.f K.split := by
  cases k
  case Ifma384 => exact ifma384' c o (.inl rfl) (h.trans sane_ifma384.2)
  case Narrow384 => exact ifma384' c o (.inr rfl) (h.trans sane_ifma128384.2)
  case Avx2384 => exact avx2384' c o rfl (h.trans sane_avx2384.2)
  case Sve384 => intro K; exact singles384 (f := K.f) c (.inl ⟨rfl, o⟩) (h.trans sane_sve384.2) (ec.trans (show Lit.sve384.form.entryClass = 0 by decide +kernel))
  case Neon384 => intro K; exact singles384 (f := K.f) c (.inr ⟨rfl, o⟩) (h.trans sane_neon384.2) (ec.trans (show Lit.neon384.form.entryClass = 0 by decide +kernel))
  case Mulx384 => exact mulx384' c o rfl (h.trans sane_mulx384.2)
  case Words384 => exact eights384 c o rfl (h.trans sane_words384.2)
  all_goals exact Layout.words384 c rfl (h.trans sane_portable384.2)

theorem laysBy521 (cpu k) (o : Offers k) {D : Dump} (c : Sane D) (h : shape D.form = shape (kit521 cpu k).D.form) (ec : D.form.entryClass = (kit521 cpu k).D.form.entryClass) : let K := (kit521 cpu k).by cpu D; Lays P521 D K.X K.f K.split := by
  cases k
  case Ifma521 => exact ifma521' c o (.inl rfl) (h.trans sane_ifma521.2)
  case Narrow521 => exact ifma521' c o (.inr rfl) (h.trans sane_ifma128521.2)
  case Avx2521 => exact avx2521' c o rfl (h.trans sane_avx2521.2)
  case Sve521 => exact singles521 c o rfl (h.trans sane_sve521.2)
  case Mulx521 => exact Layout.mulx c o rfl (h.trans sane_mulx521.2)
  case Neon521 => exact pairs521 c o rfl (h.trans sane_neon521.2)
  all_goals exact words521 c rfl (h.trans sane_portable521.2)

end NistP.Small.Aeneas
