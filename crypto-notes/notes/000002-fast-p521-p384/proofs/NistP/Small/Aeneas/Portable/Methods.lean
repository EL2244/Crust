import NistP.Small.Aeneas.Portable
import NistP.Small.Aeneas.Portable.Under
import NistP.Small.Aeneas.Portable.Methods.P384x1
import NistP.Small.Aeneas.Portable.Methods.P384x2
import NistP.Small.Aeneas.Portable.Methods.P384x3
import NistP.Small.Aeneas.Portable.Methods.P384x4
import NistP.Small.Aeneas.Portable.Methods.P384x5
import NistP.Small.Aeneas.Portable.Methods.P384x6
import NistP.Small.Aeneas.Portable.Methods.P384x7
import NistP.Small.Aeneas.Portable.Methods.P384x8
import NistP.Small.Aeneas.Portable.Methods.P384x9
import NistP.Small.Aeneas.Portable.Methods.P384x10
import NistP.Small.Aeneas.Portable.Methods.P521x1
import NistP.Small.Aeneas.Portable.Methods.P521x2
import NistP.Small.Aeneas.Portable.Methods.P521x3
import NistP.Small.Aeneas.Portable.Methods.P521x4
import NistP.Small.Aeneas.Portable.Methods.P521x5
import NistP.Small.Aeneas.Portable.Methods.P521x6
import NistP.Small.Aeneas.Portable.Methods.P521x7
import NistP.Small.Aeneas.Portable.Methods.P521x8
import NistP.Small.Aeneas.Portable.Methods.P521x9
import NistP.Small.Aeneas.Portable.Methods.P521x10
/-! # The portable machine under the methods of Curve::with -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Port

instance (D) : Decidable (Wide D) := by unfold Wide; infer_instance

theorem carried {D E : Dump} (l : D.combs.length = 4 ∧ D.programs.length = 21 ∧ D.writers.length = 4 ∧ D.choice = 0) (r : ∀ i < 15, ∃ A, runOk D i A) (w : ∀ i ∈ [0, 1, 3], ∃ A, writerOk D i A)
    {a b c d} (r1 : runOk (D.under E) 1 a) (r15 : runOk (D.under E) 15 b) (r16 : runOk (D.under E) 16 c) (r17 : runOk (D.under E) 17 d) :
    (∀ i, Reached (D.under E) i → ∃ A, runOk (D.under E) i A) ∧ (∃ A, writerOk (D.under E) 0 A) ∧ (∃ A, writerOk (D.under E) 1 A) ∧ ∃ A, writerOk (D.under E) 3 A := by
  refine ⟨fun i hi => ?_, writerOk_under E l (i := 0) (by simp) ▸ w 0 (by simp), writerOk_under E l (i := 1) (by simp) ▸ w 1 (by simp), writerOk_under E l (i := 3) (by simp) ▸ w 3 (by simp)⟩
  obtain rfl | rfl | rfl | rfl | h : i = 1 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i < 15 ∧ i ≠ 1 := by unfold Reached at hi; omega
  exacts [⟨_, r1⟩, ⟨_, r15⟩, ⟨_, r16⟩, ⟨_, r17⟩, runOk_under E l h.1 h.2 ▸ r i h.1]

def methods384 : List Dump := [Dumps.portable384x1, Dumps.portable384x2, Dumps.portable384x3, Dumps.portable384x4, Dumps.portable384x5, Dumps.portable384x6, Dumps.portable384x7, Dumps.portable384x8, Dumps.portable384x9, Dumps.portable384x10]
theorem static384 : ∀ D ∈ methods384, Static P384 D 6 (2 ^ 384) ∧ Port.Plain D ∧ Wide D ∧ D.choice = 0 ∧ D.constants.set 169 0 = D.constants := by decide +kernel
theorem passes384 : ∀ D ∈ methods384, (∀ i, Reached D i → ∃ A, runOk D i A) ∧ ∀ i ∈ [0, 1, 3], ∃ A, writerOk D i A := by
  have l : Lit.portable384.combs.length = 4 ∧ Lit.portable384.programs.length = 21 ∧ Lit.portable384.writers.length = 4 ∧ Lit.portable384.choice = 0 := by decide +kernel
  simp only [methods384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x1_1 run384x1_15 run384x1_16 run384x1_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x2_1 run384x2_15 run384x2_16 run384x2_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x3_1 run384x3_15 run384x3_16 run384x3_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x4_1 run384x4_15 run384x4_16 run384x4_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x5_1 run384x5_15 run384x5_16 run384x5_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x6_1 run384x6_15 run384x6_16 run384x6_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x7_1 run384x7_15 run384x7_16 run384x7_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x8_1 run384x8_15 run384x8_16 run384x8_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x9_1 run384x9_15 run384x9_16 run384x9_17,
    carried l (runOk_cpu _ 0 ▸ runs384 0) (writerOk_cpu _ 0 ▸ writers384 0) run384x10_1 run384x10_15 run384x10_16 run384x10_17⟩
/-- The portable machine obeys under each method. -/
theorem portableX384 (cpu) {D} (h : D ∈ methods384) (ok : (forCpu (D.chosen 0) cpu).Fine P384 (2 ^ 384)) : Obeys P384 (forCpu (D.chosen 0) cpu) format384 words.run384 [119] := by
  obtain ⟨s, pl, wd, c⟩ := static384 D h
  rw [unchosen c] at ok ⊢
  exact obeys arith384 total384 (fun _ _ _ h => h.2) (s.cpu cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl wd (runOk_cpu D cpu ▸ (passes384 D h).1) (writerOk_cpu D cpu ▸ (passes384 D h).2)

def methods521 : List Dump := [Dumps.portable521x1, Dumps.portable521x2, Dumps.portable521x3, Dumps.portable521x4, Dumps.portable521x5, Dumps.portable521x6, Dumps.portable521x7, Dumps.portable521x8, Dumps.portable521x9, Dumps.portable521x10]
theorem static521 : ∀ D ∈ methods521, Static P521 D 9 (2 ^ 576) ∧ Port.Plain D ∧ Wide D ∧ D.choice = 0 ∧ D.constants.set 169 0 = D.constants := by decide +kernel
theorem passes521 : ∀ D ∈ methods521, (∀ i, Reached D i → ∃ A, runOk D i A) ∧ ∀ i ∈ [0, 1, 3], ∃ A, writerOk D i A := by
  have l : Lit.portable521.combs.length = 4 ∧ Lit.portable521.programs.length = 21 ∧ Lit.portable521.writers.length = 4 ∧ Lit.portable521.choice = 0 := by decide +kernel
  simp only [methods521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x1_1 run521x1_15 run521x1_16 run521x1_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x2_1 run521x2_15 run521x2_16 run521x2_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x3_1 run521x3_15 run521x3_16 run521x3_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x4_1 run521x4_15 run521x4_16 run521x4_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x5_1 run521x5_15 run521x5_16 run521x5_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x6_1 run521x6_15 run521x6_16 run521x6_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x7_1 run521x7_15 run521x7_16 run521x7_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x8_1 run521x8_15 run521x8_16 run521x8_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x9_1 run521x9_15 run521x9_16 run521x9_17,
    carried l (runOk_cpu _ 0 ▸ runs521 0) (writerOk_cpu _ 0 ▸ writers521 0) run521x10_1 run521x10_15 run521x10_16 run521x10_17⟩
/-- The portable machine obeys under each method. -/
theorem portableX521 (cpu) {D} (h : D ∈ methods521) (ok : (forCpu (D.chosen 0) cpu).Fine P521 (2 ^ 576)) : Obeys P521 (forCpu (D.chosen 0) cpu) format521 words.run521 [119] := by
  obtain ⟨s, pl, wd, c⟩ := static521 D h
  rw [unchosen c] at ok ⊢
  exact obeys arith521 total521 (fun _ _ _ h => h.2) (s.cpu cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl wd (runOk_cpu D cpu ▸ (passes521 D h).1) (writerOk_cpu D cpu ▸ (passes521 D h).2)

end NistP.Small.Aeneas
