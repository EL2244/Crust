import MoulinTracked.Proof.Lines35.Expand
import MoulinTracked.Proof.Lines35.LowDefs
import MoulinTracked.Proof.Lines35.SharpTab
import MoulinTracked.Proof.Lines35.SignChkP
import MoulinTracked.Proof.Lines35.SignChkU1
import MoulinTracked.Proof.Lines35.SignChkU2
import MoulinTracked.Proof.Lines35.SignChkU3
import MoulinTracked.Proof.Lines35.SignChkU4
import MoulinTracked.Proof.Lines35.SignChkU5
import MoulinTracked.Proof.Lines35.SignChkU6
import MoulinTracked.Proof.Lines35.SignChkZ1
import MoulinTracked.Proof.Lines35.SignChkZ10
import MoulinTracked.Proof.Lines35.SignChkZ11
import MoulinTracked.Proof.Lines35.SignChkZ12
import MoulinTracked.Proof.Lines35.SignChkZ13
import MoulinTracked.Proof.Lines35.SignChkZ14
import MoulinTracked.Proof.Lines35.SignChkZ2
import MoulinTracked.Proof.Lines35.SignChkZ3
import MoulinTracked.Proof.Lines35.SignChkZ4
import MoulinTracked.Proof.Lines35.SignChkZ5
import MoulinTracked.Proof.Lines35.SignChkZ6
import MoulinTracked.Proof.Lines35.SignChkZ7
import MoulinTracked.Proof.Lines35.SignChkZ8
import MoulinTracked.Proof.Lines35.SignChkZ9
import MoulinTracked.Proof.Lines35.SignPar
import MoulinTracked.Proof.Lines35.SignU

open MeasureTheory Finset
open scoped Classical Nat

set_option maxRecDepth 100000

namespace MoulinTracked.Proof.Lines35.Sign

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma four_ok : (Sharp.cyc fun a b c d => cq a * cq b * cq c * cq d) ≤ (z0T.getD 4 0 : ℕ) := by
  simp only [Sharp.cyc, Sharp.nc_eq]
  decide +kernel

lemma tab_ok : ∀ e ∈ tabZ, e.2.length ≤ 52 + 1 ∧ ∃ B, chkZ B 121 e.1 muT muF z0T e.2 = true := by
  simp only [tabZ, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, _, z0_ok⟩, ⟨by decide +kernel, _, z8_ok⟩, ⟨by decide +kernel, _, z10_ok⟩,
    ⟨by decide +kernel, _, z12_ok⟩, ⟨by decide +kernel, _, z14_ok⟩, ⟨by decide +kernel, _, z16_ok⟩,
    ⟨by decide +kernel, _, z20_ok⟩, ⟨by decide +kernel, _, z24_ok⟩, ⟨by decide +kernel, _, z28_ok⟩,
    ⟨by decide +kernel, _, z32_ok⟩, ⟨by decide +kernel, _, z36_ok⟩, ⟨by decide +kernel, _, z40_ok⟩,
    ⟨by decide +kernel, _, z46_ok⟩, ⟨by decide +kernel, _, z52_ok⟩, ⟨by decide +kernel, _, z58_ok⟩,
    ⟨by decide +kernel, _, z64_ok⟩, ⟨by decide +kernel, _, z72_ok⟩, ⟨by decide +kernel, _, z80_ok⟩,
    ⟨by decide +kernel, _, z90_ok⟩, ⟨by decide +kernel, _, z100_ok⟩, ⟨by decide +kernel, _, z112_ok⟩,
    ⟨by decide +kernel, _, z124_ok⟩, ⟨by decide +kernel, _, z136_ok⟩, ⟨by decide +kernel, _, z148_ok⟩,
    ⟨by decide +kernel, _, z160_ok⟩, ⟨by decide +kernel, _, z180_ok⟩, ⟨by decide +kernel, _, z200_ok⟩,
    ⟨by decide +kernel, _, z224_ok⟩, ⟨by decide +kernel, _, z250_ok⟩, ⟨by decide +kernel, _, z320_ok⟩⟩

noncomputable def w35 (e : Fin H × Fin 93) : ℝ := √6422 * omE (√(65 / 6422)) e.1 e.2

lemma weight_nn : ∀ t < 3, ∀ k < 93, 0 ≤ weightOf t k := by decide +kernel

lemma w35_facts (e : Fin H × Fin 93) : 0 ≤ w35 e ∧ w35 e ^ 2 = W35 e := by
  have hk := kind3 e.1
  have hw := weight_eq _ hk _ e.2.2
  have h0 := weight_nn _ hk _ e.2.2
  unfold w35 omE W35 tr
  rw [type_eq]
  generalize PRO.kindN e.1 = t at hk hw h0
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    interval_cases t <;> norm_num [s3]
  · rw [if_neg h] at hw
    rw [hw, mul_div_cancel₀ _ (by positivity)]
    refine ⟨by exact_mod_cast h0, ?_⟩
    interval_cases t <;> simp [s3]

set_option linter.constructorNameAsVariable false in
lemma of_chk {L h : ℕ} {out} (hc : chkU L h tabZ out = true) (hp : ∀ o ∈ out, o.1 ≠ 0) :
    ∀ o ∈ out, SignBound (√(65 / 6422)) L o.1 ((o.2.1 : ℝ) / 2 ^ o.2.2) := by
  intro o ho G Y hY hG hb
  have g : ∀ e ∈ pick L tabZ, Good lines (fun e => w35 e ^ 2) L e := by
    rw [funext fun e => (w35_facts e).2, lines_eq]
    exact good_of (geo8 PRO_good) (par35 par_ok) (by norm_num) (z35 par_ok four_ok) tab_ok L
  have h1 := chkU_ok (fun e => (w35_facts e).1) hc g o ho
  have h2 := (join (hp o ho) (evenSub L) hG hb).trans_eq (av_scale (L := L) (fun S hS => by
    simp only [evenSub, mem_filter] at hS; exact hS.2.2.2)
    (fun e => omE (√(65 / 6422)) e.1 e.2) nt (show (0 : ℝ) < 6422 by norm_num) Y)
  rw [← evenSub_eq] at h1
  refine le_trans h2 (le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h1) (by positivity)) (le_of_eq ?_))
  · simp only [nt, w35, Nat.cast_prod]
  rw [← mul_pow]
  congr 1
  field_simp

def tab : List (ℕ × ℕ × ℕ × ℕ) :=
  ([(4, o4), (5, o5), (6, o6), (7, o7), (8, o8), (9, o9), (10, o10), (11, o11), (12, o12), (13, o13),
    (14, o14), (15, o15), (16, o16), (17, o17), (18, o18), (19, o19), (20, o20), (21, o21), (22, o22), (23, o23),
    (24, o24), (25, o25), (26, o26), (27, o27), (28, o28), (29, o29), (30, o30), (31, o31), (32, o32), (33, o33),
    (34, o34), (35, o35), (36, o36), (37, o37), (38, o38), (39, o39), (40, o40), (41, o41), (42, o42), (43, o43),
    (44, o44), (45, o45), (46, o46), (47, o47), (48, o48), (49, o49), (50, o50), (51, o51), (52, o52)] : List (ℕ × List (ℕ × ℕ × ℕ))).flatMap
    fun e => e.2.map fun o => (e.1, o)

theorem bound : ∀ e ∈ tab, SignBound (√(65 / 6422)) e.1 e.2.1 ((e.2.2.1 : ℝ) / 2 ^ e.2.2.2) := by
  simp only [tab, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨of_chk u4_ok (by decide), of_chk u5_ok (by decide), of_chk u6_ok (by decide), of_chk u7_ok (by decide),
    of_chk u8_ok (by decide), of_chk u9_ok (by decide), of_chk u10_ok (by decide), of_chk u11_ok (by decide),
    of_chk u12_ok (by decide), of_chk u13_ok (by decide), of_chk u14_ok (by decide), of_chk u15_ok (by decide),
    of_chk u16_ok (by decide), of_chk u17_ok (by decide), of_chk u18_ok (by decide), of_chk u19_ok (by decide),
    of_chk u20_ok (by decide), of_chk u21_ok (by decide), of_chk u22_ok (by decide), of_chk u23_ok (by decide),
    of_chk u24_ok (by decide), of_chk u25_ok (by decide), of_chk u26_ok (by decide), of_chk u27_ok (by decide),
    of_chk u28_ok (by decide), of_chk u29_ok (by decide), of_chk u30_ok (by decide), of_chk u31_ok (by decide),
    of_chk u32_ok (by decide), of_chk u33_ok (by decide), of_chk u34_ok (by decide), of_chk u35_ok (by decide),
    of_chk u36_ok (by decide), of_chk u37_ok (by decide), of_chk u38_ok (by decide), of_chk u39_ok (by decide),
    of_chk u40_ok (by decide), of_chk u41_ok (by decide), of_chk u42_ok (by decide), of_chk u43_ok (by decide),
    of_chk u44_ok (by decide), of_chk u45_ok (by decide), of_chk u46_ok (by decide), of_chk u47_ok (by decide),
    of_chk u48_ok (by decide), of_chk u49_ok (by decide), of_chk u50_ok (by decide), of_chk u51_ok (by decide),
    of_chk u52_ok (by decide)⟩

end MoulinTracked.Proof.Lines35.Sign
