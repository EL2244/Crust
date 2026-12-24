import Graupel.Statement.RejectionSimulator
open Graupel Graupel.Rejection

namespace Mldsa.LawG.VG.VgplanP

def addChk : Bool :=
  (List.range 4096).all (fun lam => decide (planMask lam = planMask (lam / 128 * 128) + planMask (lam % 128)) &&
    decide (planMask (lam % 128) ≤ planMask 127)) &&
  (List.range 32).all (fun top => decide (planMask (top * 128 + 127) = planMask (top * 128) + planMask 127))

theorem add_ok : addChk = true := by decide +kernel

lemma pp3 : P ^ 3 = 454756609 := by norm_num [P]
lemma tt_eq : P4 = 349707832321 := by norm_num [P4, P]

lemma group_edge {l : ℕ} (hl : l < P4) :
    rangeGroup l < 32 ∧ rangeEdge (rangeGroup l) ≤ l ∧ l < rangeEdge (rangeGroup l + 1) := by
  unfold rangeGroup rangeEdge
  rw [pp3]
  rw [tt_eq] at hl
  have hpp : P = 769 := rfl
  rw [hpp]
  omega

lemma add_facts (lam : ℕ) (h : lam < 4096) :
    planMask lam = planMask (lam / 128 * 128) + planMask (lam % 128) ∧ planMask (lam % 128) ≤ planMask 127 ∧
    planMask (lam / 128 * 128 + 127) = planMask (lam / 128 * 128) + planMask 127 := by
  have h1 := add_ok
  unfold addChk at h1
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  obtain ⟨a, b⟩ := h1
  exact ⟨(a lam h).1, (a lam h).2, b (lam / 128) (by omega)⟩

lemma acc_inside {lo hi off l lam : ℕ} (hl : l < P4) (hlam : lam < 4096)
    (h : planAccepts lo hi off l lam = true) : planInside lo hi off (rangeGroup l) (lam / 128) = true := by
  have hg := (group_edge hl).1
  unfold planAccepts planWindow at h
  rw [List.all_eq_true] at h
  have := h (lam / 128) (List.mem_range.2 (by omega))
  have e : (lam / 128 + (rangeGroup l + 32 - lam / 128) % 32) % 32 = rangeGroup l := by omega
  rwa [e] at this

lemma range_of {lo hi off l lam : ℕ} (hl : l < P4) (hlam : lam < 4096) (hhi : hi < P4)
    (h : planAccepts lo hi off l lam = true) :
    (lo : ℤ) ≤ ((l : ℤ) - planMask lam - off) % P4 ∧ ((l : ℤ) - planMask lam - off) % P4 ≤ hi := by
  obtain ⟨-, he1, he2⟩ := group_edge hl
  obtain ⟨m1, m2, m3⟩ := add_facts lam hlam
  have hin := acc_inside hl hlam h
  unfold planInside at hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨i1, i2⟩ := hin
  set g := rangeGroup l
  set low : ℤ := ((rangeEdge g : ℤ) - (planMask (lam / 128 * 128 + 127) + off)) % P4 with hlow
  have ht : (0 : ℤ) < P4 := by rw [tt_eq]; norm_num
  have hl0 : 0 ≤ low := Int.emod_nonneg _ ht.ne'
  set δ : ℤ := ((l : ℤ) - rangeEdge g) + ((planMask 127 : ℤ) - planMask (lam % 128)) with hδ
  have hδ0 : 0 ≤ δ := by
    have : (rangeEdge g : ℤ) ≤ l := by exact_mod_cast he1
    have : (planMask (lam % 128) : ℤ) ≤ planMask 127 := by exact_mod_cast m2
    omega
  have hδ1 : low + δ ≤ hi := by
    have : (l : ℤ) < rangeEdge (g + 1) := by exact_mod_cast he2
    have : (0 : ℤ) ≤ planMask (lam % 128) := Int.natCast_nonneg _
    linarith
  have key : ((l : ℤ) - planMask lam - off) = ((rangeEdge g : ℤ) - (planMask (lam / 128 * 128 + 127) + off)) + δ := by
    rw [hδ]; push_cast [m1, m3]; ring
  have e : ((l : ℤ) - planMask lam - off) % P4 = low + δ := by
    have hh : (hi : ℤ) < P4 := by exact_mod_cast hhi
    rw [key, ← Int.emod_add_emod, ← hlow]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  rw [e]
  exact ⟨by linarith, hδ1⟩

end Mldsa.LawG.VG.VgplanP
