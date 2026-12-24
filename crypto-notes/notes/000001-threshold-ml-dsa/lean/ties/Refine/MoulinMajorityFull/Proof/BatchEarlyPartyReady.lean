import Refine.MoulinMajorityFull.Proof.LinkKeysBase
import Refine.MoulinMajorityFull.Proof.Program
import MoulinMajority.Proof.Packed.SizeSized
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP
variable {G : Setup}

theorem plan_sum_small {t : MoulinMajority.Task G} (hf : LinkFits t) {n k : ℕ} {rest : List (MoulinMajority.Field G)}
    (h : t.rounds.getD n [] = .sum t.dealers [(false, k)] :: rest) : k < 2 ^ 21 := by
  have ht := hf.task
  have hmem : (Field.sum t.dealers [(false, k)] :: rest) ∈ t.rounds := by
    rcases hn : t.rounds[n]? with _ | l
    · simp [List.getD_eq_getElem?_getD, hn] at h
    · rw [List.getD_eq_getElem?_getD, hn] at h
      simp only [Option.getD_some] at h
      subst h; exact List.mem_of_getElem? hn
  cases t with
  | keygen ρ =>
    have k12 := Plan.sum_le (Task.plan (.keygen ρ : MoulinMajority.Task G)) (by simp [Task.plan])
    simp [Task.rounds, checkRounds] at hmem
    rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  | batch S key z =>
    obtain ⟨K, _ | k', w⟩ := z <;> obtain ⟨-, -, -, hK4, hK32, -⟩ := ht
    · have k12 := Plan.sum_le (Task.plan (.batch S key ⟨K, 0, w⟩ : MoulinMajority.Task G)) (by simp [Task.plan]; omega)
      simp [Task.rounds, checkRounds] at hmem
      rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · have k12 := (Packed.sized ⟨hf.ok, hf.task, Nat.succ_ne_zero k'⟩).check.2.2.2
      simp [Task.rounds] at hmem
      omega
  | reshare S key ρ =>
    simp [Task.rounds] at hmem
theorem shown_agrees {c : moulin_majority_full.program.Program} {m m' : Prog} (hm : Prog.Is c m) (hm' : Prog.Is c m') :
    m'.follows = m.follows ∧ m'.landed = m.landed ∧ m'.values = m.values ∧ m'.waiting = m.waiting ∧
      (m.follows = false → m'.boarding (m'.path 0) = m.boarding (m.path 0)) := by
  have hf : m'.follows = m.follows := by
    have a := hm.follows; have b := hm'.follows
    cases e : m.follows <;> cases e' : m'.follows <;> simp_all
  have hl : m'.lists = m.lists := hm'.lists.symm.trans hm.lists
  have hv : m'.values = m.values := hm'.values.1.symm.trans hm.values.1
  have hla : m'.landed = m.landed := by rw [← hm'.landed.2, ← hm.landed.2, hl]
  have hw : m'.waiting = m.waiting := by simp only [Prog.waiting, ← hm'.count, ← hm.count, hv]
  refine ⟨hf, hla, hv, hw, fun h0 => ?_⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Prog.boarding_spec hm)
  have hr' := (spec_ok _).1 (er ▸ Prog.boarding_spec hm')
  rw [← (hr'.1 (hf.trans h0)).2 0, ← (hr.1 h0).2 0]

end Refine.MoulinMajorityFull
