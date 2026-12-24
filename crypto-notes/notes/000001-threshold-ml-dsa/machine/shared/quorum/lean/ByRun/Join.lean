import Moulin.JSim
import Moulin.RedDef
import Model.SG.Defs
/-! The processes of the game bound the places that have run key generations in the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

theorem Rel.few {U E W Ω Rep w s t b gs fs u} (h : Rel U E W Ω Rep w s t b gs fs u) {g : Nat} (le : w.procs.countP (·.task.e = .keygen) ≤ g) :
    SG.Few g t := fun l n a => by
  have k := List.Nodup.length_le_of_subset (List.Pairwise.map some (fun _ _ c e => c (Option.some.inj e)) n)
    (l₂ := ((w.procs.zip gs).filter (·.1.task.e = .keygen)).map fun y => y.2.bind fun P => (after U (opsOf Ω E) P y.1.calls).rid.map (·, P.i))
    fun y m => by
      obtain ⟨⟨rid, i⟩, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨hd, kg, o⟩ := a _ m'
      obtain ⟨v, m, n1, n2, f⟩ : ∃ v ∈ t.log, (∀ p a, v ≠ .approved p a) ∧ (∀ hd p k, v ≠ .wrote hd p k) ∧ ∀ P c, SInv U P →
          v ∈ logged U (opsOf Ω E) P c → hd = P.hd ∧ (after U (opsOf Ω E) P c).rid = some rid ∧ i = P.i := by
        rcases o with ⟨_, _, o⟩ | o <;> exact ⟨_, o, nofun, nofun, fun P c i x => logged_names c i _ x⟩
      obtain ⟨j, Q, P, hQ, hP, x⟩ := h.log v m n1 n2
      have z := (h.procs j Q hQ).2
      rw [hP] at z
      obtain ⟨_, -, z⟩ := z
      obtain ⟨rfl, e, rfl⟩ := f P _ z.started.inv x
      exact List.mem_map.2 ⟨(Q, some P), List.mem_filter.2 ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.2
        ⟨hQ, hP ▸ st_get_getD (h.size.1 ▸ st_lt_of_get hQ)⟩), decide_eq_true (z.started.kind.1.1 kg)⟩, by simp only [Option.bind_some, e]; rfl⟩
  rw [List.length_map, List.length_map, ← List.countP_eq_length_filter] at k
  rw [← List.map_fst_zip (l₁ := w.procs) (l₂ := gs) (Nat.le_of_eq h.size.1.symm), List.countP_map] at le
  exact Nat.le_trans k le
theorem few_start {g : Nat} : SG.Few (K := K) g {} := fun l _ a => by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x l => obtain ⟨_, -, ⟨_, _, o⟩ | o⟩ := a x List.mem_cons_self <;> cases o
theorem stays_setup {W : Num → Com} {m : Nat} (hW : ∀ d, (W d).Fit) (h : ∀ d, m + (W d).f ≤ (W d).N) : SG.Stays (setupOf W) m := fun d => by
  rw [show setupOf W = setup W hW from dif_pos _]
  have : m + (comAt W d).f ≤ (comAt W d).N := h _
  show m + (2 * (comAt W d).f + 1 - 1) / 2 ≤ (comAt W d).N
  omega
end Threshold.Moulin
