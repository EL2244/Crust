import ByRun.Join
import SpongeJoin.JSim
/-! What depends on ML-KEM or on the pad in ByRun/Join, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]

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
end Threshold.Moulin.Ora
