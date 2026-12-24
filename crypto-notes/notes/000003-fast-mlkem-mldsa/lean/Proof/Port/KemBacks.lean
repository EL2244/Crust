import Proof.Port.KemTop
import Proof.Port.KemGives
import Proof.Port.Hand.Kem
/-! # The routines that the top level of ML-KEM calls -/
namespace PQ.Kem.Portable
open PQ.Top NistP.Edge Port

theorem done (js : ∀ e ∈ jobList, Does e.1 (jobs T e.2.2 e.2.1)) (ss : ∀ e ∈ selectList, Does e.1 (select T e.2.1 e.2.2)) : Done := by
  intro e he
  have x := List.all_eq_true.1 (by decide +kernel : build.calls.all (isExported ·.1) = true) e he
  have c : ∀ n ∈ Keccak.counts, 1 ≤ n ∧ n ≤ 12 := by decide
  simp only [build, samples, arithmetic, ones, List.mem_append, List.mem_map] at he
  rcases he with ((⟨n, hn, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
  · exact (Made.hand x (Hand.kem_sample (.refl _) (by simp at hn; omega))).makes
  · exact (Made.of kem_in x (.of (js y hy _ _))).makes
  · exact (Made.of kem_in x (.of (ss y hy _ _))).makes
  · exact Single.makes ⟨c n hn, .inl ⟨rfl, rfl⟩⟩
  · exact Single.makes ⟨c n hn, .inr ⟨rfl, rfl⟩⟩

theorem proved (h : Done) (k : Hashing) (top : All) : Proved Port.library fun _ : Perm => api (keys build.L) "portable" := by
  refine Port.proved k ?_ (Build.blind fun s hs n hn => (top s hs n hn h).hides)
  rintro X Λ c _ _ ⟨s, hs, e, he, rfl, rfl⟩
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem he
  have := (top s hs n (List.mem_range.2 lt) h).steady k c
  match n, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact this

end PQ.Kem.Portable
