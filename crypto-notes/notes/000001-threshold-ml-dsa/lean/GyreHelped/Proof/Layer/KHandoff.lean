import GyreHelped.Proof.Layer.Lists
/-! # Lists of independent draws: lengths, congruence and replaced places -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

section ListLemmas
variable {α β : Type}

theorem mem_mapM_length (f : α → PMF β) (l : List α) : ∀ ds ∈ (l.mapM f).support, ds.length = l.length := by
  induction l with
  | nil => intro ds hds; rw [mapM_nil', PMF.support_pure] at hds; rw [hds]; rfl
  | cons a l ih =>
    intro ds hds
    rw [mapM_cons', PMF.mem_support_bind_iff] at hds
    obtain ⟨b, -, hb⟩ := hds
    rw [PMF.mem_support_map_iff] at hb
    obtain ⟨ys, hys, rfl⟩ := hb
    simp [ih ys hys]

theorem mapM_congr' {f g : α → PMF β} {l : List α} (h : ∀ p ∈ l, f p = g p) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mapM_cons', mapM_cons', h a List.mem_cons_self, ih fun p hp => h p (List.mem_cons_of_mem _ hp)]

theorem zipIdx_set (l : List α) (n : ℕ) (x : α) (k : ℕ) : (l.set n x).zipIdx k = (l.zipIdx k).set n (x, k + n) := by
  induction l generalizing n k with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp [List.zipIdx_cons]
    | succ n =>
      simp only [List.set_cons_succ, List.zipIdx_cons, ih]
      rw [show k + 1 + n = k + (n + 1) from by omega]

end ListLemmas

end GyreHelped.Layer
