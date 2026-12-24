-- Written from one pattern for the six fields.
import NistP.GoSmall.Seam.VecCases
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie

theorem cross_planes384 (h : Pair P384 (forms384 (planes false))) {lanes b k P} (nm : k.name ∈ (forms384 (planes false)).vec.names) (e : vector (forms384 (planes false)) lanes k = some P) (tx : texted params384 (forms384 (planes false)) P) (gd : good params384 (forms384 (planes false)) P k.count) (td : tidy false k)
    (no : ¬ P.rel matches .unit .. | .look ..) : Crosses h lanes (target false b) k P := by
  rcases vector_cases h nm ⟨List.dropLast (forms384 (planes false)).vec.tag, 336, by decide +kernel⟩ e tx gd td no with ⟨l, n, v, f, rfl, hv, ne, rfl⟩ | ⟨l, n, f, rfl, ne, rfl⟩ | ⟨x, n, y, m, t, len, d, f, rfl, hd, sd, ap, same, ne, rfl⟩ | ⟨σ, r, a, n, x, y, o, nm', sp, wv, c, ww, hn, mem, ap, rfl⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := planes384_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact split_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "format.split") (st := some "planes384") (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 0) (by cases v <;> first | (cases hv; done) | kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := planes384_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact merge_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "dat"⟩) (by kernel_rfl) (name := "format.merge") (st := some "planes384") (wv := false) (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 1) (by kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := planes384_act _ j hj
    obtain ⟨⟨rfl, w, s⟩, rfl⟩ := one hj
    have : len ∈ [128, 512, 4096, 8192] := by
      replace s : len / 16 ∈ [8, 32, 256, 512] := s
      replace w : len = 16 * (len / 16) := w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s ⊢; omega
    refine .of same fun e => ?_
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPlanes384_8") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPlanes384_32") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPlanes384_256") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPlanes384_512") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
  · exact absurd ww (by decide)

end NistP.GoSmall.Seam
