-- Written from one pattern for the six fields.
import NistP.GoSmall.Seam.VecCases
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie

theorem cross_trios521 (h : Pair P521 (forms521 (trios521))) {lanes b k P} (nm : k.name ∈ (forms521 (trios521)).vec.names) (e : vector (forms521 (trios521)) lanes k = some P) (tx : texted params521 (forms521 (trios521)) P) (gd : good params521 (forms521 (trios521)) P k.count) (td : tidy true k)
    (no : ¬ P.rel matches .unit .. | .look ..) : Crosses h lanes (target true b) k P := by
  rcases vector_cases h nm ⟨List.dropLast (forms521 (trios521)).vec.tag, 9, by decide +kernel⟩ e tx gd td no with ⟨l, n, v, f, rfl, hv, ne, rfl⟩ | ⟨l, n, f, rfl, ne, rfl⟩ | ⟨x, n, y, m, t, len, d, f, rfl, hd, sd, ap, same, ne, rfl⟩ | ⟨σ, r, a, n, x, y, o, nm', sp, wv, c, ww, hn, mem, ap, rfl⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := trios521_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact split_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "trioFormat.split") (st := some "trio521") (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 0) (by cases v <;> first | (cases hv; done) | kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := trios521_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact merge_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "dat"⟩) (by kernel_rfl) (name := "trioFormat.merge") (st := some "trio521") (wv := false) (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 1) (by kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := trios521_act _ j hj
    obtain ⟨⟨rfl, w, s⟩, rfl⟩ := one hj
    have : len ∈ [72, 576, 2304, 4608] := by
      replace s : len / 18 ∈ [4, 32, 128, 256] := s
      replace w : len = 18 * (len / 18) := w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s ⊢; omega
    refine .of same fun e => ?_
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact entry_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryTrios521_4") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryTrios521_32") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryTrios521_128") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Varm64.text = (pkg true).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryTrios521_256") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
  · exact absurd ww (by decide)

end NistP.GoSmall.Seam
