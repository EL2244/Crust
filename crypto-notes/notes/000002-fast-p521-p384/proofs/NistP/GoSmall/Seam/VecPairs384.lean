-- Written from one pattern for the six fields.
import NistP.GoSmall.Seam.VecCases
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie

theorem cross_pairs384 (h : Pair P384 (forms384 (Trace.pairs false))) {lanes b k P} (nm : k.name ∈ (forms384 (Trace.pairs false)).vec.names) (e : vector (forms384 (Trace.pairs false)) lanes k = some P) (tx : texted params384 (forms384 (Trace.pairs false)) P) (gd : good params384 (forms384 (Trace.pairs false)) P k.count) (td : tidy false k)
    (no : ¬ P.rel matches .unit .. | .look ..) : Crosses h lanes (target false b) k P := by
  rcases vector_cases h nm ⟨List.dropLast (forms384 (Trace.pairs false)).vec.tag, 8, by decide +kernel⟩ e tx gd td no with ⟨l, n, v, f, rfl, hv, ne, rfl⟩ | ⟨l, n, f, rfl, ne, rfl⟩ | ⟨x, n, y, m, t, len, d, f, rfl, hd, sd, ap, same, ne, rfl⟩ | ⟨σ, r, a, n, x, y, o, nm', sp, wv, c, ww, hn, mem, ap, rfl⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := pairs384_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact split_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "pairing.split") (st := some "pairs384") (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 0) (by cases v <;> first | (cases hv; done) | kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := pairs384_act _ j hj
    obtain ⟨rfl, rfl⟩ := one hj
    exact merge_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "dat"⟩) (by kernel_rfl) (name := "pairing.merge") (st := some "pairs384") (wv := true) (act.as (by decide +kernel)) (by decide +kernel) rfl
      (.of (n := f + 1) (by kernel_rfl) rfl)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
    have act := pairs384_act _ j hj
    obtain ⟨⟨rfl, w, s⟩, rfl⟩ := one hj
    have : len ∈ [64, 512, 4096, 8192] := by
      replace s : len / 16 ∈ [4, 32, 256, 512] := s
      replace w : len = 16 * (len / 16) := w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s ⊢; omega
    refine .of same fun e => ?_
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPairs384_4") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPairs384_32") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPairs384_256") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
    · exact entry_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := {}) (by kernel_rfl) (name := "entryPairs384_512") (act.as (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (ap (by decide +kernel)) sd rfl
        (.of (n := f + 0) (by cases d <;> first | (cases hd; done) | kernel_rfl) rfl)
  · obtain ⟨w, q, s⟩ := woven_args td sp wv
    obtain ⟨name, args, f, cnt⟩ := k
    dsimp only at nm' q c
    subst nm' q c hn
    have act := pairs384_act (.weave x y o) (wovenSum "384" (8, x, y, o), fun _ => True) (by
      show _ ∈ if _ then _ else _
      rw [if_pos ⟨rfl, mem⟩]; exact .head _)
    rw [s, Nat.add_zero] at ap
    replace mem : (8, x, y, o) ∈ wovenCalls := mem
    simp only [wovenCalls, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceEqDiff, false_and, false_or, true_and] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact weave_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "table"⟩) (by kernel_rfl) (name := "pairs.woven384_0_32_32") (st := some "pairs384") act (by decide +kernel) rfl (by decide +kernel) rfl s ap rfl
        (.of (n := f + 1) (by kernel_rfl) rfl)
    · exact weave_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "table"⟩) (by kernel_rfl) (name := "pairs.woven384_2_34_32") (st := some "pairs384") act (by decide +kernel) rfl (by decide +kernel) rfl s ap rfl
        (.of (n := f + 1) (by kernel_rfl) rfl)
    · exact weave_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "table"⟩) (by kernel_rfl) (name := "pairs.woven384_2_66_64") (st := some "pairs384") act (by decide +kernel) rfl (by decide +kernel) rfl s ap rfl
        (.of (n := f + 1) (by kernel_rfl) rfl)
    · exact weave_by h (show ∃ v c, Vamd64.text = (pkg false).program v c from ⟨_, _, rfl⟩) (p := ⟨[], false, none, "table"⟩) (by kernel_rfl) (name := "pairs.woven384_80_120_32") (st := some "pairs384") act (by decide +kernel) rfl (by decide +kernel) rfl s ap rfl
        (.of (n := f + 1) (by kernel_rfl) rfl)

end NistP.GoSmall.Seam
