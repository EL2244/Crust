import MoulinHelped.Proof.CallLateLast
import MoulinHelped.Proof.CallWalkGather
open Common MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Fast.CallGate
open Classical Finset Shared.Games MoulinHelped.ByteBlame MoulinHelped.Linking.Keep MoulinHelped.Fast.CallWire
variable {G : Setup} {l : Link G} {S : Finset (Party G)} {w said : Party G → Option Bytes} {fits : Party G → Bytes → Prop}
  {opens : Bool} {m : ByteBlame.CoordRuns G}

theorem among_right (b : Road.Batch l.task) (ov : Road.Over l.task S) (h : Road.Heard l.task opens w said m)
    (hs : ∀ j ∈ (helpers l).task.parties \ G.corrupt, (said j = none ∧ j ∈ m.2) ∨ Road.Blames l.task j (said j) S ∨ ∃ d, said j = some d ∧ d.length ≠ 1 ∧ fits j d) :
    let y := ByteBlame.sortMessages (helpers l) w fits (S.sort (· ≤ ·))
    (∀ i ∈ y.blamed, i ∈ S.sort (· ≤ ·) ∧ i ∈ G.corrupt) ∧ (y.silent.Nodup ∧ ∀ i ∈ y.silent, i ∈ S.sort (· ≤ ·) ∧ i ∈ G.corrupt ∪ m.2) ∧
      y.misfit = none := by
  have up {j} (hj : j ∈ (helpers l).task.partyList) : j ∈ l.task.parties := ((helpers_old b).1 (mem_olds.1 hj)).1
  refine ⟨fun j hj => ?_, ⟨(sort_nodup ..).filter _, fun j hj => ?_⟩, rfl⟩
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    obtain ⟨d, hd, u1, u2⟩ := of_decide_eq_true u
    refine ⟨(mem_sort _).2 (ov.1 (up hj)), by_contra fun n => ?_⟩
    rcases (h j (up hj)).1 with u | u | u
    · rw [u.1] at hd; cases hd
    · exact n u
    have hd' : said j = some d := u.symm.trans hd
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n⟩) with v | ⟨i, m1, e⟩ | ⟨d', e, -, v⟩
    · rw [v.1] at hd'; cases hd'
    · have m2 := mem_erase.1 (mem_inter.1 m1).1
      refine List.find?_eq_none.1 u1 i ((List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨m2.1, (mem_sort _).2 m2.2⟩) ?_
      rw [helpers_number b]; simpa using Option.some.inj (hd'.symm.trans e)
    · cases hd'.symm.trans e; exact u2 v
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    have u := of_decide_eq_true u
    refine ⟨(mem_sort _).2 (ov.1 (up hj)), by_contra fun n => ?_⟩
    rw [mem_union, not_or] at n
    rcases (h j (up hj)).1 with v | v | v
    · exact n.2 v.2
    · exact n.1 v
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n.1⟩) with v' | ⟨i, -, e⟩ | ⟨d', e, -⟩
    · exact n.2 v'.2
    all_goals rw [← v, u] at e; cases e
end MoulinHelped.Fast.CallGate
