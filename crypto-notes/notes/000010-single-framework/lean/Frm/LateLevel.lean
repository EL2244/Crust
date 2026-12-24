import Frm.CmaLevel
import Frm.QuoLss
namespace Frm.Late
open Classical Frm.Ev
variable {Pt In : Type} {Cs all : List Pt} {T t : Nat} {Z : Par Pt} {l : List (Appr Pt In)} {m : In}

theorem quorumPol_ok (hq : Z.quo = Quo.atLeast t) (ht : t ≤ T) (hf : Cs.length < t) (hn : all.Nodup) (ha : ∀ i, i ∈ all)
    (hT : T ≤ all.length) (V : List Pt) : (quorumPol (thr Cs T) Z).ok V ↔ (thr Cs t).ok V := by
  refine ⟨fun h => h.elim (fun k => ⟨k.1, Nat.le_trans ht k.2⟩) fun ⟨_, _, q, _⟩ => by rw [hq] at q; exact ⟨q.1, q.2.2⟩,
    fun h => .inr ⟨all, ⟨hn, hT⟩, by rw [hq]; exact ⟨h.1, fun i _ => ha i, h.2⟩, fun i _ => ha i, ?_⟩⟩
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := V.filter (· ∉ Cs)) (by have := honest_count h; omega)
  exact ⟨i, (List.mem_filter.1 hi).1, thr_hon.2 (of_decide_eq_true (List.mem_filter.1 hi).2)⟩
/-- **The policy under quorums is the threshold policy for the size of a quorum.** With quorums of t ≤ T members, fewer than t corrupt
parties and at least T parties, an input is accepted as for sets of t. With approvals for all sets, this is t − |Cs| honest
signers on one-time slots. -/
theorem quorum_level (hq : Z.quo = Quo.atLeast t) (ht : t ≤ T) (hf : Cs.length < t) (hC : Cs.Nodup) (hn : all.Nodup) (ha : ∀ i, i ∈ all)
    (hT : T ≤ all.length) : (∀ once, (quorumPol (thr Cs T) Z).Signed once l m ↔ (thr Cs t).Signed once l m) ∧
      (Free l → ((quorumPol (thr Cs T) Z).Signed true l m ↔ tf1 Cs t l m)) :=
  have h : ∀ once, (quorumPol (thr Cs T) Z).Signed once l m ↔ (thr Cs t).Signed once l m := fun _ =>
    exists_congr fun V => and_congr (quorumPol_ok hq ht hf hn ha hT V) .rfl
  ⟨h, fun f => (h true).trans (level1 f hC)⟩

end Frm.Late
