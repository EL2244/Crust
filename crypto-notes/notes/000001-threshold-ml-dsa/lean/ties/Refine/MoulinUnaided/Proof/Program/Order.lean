import Refine.MoulinUnaided.Proof.Program.OrderKeys
import MoulinUnaided.Proof.Names.RunView
import MoulinUnaided.Proof.Placing.RunCount
/-! # The model's order of the labels is that of the code's loops -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Box Ord

variable {V : View}
/-- A label lies in round n just if the run shows it in that round. -/
theorem mem_round (hk : V.k.Valid) {n : ℕ} (_hn : 4 ≤ n) (x : Lab) : x ∈ round V n ↔ V.Shows x ∧ x.round V.k = n := by
  unfold round
  split <;> rename_i e
  · exact ⟨batch_shows e (e ▸ hk), fun ⟨h, f⟩ => by rw [← f, e]; exact batch_lists e (e ▸ hk) h⟩
  · exact ⟨keygen_shows e, fun ⟨h, f⟩ => by rw [← f, e]; exact keygen_lists e h⟩
  · exact ⟨reshare_shows e, fun ⟨h, f⟩ => by rw [← f, e]; exact reshare_lists e h⟩
/-- Places rise along a round. -/
theorem round_rising (hk : V.k.Valid) (n : ℕ) :
    (round V n).Pairwise fun x y => x.place (placing V.k) V.k < y.place (placing V.k) V.k := by
  unfold round
  split <;> rename_i e <;> rw [e]
  · exact batch_rising (e ▸ hk) V n
  · exact keygen_rising n
  · exact reshare_rising n
theorem round_nodup (hk : V.k.Valid) (n : ℕ) : (round V n).Nodup :=
  (round_rising hk n).imp fun {a b} h (e : a = b) => by subst e; exact lt_irrefl _ h
theorem order_eq (hk : V.k.Valid) {n : ℕ} (hn : 4 ≤ n) : V.order (placing V.k) n = round V n := by
  have rise := round_rising hk n
  have perm : (V.order (placing V.k) n).Perm (round V n) :=
    (List.perm_ext_iff_of_nodup MoulinUnaided.Proof.Names.nodup_order (round_nodup hk n)).2 fun x => by rw [MoulinUnaided.Proof.Names.mem_order, mem_round hk hn]
  refine List.Perm.eq_of_pairwise (le := fun x y => x.place (placing V.k) V.k ≤ y.place (placing V.k) V.k) (fun a b ha hb h h' => ?_) ?_
    (rise.imp le_of_lt) perm
  · by_contra ne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (perm.subset ha)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rcases lt_trichotomy i j with l | rfl | l
    · exact absurd (List.pairwise_iff_getElem.1 rise i j hi hj l) (not_lt.2 h')
    · exact ne rfl
    · exact absurd (List.pairwise_iff_getElem.1 rise j i hj hi l) (not_lt.2 h)
  · refine (List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _).imp of_decide_eq_true
    · exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))
    · simpa using le_total _ _
theorem plan_nodup (hk : V.k.Valid) : (plan V).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun n _ => round_nodup hk n, (List.nodup_range' (step := 1)).imp_of_mem fun ha hb ne x hx hy => ?_⟩
  rw [mem_round hk (List.mem_range'_1.1 ha).1] at hx
  rw [mem_round hk (List.mem_range'_1.1 hb).1] at hy
  exact ne (hx.2.symm.trans hy.2)
theorem mem_plan (hk : V.k.Valid) (x : Lab) : x ∈ plan V ↔ V.Shows x := by
  simp only [plan, before, List.mem_flatMap, List.mem_range'_1]
  refine ⟨fun ⟨n, hn, h⟩ => ((mem_round hk hn.1 x).1 h).1, fun h => ?_⟩
  have := MoulinUnaided.Proof.Names.flight_le h
  exact ⟨_, ⟨this.1, by omega⟩, (mem_round hk this.1 x).2 ⟨h, rfl⟩⟩
theorem plan_length (hk : V.k.Valid) : (plan V).length ≤ 2097152 :=
  (plan_nodup hk).length_le_card.trans (by rw [MoulinUnaided.Proof.Names.card_lab]; decide)
end Refine.MoulinUnaided.Prog
