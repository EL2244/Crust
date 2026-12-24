import Refine.MoulinMajorityFull.Proof.PackedCheckCameRows
import MoulinMajority.Proof.Packed.Plan
open MoulinMajority.Packed
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result moulin_majority_full Moulin.Proof MoulinMajority Finset

variable {G : Setup} {t : _root_.MoulinMajority.Task G} {d : link.received.Received} {r : Broadcast G} {l : Party G → Vals}

theorem came_coins1 [Rust.Ext] (ht : Ok t) (hn : t.receivers = ∅)
    (h : Check.Came t (.list [(false, 8), (false, 8), (true, 16)]) d r l) : Coins1 d t l := by
  have hL := h.lists (.inl ⟨_, rfl⟩)
  have hA := Check.apart_dealers ht.setup ht.task
  refine ⟨fun _ hj => hL.cut hj, ?_, ?_, ?_⟩
  · exact Check.opens_p ht.setup hn (.inl ⟨_, rfl⟩) hL (.inl rfl) rfl hA List.prefix_rfl [] (by decide)
      (fun _ _ => ⟨_, rfl, by decide⟩) _ rfl
  · exact Check.opens_p ht.setup hn (.inl ⟨_, rfl⟩) hL (.inl rfl) rfl hA List.prefix_rfl [(false, 8)] (by decide)
      (fun _ _ => ⟨_, rfl, by decide⟩) 1#usize rfl
  · exact Check.opens_q_at ht.setup hn (.inl ⟨_, rfl⟩) hL (.inl rfl) rfl hA List.prefix_rfl [(false, 8), (false, 8)]
      (by decide) (fun _ _ => ⟨_, rfl, by decide⟩) 2#usize rfl
theorem came_listed [Rust.Ext] (ht : Ok t) (hn : t.receivers = ∅) (h : Check.Came t (.list [(false, 8)]) d r l) :
    Check.Listed t d l :=
  Check.listed_of ht.setup ht.task hn (h.lists (.inl ⟨_, rfl⟩))
theorem came_summed [Rust.Ext] {len : ℕ} (h : Check.Came t (.sum t.partyList [(false, len)]) d r l) : Check.Summed d len r :=
  h.summed_any
theorem came_gated [Rust.Ext] (ht : Ok t) (hn : t.receivers = ∅) (h : Check.Came t (.echo "gate" t.partyList (holders t true)
    [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]) d r l) : GatedK d t l := by
  have ho : Check.Ours' t (.echo "gate" t.partyList (holders t true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]) :=
    .inr ⟨"gate", _, _, _, rfl⟩
  have hL := h.lists' ho
  have hshortO : t.partyList.length ≤ 129 := (Check.apart_olds ht.setup ht.task).short
  have hKp : holders t true <+: t.partyList := (signers_sort t) ▸ List.take_prefix _ _
  have hshortK : (holders t true).length ≤ 129 := hKp.length_le.trans hshortO
  have hent : ∀ j, Field.entry t j (.echo "gate" t.partyList (holders t true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]) =
      [(false, 16), (false, 8)] ++ if j ∈ holders t true then [(false, 24), (false, 8), (true, 16)] else [] := by
    intro j; simp [Field.entry, ht.packed]
  have hKent : ∀ j ∈ holders t true, Field.entry t j (.echo "gate" t.partyList (holders t true) [(false, 16), (false, 8)]
      [(false, 24), (false, 8), (true, 16)]) = [(false, 16), (false, 8), (false, 24), (false, 8), (true, 16)] := by
    intro j hj; rw [hent, if_pos hj]; rfl
  have hLd : QuorumIs d.quorum.val t := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLd, -⟩ := h
    exact hLd.group
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, hLd⟩
  · have hjK : j ∈ holders t true := by simpa [holders] using hj
    have hjS : j ∈ t.partyList := hKp.subset hjK
    have := hL.cut (j := j) (by simpa [Field.senders] using hjS)
    rw [hKent j hjK] at this
    simpa [Form.span, span] using this
  · have := Check.rows_p_of hn ho hL (.inl rfl) (ls := t.partyList) rfl List.prefix_rfl hshortO [] (n := 16) (by decide) (fun j _ => ?_) 0#usize rfl
    · simpa [Form.span, span] using this
    · refine ⟨(false, 8) :: if j ∈ holders t true then [(false, 24), (false, 8), (true, 16)] else [], by rw [hent]; rfl, ?_⟩
      split_ifs <;> decide
  · have := Check.rows_p_of hn ho hL (.inl rfl) (ls := t.partyList) rfl List.prefix_rfl hshortO [(false, 16)] (n := 8) (by decide) (fun j _ => ?_) 1#usize rfl
    · simpa [Form.span, span] using this
    · refine ⟨if j ∈ holders t true then [(false, 24), (false, 8), (true, 16)] else [], by rw [hent]; rfl, ?_⟩
      split_ifs <;> decide
  · have := Check.rows_p_of hn ho hL (.inr rfl) (ls := holders t true) rfl hKp hshortK [(false, 16), (false, 8)] (n := 24) (by decide)
      (fun j hj => ⟨[(false, 8), (true, 16)], by rw [hKent j hj]; rfl, by decide⟩) 2#usize rfl
    simpa [Form.span, span, holders] using this
  · have := Check.rows_p_of hn ho hL (.inr rfl) (ls := holders t true) rfl hKp hshortK [(false, 16), (false, 8), (false, 24)] (n := 8) (by decide)
      (fun j hj => ⟨[(true, 16)], by rw [hKent j hj]; rfl, by decide⟩) 3#usize rfl
    simpa [Form.span, span, holders] using this
  · have := Check.rows_q_of hn ho hL (.inr rfl) (ls := holders t true) rfl hKp hshortK [(false, 16), (false, 8), (false, 24), (false, 8)]
      (by decide) (fun j hj => ⟨[], by rw [hKent j hj]; rfl, by decide⟩) 4#usize rfl
    simpa [holders] using this
end Refine.MoulinMajorityFull.Packed
