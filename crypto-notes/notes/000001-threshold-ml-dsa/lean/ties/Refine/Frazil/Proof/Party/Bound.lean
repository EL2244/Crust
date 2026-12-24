import Refine.Frazil.Proof.Party
import Refine.Frazil.Proof.Party.Hedged
/-! # Respond, and the signers of a batch -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical

/-- A List that passes reads batches that serve its signers. -/
theorem start_serves {m : Memory} {aes s A b w i x} (e : m.start aes s A b w i = .ok x) : ∀ o ∈ x.2.lists.getLast?,
    m.store.Serve (o.coin :: o.positions.flatMap fun z => [z.1, z.2]) o.signers := by
  unfold Memory.start at e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨l, e2, e⟩ := then_ok.1 e
  obtain ⟨_, e3, e⟩ := then_ok.1 e
  obtain ⟨h, -, e⟩ := then_ok.1 e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨⟨n, -, -, hn⟩, -⟩ := names_ok e2
  cases e
  intro o ho
  obtain rfl := Option.some.inj ((List.getLast?_concat ..).symm.trans ho)
  refine fun y hy => need_ok.1 e3 y ?_
  rcases List.mem_cons.1 hy with rfl | hy
  · show l[0]! ∈ l
    rw [getElem!_pos l _ (by omega)]; exact List.getElem_mem _
  · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    rcases List.mem_pair.1 hy with rfl | rfl
    exacts [(pairs_mem hn z hz).1, (pairs_mem hn z hz).2]

/-- A List that passes has a signer. -/
theorem start_some {m : Memory} {aes s A b w i x} (e : m.start aes s A b w i = .ok x) : 0 < s.share.group.profile.t.val := by
  unfold Memory.start at e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨_, e1, -⟩ := then_ok.1 e
  obtain ⟨⟨len, -, bit, -⟩, -⟩ := need_ok.1 e1
  have lt : number (b.take 4) < 2 ^ 32 := (number_lt _).trans_le (Nat.pow_le_pow_right (by omega) (List.length_take_le ..))
  have : s.share.me.val < 32 := by_contra fun c => by
    rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at bit; cases bit
  exact len ▸ List.length_pos_of_mem (Proof.mem_rising.2 ⟨this, bit⟩)

theorem bound_holds : Bound := by
  intro aes s m b p x h
  refine ⟨⟨(rest_step h b).1.follows, (rest_step h b).2⟩, fun y e => ?_, fun ten i hi => ?_, fun A w i y e o ho =>
    ⟨start_serves e o ho, fun n z hz g hg => (start_serves e o ho z hz g hg).resolve_left fun c => ?_⟩⟩
  · obtain ⟨-, _, c⟩ | ⟨i, hi, o, ho, ⟨_, c⟩ | ⟨c1, c2, c3, c⟩⟩ := rest_cases (m := m) s b <;> rw [show x = _ from c] at e ⊢
    · cases e
    · cases e
    refine ⟨i, hi, o, ho, c1, c2, c3, ?_, fun ap z hz => by
      simpa only [Nat.lt_add_one_iff] using ((spends_holds aes s m h ap).1 i (byteAt b 10 + 1) o ho z hz).1⟩
    have f := (h.lists.2 o (List.mem_of_getElem? ho)).rests.2
    obtain ⟨a, ha, -⟩ := c3
    have lt : byteAt b 10 < o.rests.length := by rw [f, if_pos c1]; exact (List.getElem?_eq_some_iff.1 ha).1
    cases e
    rw [List.getElem?_eq_getElem lt]; rfl
  · have lt := (List.findIdx?_eq_some_iff_getElem.1 hi).1
    obtain ⟨c, -⟩ | ⟨k, hk, o, ho, ⟨_, c⟩ | ⟨-, -, -, c⟩⟩ := rest_cases (m := m) s b
    · exact absurd (c.resolve_left (by omega) i hi) (by simp [lt])
    all_goals
      obtain rfl : i = k := Option.some.inj (hi.symm.trans hk)
      rw [show x = _ from c, Memory.close, show m.lists[i]? = some o from ho]
      rfl
  · have q := (if_pos n).mp (h.store.2 g (held_prefix hg).2).signers
    have := q.2
    rw [c] at this
    exact (start_some e).ne (by simpa [members] using this)

end Refine.Frazil.Holder
