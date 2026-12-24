import Refine.MoulinMajorityFull.Proof.DealCalls
import Refine.MoulinMajorityFull.Proof.QuorumWeight
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def sentOf (t : MoulinMajority.Task G) (b : Bool) (p a e : ℕ) : List ℕ :=
  (List.range' a (e - a)).filter fun j => decide (p < dealersEnd t ∧ inSide t (dealSide t b) j ∧ p ≠ j ∧
    j ∉ seededOf t (dealSide t b) p)

omit X in
theorem rows_loop0_spec (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {c : quorum.Quorum} (hc : QuorumIs c t) (hs : Small t)
    {b : Bool} {d : engine.deal.Deal} (hd : DealIs d t b) (x : link.Link) (hp : x.place.val < (allParties t).length)
    (a e : Usize) (hae : a.val ≤ e.val) (s0 : alloc.vec.Vec Usize) (h0 : s0.val = []) :
    engine.deal.Deal.rows_loop0 d x ⟨a, e⟩ c s0 ⦃ r => r.val.map (·.val) = sentOf t b x.place.val a.val e.val ⦄ := by
  have hside : d.«to» = dealSide t b := hd.side
  unfold engine.deal.Deal.rows_loop0
  refine span_loop _ (fun k (st : alloc.vec.Vec Usize) => a.val ≤ k ∧ st.val.map (·.val) = sentOf t b x.place.val a.val k
    ∧ st.val.length ≤ k - a.val) _ _ _ _ hae ⟨le_refl _, by simp [h0, sentOf], by simp [h0]⟩ ?_ ?_
  · intro j it it' st hj en I0
    obtain ⟨I1, I2, I3⟩ := I0
    simp only [engine.deal.Deal.rows_loop0.body, en, bind_tc_ok]
    rw [hside]
    step with quorum_deals_spec ok ht hc hs b x.place j hp as ⟨v, hv⟩
    have erange : List.range' a.val (j.val + 1 - a.val) = List.range' a.val (j.val - a.val) ++ [j.val] := by
      rw [show j.val + 1 - a.val = (j.val - a.val) + 1 by omega, List.range'_1_concat]; congr 2; omega
    split
    · rename_i hb
      step as ⟨st', est⟩
      refine ⟨_, rfl, by omega, ?_, by rw [est]; simp; omega⟩
      rw [est, List.map_append, I2]
      unfold sentOf
      rw [erange, List.filter_append]
      have hP : x.place.val < dealersEnd t ∧ inSide t (dealSide t b) j.val ∧ x.place.val ≠ j.val ∧
          j.val ∉ seededOf t (dealSide t b) x.place.val := by rw [hv] at hb; simpa using hb
      simp [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
    · rename_i hb
      refine ⟨_, rfl, by omega, ?_, by omega⟩
      rw [I2]; unfold sentOf
      rw [erange, List.filter_append]
      have : ¬ (x.place.val < dealersEnd t ∧ inSide t (dealSide t b) j.val ∧ x.place.val ≠ j.val ∧
          j.val ∉ seededOf t (dealSide t b) x.place.val) := by
        intro h; exact hb (by rw [hv]; simp [h])
      simp [this]
  · intro it it' st en I0
    simp only [engine.deal.Deal.rows_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1⟩

omit X in
theorem rows_loop1_spec (ok : G.Ok) {t : MoulinMajority.Task G} {c : quorum.Quorum} (hc : QuorumIs c t) (hnp : NewPoints t)
    (x : link.Link) (count : Usize) (seeded : alloc.vec.Vec Usize) (hsd : ∀ y ∈ seeded.val, y.val < (allParties t).length)
    (hcount : count.val * seeded.val.length ≤ Usize.max) (n : Usize) (hn : n.val = seeded.val.length)
    (p0 : alloc.vec.Vec (Array Usize 2#usize)) (s0 : alloc.vec.Vec Usize) (n0 : alloc.vec.Vec U8)
    (hp0 : p0.val = []) (hs0 : s0.val = []) (hn0 : n0.val = []) :
    engine.deal.Deal.rows_loop1 x ⟨0#usize, n⟩ c count seeded p0 s0 n0 ⦃ r =>
      r.1.val.map (fun a => a.val.map (·.val)) = seeded.val.map (fun j => [x.place.val, j.val]) ∧
      r.2.1.val.map (·.val) = (List.range seeded.val.length).map (count.val * ·) ∧
      r.2.2.val.map (·.val) = seeded.val.map (fun j => pointAt t j.val) ⦄ := by
  unfold engine.deal.Deal.rows_loop1
  refine span_loop _ (fun k (st : alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize × alloc.vec.Vec U8) =>
      st.1.val.map (fun a => a.val.map (·.val)) = (seeded.val.take k).map (fun j => [x.place.val, j.val]) ∧
      st.2.1.val.map (·.val) = (List.range k).map (count.val * ·) ∧
      st.2.2.val.map (·.val) = (seeded.val.take k).map (fun j => pointAt t j.val)) _ _ _ _ (by simp)
    ⟨by simp [hp0], by simp [hs0], by simp [hn0]⟩ ?_ ?_
  · intro k it it' st hk en I0
    obtain ⟨pa, sa, na⟩ := st
    obtain ⟨I1, I2, I3⟩ := I0
    simp only [engine.deal.Deal.rows_loop1.body, en, bind_tc_ok]
    have hk' : k.val < seeded.val.length := by omega
    have hpl : pa.val.length = k.val := by simpa using congrArg List.length I1 |>.trans (by simp; omega)
    have hsl : sa.val.length = k.val := by simpa using congrArg List.length I2
    have hnl : na.val.length = k.val := by simpa using congrArg List.length I3 |>.trans (by simp; omega)
    have hmax : seeded.val.length ≤ Usize.max := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨pa', epa⟩
    step as ⟨i1, hi1⟩
    · have : count.val * k.val ≤ count.val * seeded.val.length := Nat.mul_le_mul_left _ (by omega)
      omega
    step as ⟨sa', esa⟩
    step as ⟨j2, hj2⟩
    have hjm : j ∈ seeded.val := by rw [hj]; exact List.getElem_mem _
    step with quorum_point_spec ok hnp hc j2 (by rw [hj2, ← hj]; exact hsd _ hjm) as ⟨pt, hpt⟩
    step as ⟨na', ena⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [epa, List.map_append, I1, List.take_add_one, List.getElem?_eq_getElem hk', ← hj]; simp [Array.make]
    · rw [esa, List.map_append, I2, List.range_succ, List.map_append]; simp [hi1]
    · have hjj : j2 = j := by rw [hj2, hj]
      subst hjj
      have hpt' : pt.val = pointAt t j2.val := by rw [hpt, pointAt_eq (by rw [hj2]; exact hsd _ (List.getElem_mem _))]
      rw [ena, List.map_append, I3, List.take_add_one, List.getElem?_eq_getElem hk', ← hj]
      simp [hpt']
  · intro it it' st en I0
    simp only [engine.deal.Deal.rows_loop1.body, en, bind_tc_ok]
    have e : seeded.val.take n.val = seeded.val := List.take_of_length_le (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [I0.1, e]
    · rw [I0.2.1, hn]
    · rw [I0.2.2, e]

omit X in
theorem rows_loop2_spec (ok : G.Ok) {t : MoulinMajority.Task G} {c : quorum.Quorum} (hc : QuorumIs c t) (hnp : NewPoints t)
    (sent : alloc.vec.Vec Usize) (hsd : ∀ y ∈ sent.val, y.val < (allParties t).length) (n : Usize)
    (hn : n.val = sent.val.length) (seats : alloc.vec.Vec U8) (hroom : seats.val.length + sent.val.length ≤ Usize.max) :
    engine.deal.Deal.rows_loop2 ⟨0#usize, n⟩ c sent seats ⦃ r =>
      r.val.map (·.val) = seats.val.map (·.val) ++ sent.val.map (fun j => pointAt t j.val) ⦄ := by
  unfold engine.deal.Deal.rows_loop2
  refine span_loop _ (fun k (st : alloc.vec.Vec U8) =>
      st.val.map (·.val) = seats.val.map (·.val) ++ (sent.val.take k).map (fun j => pointAt t j.val)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro k it it' st hk en I0
    simp only [engine.deal.Deal.rows_loop2.body, en, bind_tc_ok]
    have hk' : k.val < sent.val.length := by omega
    have hstl : st.val.length = seats.val.length + k.val := by
      have := congrArg List.length I0; simp at this; rw [this]; simp; omega
    step as ⟨j, hj⟩
    step with quorum_point_spec ok hnp hc j (by rw [hj]; exact hsd _ (List.getElem_mem _)) as ⟨pt, hpt⟩
    step as ⟨st', est⟩
    refine ⟨_, rfl, ?_⟩
    have hpt' : pt.val = pointAt t j.val := by rw [hpt, pointAt_eq (by rw [hj]; exact hsd _ (List.getElem_mem _))]
    rw [est, List.map_append, I0, List.take_add_one, List.getElem?_eq_getElem hk', ← hj]
    simp [hpt']
  · intro it it' st en I0
    simp only [engine.deal.Deal.rows_loop2.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I0, List.take_of_length_le (by omega)]

omit X in
theorem rows_loop3_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (nodes : alloc.vec.Vec F) (hno : Goods L nodes.val) (seats : alloc.vec.Vec F) (hse : Goods L seats.val) (n : Usize)
    (hn : n.val = seats.val.length) (w0 : alloc.vec.Vec (alloc.vec.Vec F)) (hw0 : w0.val = []) :
    engine.deal.Deal.rows_loop3 I ⟨0#usize, n⟩ nodes seats w0 ⦃ r =>
      r.val.map (fun w => w.val.map L.val) = seats.val.map (fun e => lagrL (nodes.val.map L.val) (L.val e)) ∧
      ∀ w ∈ r.val, Goods L w.val ⦄ := by
  unfold engine.deal.Deal.rows_loop3
  refine span_loop _ (fun k (st : alloc.vec.Vec (alloc.vec.Vec F)) =>
      st.val.map (fun w => w.val.map L.val) = (seats.val.take k).map (fun e => lagrL (nodes.val.map L.val) (L.val e)) ∧
      ∀ w ∈ st.val, Goods L w.val) _ _ _ _ (by simp) ⟨by simp [hw0], by simp [hw0]⟩ ?_ ?_
  · intro k it it' st hk en I0
    simp only [engine.deal.Deal.rows_loop3.body, en, bind_tc_ok]
    have hk' : k.val < seats.val.length := by omega
    have hstl : st.val.length = k.val := by
      have := congrArg List.length I0.1; simp at this; rw [this]; omega
    step as ⟨e, he⟩
    have hde : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref]
    step with points_lagrange_spec L (alloc.vec.Vec.deref nodes) (by rw [hde]; exact hno) e
      (by rw [he]; exact hse _ (List.getElem_mem _)) as ⟨v, hv, ev⟩
    step as ⟨st', est⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [est, List.map_append, I0.1, List.take_add_one, List.getElem?_eq_getElem hk', ← he]
      simp [ev, hde]
    · intro w hw; rw [est, List.mem_append] at hw
      rcases hw with hw | hw
      · exact I0.2 w hw
      · simp at hw; exact hw ▸ hv
  · intro it it' st en I0
    simp only [engine.deal.Deal.rows_loop3.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, I0.2⟩
    rw [I0.1, List.take_of_length_le (by omega)]

omit X in
theorem rows_loop4_spec (x : link.Link) (count : Usize) (sent : alloc.vec.Vec Usize)
    (hcount : count.val * (sent.val.length + 1) ≤ Usize.max) (n : Usize) (hn : n.val = sent.val.length)
    (p0 : alloc.vec.Vec (Array Usize 2#usize)) (s0 : alloc.vec.Vec Usize) (hp0 : p0.val = []) (hs0 : s0.val = []) :
    engine.deal.Deal.rows_loop4 x ⟨0#usize, n⟩ count sent p0 s0 ⦃ r =>
      r.1.val.map (fun a => a.val.map (·.val)) = sent.val.map (fun j => [x.place.val, j.val]) ∧
      r.2.val.map (·.val) = (List.range sent.val.length).map (fun k => count.val * (k + 1)) ⦄ := by
  unfold engine.deal.Deal.rows_loop4
  refine span_loop _ (fun k (st : alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize) =>
      st.1.val.map (fun a => a.val.map (·.val)) = (sent.val.take k).map (fun j => [x.place.val, j.val]) ∧
      st.2.val.map (·.val) = (List.range k).map (fun k => count.val * (k + 1))) _ _ _ _ (by simp)
    ⟨by simp [hp0], by simp [hs0]⟩ ?_ ?_
  · intro k it it' st hk en I0
    obtain ⟨pa, sa⟩ := st
    obtain ⟨I1, I2⟩ := I0
    simp only [engine.deal.Deal.rows_loop4.body, en, bind_tc_ok]
    have hk' : k.val < sent.val.length := by omega
    have hmax : sent.val.length ≤ Usize.max := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨pa', epa⟩
    · have h := congrArg List.length I1; simp at h; omega
    step as ⟨k1, hk1⟩
    have hle : count.val * (k.val + 1) ≤ count.val * (sent.val.length + 1) := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i2, hi2⟩
    step as ⟨sa', esa⟩
    · have h := congrArg List.length I2; simp at h; omega
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [epa, List.map_append, I1, List.take_add_one, List.getElem?_eq_getElem hk', ← hj]; simp [Array.make]
    · rw [esa, List.map_append, I2, List.range_succ, List.map_append]; simp [hi2, hk1]
  · intro it it' st en I0
    simp only [engine.deal.Deal.rows_loop4.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [I0.1, List.take_of_length_le (by omega)]
    · rw [I0.2, hn]
end Refine.MoulinMajorityFull
