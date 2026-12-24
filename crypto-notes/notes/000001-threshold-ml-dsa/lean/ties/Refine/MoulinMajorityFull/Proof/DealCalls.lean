import Refine.MoulinMajorityFull.Proof.DealBase
import Rust.MoulinMajorityFull.Funs.EngineDeal
open Common Moulin MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem place_party {t : MoulinMajority.Task G} {p : ℕ} {j : Party G} (h : partyOfPlace t p = some j) :
    ∃ hp : p < (allParties t).length, (allParties t)[p] = j := by
  unfold partyOfPlace at h
  have hp : p < (allParties t).length := by
    by_contra hn; rw [List.getElem?_eq_none (by simpa [allParties] using hn)] at h; simp at h
  exact ⟨hp, by rw [List.getElem?_eq_getElem (by simpa [allParties] using hp)] at h; simpa [allParties] using h⟩

@[step] theorem link_party_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s)
    (hnp : NewPoints H.l.task) : x.party ⦃ r => r.val = G.point H.l.party ⦄ := by
  obtain ⟨hp, e⟩ := place_party hx.place
  unfold link.Link.party
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  exact spec_mono (quorum_point_spec ok hnp hx.group x.place hp) fun r hr => by rw [hr, e]

omit X in
@[step] theorem deal_width_spec (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {c : quorum.Quorum} (hc : QuorumIs c t) (hs : Small t)
    (d : engine.deal.Deal) : d.width c ⦃ r => r.val = t.width ⦄ := by
  have h1 := olds_length_ge ok ht
  have hd : t.dealers.length = dealersEnd t := by
    rw [dealers_eq, List.length_take]; exact min_eq_left (dealersEnd_le t)
  have hf : t.f < dealersEnd t := by
    cases t <;> simp only [dealersEnd] <;> omega
  unfold engine.deal.Deal.width
  step with quorum_places_spec hc hs .Dealers as ⟨r, h1', h2'⟩
  step as ⟨i, hi⟩
  · simp [placesOf] at h1' h2'; omega
  step as ⟨w, hw⟩
  · simp [placesOf] at h1' h2'; rw [hc.f]; omega
  rw [hw, hi, h1', h2', hc.f, Task.width, hd]; simp [placesOf]

omit X in
@[step] theorem deal_count_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {t : MoulinMajority.Task G} {b : Bool}
    {d : engine.deal.Deal} (hd : DealIs d t b) (hm : m = Moulin.P ∨ m = q) : d.count I ⦃ r => r.val = dealCount t b m ⦄ := by
  have hc := hd.counts
  have hl : d.counts.val.length = 2 := by simpa using congrArg List.length hc
  rcases e : d.counts.val with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, l⟩⟩⟩ <;> simp [e] at hl
  rw [e] at hc
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
  unfold engine.deal.Deal.count
  rw [P_eq]; simp only [bind_tc_ok]
  obtain ⟨mo, emo, hmo⟩ := spec_imp_exists L.modulus
  simp only [emo, bind_tc_ok]
  unfold dealCount
  split
  · rename_i h
    have : m = Moulin.P := by rw [← hmo]; simpa using congrArg UScalar.val h
    step*
    try simp_all
  · rename_i h
    have : m ≠ Moulin.P := fun e => h (by apply UScalar.eq_of_val_eq; rw [hmo, e]; rfl)
    step*
    try simp_all

omit X in
theorem width_pos (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) : 0 < t.width := by
  have h1 := olds_length_ge ok ht
  have hd : t.dealers.length = dealersEnd t := by
    rw [dealers_eq, List.length_take]; exact min_eq_left (dealersEnd_le t)
  have hf : t.f < dealersEnd t := by cases t <;> simp only [dealersEnd] <;> omega
  rw [Task.width, hd]; omega

@[step] theorem deal_dealings_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (ok : G.Ok) {t : MoulinMajority.Task G}
    (ht : t.Ok) {c : quorum.Quorum} (hc : QuorumIs c t) (hs : Small t) {b : Bool} {d : engine.deal.Deal} (hd : DealIs d t b)
    (hm : m = Moulin.P ∨ m = q) :
    d.dealings I c ⦃ r => r.val = Check.ceilDiv (dealCount t b m) t.width ⦄ := by
  have hw0 := width_pos ok ht
  unfold engine.deal.Deal.dealings
  step with deal_count_spec L hd hm as ⟨cnt, hcnt⟩
  step with deal_width_spec ok ht hc hs d as ⟨w, hw⟩
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  have e := groupsN_eq_per cnt.val (w.val - 1)
  rw [show w.val - 1 + 1 = w.val by omega] at e
  split
  · rename_i h0
    have h0' : r.val = 0 := by simpa using congrArg UScalar.val h0
    have hle : a.val ≤ Usize.max := by scalar_tac
    step as ⟨z, hz⟩
    rw [hz, ha, ← hcnt, ← hw, ← e]; simp [groupsN, show w.val - 1 + 1 = w.val by omega, ← hr, h0']
  · rename_i h0
    have h0' : r.val ≠ 0 := fun e' => h0 (by apply UScalar.eq_of_val_eq; simpa using e')
    have hc0 : 0 < cnt.val := by
      by_contra hn; have e0 : cnt.val = 0 := by omega
      rw [e0, Nat.zero_mod] at hr; exact h0' hr
    have hw2 : 2 ≤ w.val := by
      by_contra hn; have e1 : w.val = 1 := by omega
      rw [e1, Nat.mod_one] at hr; exact h0' hr
    have hlt : a.val < cnt.val := by rw [ha]; exact Nat.div_lt_self hc0 (by omega)
    have hcm : cnt.val ≤ Usize.max := by scalar_tac
    simp only [bind_tc_ok]
    step as ⟨z, hz⟩
    rw [hz, ha, ← hcnt, ← hw, ← e]; simp [groupsN, show w.val - 1 + 1 = w.val by omega, ← hr, h0']

@[step] theorem deal_field_spec (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {c : quorum.Quorum} (hc : QuorumIs c t) (hs : Small t)
    {b : Bool} {d : engine.deal.Deal} (hd : DealIs d t b) (n : ℕ) (kept : Bool) :
    d.field c ⦃ f => FieldIs t n kept f (.deal b) ⦄ := by
  unfold engine.deal.Deal.field
  step with deal_dealings_spec fpLaws ok ht hc hs hd (Or.inl rfl) as ⟨i, hi⟩
  step with vector_values_spec i as ⟨v, hv⟩
  step with deal_dealings_spec fqLaws ok ht hc hs hd (Or.inr rfl) as ⟨i1, hi1⟩
  step with vector_values_q_spec i1 as ⟨v1, hv1⟩
  step as ⟨y, ey⟩
  step with field_of_spec wire.Route.Dealt (alloc.slice.Slice.into_vec y) as ⟨f0, k0, n0, fl0, en0, oe0, fr0, to0⟩
  step with field_between_spec f0 Side.Dealers d.«to» as ⟨f, ef⟩
  have evs : (alloc.slice.Slice.into_vec y).val = [v, v1] := by rw [ey]; rfl
  have ep : dealCount t b Moulin.P = (t.plan.count t b).1 := by simp [dealCount]
  have eq' : dealCount t b q = (t.plan.count t b).2 := by
    have : q ≠ Moulin.P := by norm_num [q, Moulin.P]
    simp [dealCount, this]
  subst ef
  refine ⟨by simp [sideParties, Field.senders], fun hn => ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    simp only [hd.side, hn, if_true]
    cases b <;> simp
  · refine ⟨by simp [k0, routeKind], ?_, by simp [en0, oe0], by simp [hd.side]⟩
    simp only [VecsAre, en0, evs, dealForm]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [hi, ep] at hv; exact hv
    · rw [hi1, eq'] at hv1; exact hv1
end Refine.MoulinMajorityFull
