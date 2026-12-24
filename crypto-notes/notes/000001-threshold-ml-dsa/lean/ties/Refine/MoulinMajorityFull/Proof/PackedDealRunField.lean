import Refine.MoulinMajorityFull.Proof.PackedDealForm
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {x : α} {y : β}
    (h : List.Forall₂ R a b) (hxy : R x y) : List.Forall₂ R (a ++ [x]) (b ++ [y]) :=
  List.rel_append h (.cons hxy .nil)

omit X in
theorem pack_field_loop_spec (ht : Ok t) (d : alloc.sync.Arc packed.deal.PackedDeals) (hd : DealsIs d.val t)
    (seats : alloc.vec.Vec U8) (hs : seats.val.map (·.val) = t.partyList.map G.point) (sent priv : alloc.vec.Vec (alloc.vec.Vec wire.Vector))
    (h0 : sent.val = []) (h0' : priv.val = []) (e : Usize) (he : e.val = t.partyList.length) :
    packed.deal.pack_field_loop ⟨0#usize, e⟩ d seats sent priv ⦃ r =>
      List.Forall₂ (fun v j => VecsAre v ((packing t j 2 {}).map (·.1))) r.1.val t.partyList ∧
      List.Forall₂ (fun v j => VecsAre v (Field.pieceAt t j (.packed 2)).1) r.2.val t.partyList ⦄ := by
  unfold packed.deal.pack_field_loop
  have hsl : seats.val.length = t.partyList.length := by have := congrArg List.length hs; simpa using this
  refine span_loop _ (fun k (st : alloc.vec.Vec (alloc.vec.Vec wire.Vector) × alloc.vec.Vec (alloc.vec.Vec wire.Vector)) =>
      k ≤ t.partyList.length ∧
      List.Forall₂ (fun v j => VecsAre v ((packing t j 2 {}).map (·.1))) st.1.val (t.partyList.take k) ∧
      List.Forall₂ (fun v j => VecsAre v (Field.pieceAt t j (.packed 2)).1) st.2.val (t.partyList.take k)) _ _ _ _ (by simp)
    ⟨by simp, by simp [h0], by simp [h0']⟩ ?_ ?_
  · rintro i it it' ⟨se, pr⟩ hi en ⟨I0, I1, I2⟩
    simp only [packed.deal.pack_field_loop.body, en, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    have hil : i.val < t.partyList.length := by rw [← he]; exact hi
    have hjo : t.partyList[i.val] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hil)
    have hil' : i.val < seats.length := by simp only [alloc.vec.Vec.length]; omega
    step as ⟨s1, hs1⟩
    have hs1v : s1.val = G.point t.partyList[i.val] := by
      have e2 := congrArg (·[i.val]?) hs
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < seats.val.length by omega),
        List.getElem?_eq_getElem hil, Option.map_some, Option.some.injEq] at e2
      rw [hs1]; exact e2
    step with entries_form_spec ht hd hjo s1 hs1v as ⟨v, hv⟩
    have hb := (bounds ht).2.2.1
    have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
    have hsel : se.length < Usize.max := by
      have := I1.length_eq; simp only [List.length_take] at this
      simp only [alloc.vec.Vec.length]; have := pkUsizeBig; omega
    have hprl : pr.length < Usize.max := by
      have := I2.length_eq; simp only [List.length_take] at this
      simp only [alloc.vec.Vec.length]; have := pkUsizeBig; omega
    step as ⟨se', hse'⟩
    step as ⟨s2, hs2⟩
    have hs2v : s2.val = G.point t.partyList[i.val] := by rw [hs2, ← hs1]; exact hs1v
    step with sums_form_spec ht hd hjo s2 hs2v as ⟨w, hw⟩
    step as ⟨pr', hpr'⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [hse', List.take_succ_eq_append_getElem hil]; exact forall₂_snoc I1 hv
    · rw [hpr', List.take_succ_eq_append_getElem hil]; exact forall₂_snoc I2 hw
  · rintro it it' ⟨se, pr⟩ en ⟨I0, I1, I2⟩
    simp only [packed.deal.pack_field_loop.body, en, bind_tc_ok]
    rw [he, List.take_length] at I1 I2
    exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩

theorem pack_field_core (ht : Ok t) {c : quorum.Quorum} (hc : QuorumIs c t) {d : alloc.sync.Arc packed.deal.PackedDeals}
    (hd : DealsIs d.val t) :
    packed.deal.pack_field c d ⦃ f => FieldIs t 1 false f (.packed 2) ∧ f.packing.val.deals = some d ∧ f.entry.val = [] ∧
      f.other_entry.val = [] ⦄ := by
  have hnew : t.receivers = ∅ := Task.new_packed ht.packed
  have hnp : NewPoints t := fun k hk => by simp [Task.receiverList, hnew] at hk
  have hb := bounds ht
  have hsm : Small t := by
    unfold Small; have := hb.2.2.1; have := seat_counts ht
    simp only [Task.receiverList, hnew, Finset.sort_empty, List.append_nil, Task.partyList, Finset.length_sort]; scalar_tac
  unfold packed.deal.pack_field
  step with quorum_points_spec ht.setup hnp hc hsm .Old as ⟨seats, hseats⟩
  have hs : seats.val.map (·.val) = t.partyList.map G.point := by simpa [Rust.nats, sideParties] using hseats
  have hsl : seats.val.length = t.partyList.length := by have := congrArg List.length hs; simpa using this
  step with pack_field_loop_spec ht d hd seats hs (alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) (alloc.vec.Vec.len seats))
    (alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) (alloc.vec.Vec.len seats)) (by simp only [Code.with_capacity_val]) (by simp only [Code.with_capacity_val])
    (alloc.vec.Vec.len seats) (by simp [hsl]) as ⟨sent1, priv1, h1, h2⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]
  unfold packed.routes.Packing.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step with field_pack_spec as ⟨f, f1, f2, f3, f4, f5, f6, f7⟩
  refine ⟨⟨?_, fun _ => ⟨by rw [f2]; simp, by rw [f3]; simp⟩, by rw [f1]; rfl, rfl, f3, ?_, ht.packed⟩, by rw [f4], f5, f6⟩
  · rw [f2]; rfl
  · rw [f4]
    refine ⟨h1, ?_, .nil⟩
    refine List.Forall₂.imp (fun v j hv => ⟨?_, ?_⟩) h2
    · exact FormsAre.shaped ⟨[v.val], (by simp), .cons ⟨v.val, [], (by simp), hv, .inl ⟨rfl, rfl⟩⟩ .nil⟩
    · have := hv.length_eq; rw [this, pieceAt_two]; simp
end Refine.MoulinMajorityFull.Packed
