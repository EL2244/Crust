import Refine.MoulinMajorityFull.Proof.PointsSpecDivide
import Refine.MoulinMajorityFull.Proof.PointsSpecOpen
import Refine.MoulinMajorityFull.Proof.PointsSpecSymbols
import Refine.MoulinMajorityFull.Proof.WireFieldDeal
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {cr : quorum.Quorum} {t : MoulinMajority.Task G}

theorem repeated_loop_spec (e : Slice wire.Vector) (times : Usize) (form : alloc.vec.Vec wire.Vector) (i : Usize)
    (hi : i.val ≤ times.val) (room : form.val.length + (times.val - i.val) * e.val.length ≤ Usize.max) :
    wire.repeated_loop e times form i ⦃ r => r.val = form.val ++ (List.replicate (times.val - i.val) e.val).flatten ⦄ := by
  unfold wire.repeated_loop
  refine loop.spec_decr_nat (fun x => times.val - x.2.val) (fun x => i.val ≤ x.2.val ∧ x.2.val ≤ times.val ∧
    x.1.val ++ (List.replicate (times.val - x.2.val) e.val).flatten = form.val ++ (List.replicate (times.val - i.val) e.val).flatten ∧
    x.1.val.length + (times.val - x.2.val) * e.val.length ≤ Usize.max) _ _ _ ?_ ⟨le_rfl, hi, rfl, room⟩
  rintro ⟨f, k⟩ ⟨a1, a2, a3, a4⟩
  unfold wire.repeated_loop.body
  dsimp only at *
  split
  · rename_i hk
    have hk' : k.val < times.val := hk
    have hm : times.val - k.val = (times.val - (k.val + 1)) + 1 := by omega
    have hx1 : e.val.length ≤ (times.val - k.val) * e.val.length := Nat.le_mul_of_pos_left _ (by omega)
    refine spec_bind (vec_extend_spec f e (by omega)) fun f' hf' => ?_
    step*
    refine ⟨by omega, by omega, ?_, ?_, by omega⟩
    · rw [← a3, hf', i1_post, hm, List.replicate_succ, List.flatten_cons, List.append_assoc]
    · rw [hf', List.length_append, i1_post]
      rw [hm, Nat.succ_mul] at a4
      omega
  · rename_i hk
    have hk' : ¬ k.val < times.val := hk
    simp only [spec_ok]
    rw [← a3, show times.val - k.val = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil]
theorem repeated_spec (e : Slice wire.Vector) (times : Usize) (room : e.val.length * times.val ≤ Usize.max) :
    wire.repeated e times ⦃ r => r.val = (List.replicate times.val e.val).flatten ⦄ := by
  unfold wire.repeated
  step*
  refine spec_mono (repeated_loop_spec e times _ 0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity]; rw [Nat.mul_comm]; exact room)) fun r h => ?_
  simpa [alloc.vec.Vec.with_capacity] using h

theorem sideParties_nodup (ok : t.Ok) (s : Side) : (sideParties t s).Nodup := by
  rw [← placesOf_parties t s]
  exact (allParties_nodup ok).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
theorem filter_erase {l s : List (Party G)} (hl : l.Nodup) (hs : s.Nodup) {j : Party G} (hj : j ∈ s) :
    l.filter (fun i => decide (j ∈ s.erase i)) = l.erase j := by
  rw [hl.erase_eq_filter]
  refine List.filter_congr fun i _ => ?_
  by_cases e : i = j
  · subst e; simp [hs.not_mem_erase]
  · simp [e, List.mem_erase_of_ne (Ne.symm e), hj]
theorem filter_none {l s : List (Party G)} {j : Party G} (hj : j ∉ s) : l.filter (fun i => decide (j ∈ s.erase i)) = [] :=
  List.filter_eq_nil_iff.2 fun i _ => by simpa using fun m => hj (List.mem_of_mem_erase m)
theorem replicate_forms {e : List wire.Vector} {x : Form × ℕ} (h : PieceIs e x) (k : ℕ) :
    FormsAre (List.replicate k e).flatten (List.replicate k x) :=
  ⟨_, rfl, List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using h⟩⟩
theorem map_const_replicate {α β : Type} (l : List α) (b : β) : l.map (fun _ => b) = List.replicate l.length b := by
  simp

theorem symbols_spec' (hc : QuorumIs cr t) (hs : Small t) {n : ℕ} {kept : Bool} {c : wire.Field} {w : String} {x : Bool × ℕ}
    (hf : FieldIs t n kept c (.batched w x)) : c.symbols cr ⦃ v => VecIs v (x.1, t.groups x.2) ⦄ := by
  obtain ⟨-, -, -, -, hx, -⟩ := hf
  unfold VecsAre at hx
  obtain ⟨v, u, hv, hu, e⟩ := List.forall₂_cons_right_iff.1 hx
  rw [List.forall₂_nil_right_iff] at hu
  subst hu
  have hf := hc.f
  simp only [Small] at hs
  unfold wire.Field.symbols
  step*
  have ev : vector = v := by simp [vector_post, e]
  subst ev
  obtain ⟨a, b, d⟩ := hv
  refine ⟨?_, b, d⟩
  rw [i_post, a, hf, groupsN_eq_per]
  rfl

theorem taken_spec (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {c : wire.Field} (nd : routeOf c ≠ .Dealt) (p : Usize)
    (hp : p.val < (allParties t).length) {e : List wire.Vector} {x : Form × ℕ} (he : PieceIs e x)
    (body : Usize → Result (alloc.vec.Vec wire.Vector))
    (hb : ∀ k : Usize, k.val ≤ (allParties t).length → body k ⦃ r => r.val = (List.replicate k.val e).flatten ⦄) :
    (do let b ← c.takes cr p
        if b then do let k ← cr.others c.from p; body k else .ok (alloc.vec.Vec.new wire.Vector)) ⦃ r => FormsAre r.val
      (((sideParties t c.from).filter fun i => decide ((allParties t)[p.val] ∈ (targetParties t c.to).erase i)).map fun _ => x) ⦄ := by
  refine spec_bind (takes_spec' hc hs c p) fun g hg => ?_
  subst hg
  rw [takersOf_other nd]
  have hto := inTarget_iff ok c.to hp
  by_cases hin : inTarget t c.to p.val
  · rw [if_pos (decide_eq_true (show _ ∧ _ from hin))]
    refine spec_bind (quorum_others_spec hc hs _ p) fun k hk => ?_
    have hsl : (sideParties t c.from).length ≤ (allParties t).length := by
      rw [← placesOf_parties t c.from]; simp only [List.length_take, List.length_drop, allParties]; omega
    refine spec_mono (hb k (by rw [hk]; omega)) fun r e => ?_
    rw [e, filter_erase (sideParties_nodup ok c.from) (targetParties_nodup ok c.to) (hto.1 hin), map_const_replicate,
      ← others_parties ok c.from hp, ← hk]
    exact replicate_forms he _
  · rw [if_neg (by simpa using show ¬ (_ ∧ _) from hin), spec_ok, filter_none (mt hto.2 hin)]
    exact ⟨[], rfl, .nil⟩
theorem untaken_spec (hc : QuorumIs cr t) (hs : Small t) (c : wire.Field) (p : Usize) :
    (do let b ← c.takes cr p
        if b then do let _ ← cr.others c.from p; ok (alloc.vec.Vec.new wire.Vector) else ok (alloc.vec.Vec.new wire.Vector)) ⦃ r =>
      FormedAs r.val [] ⦄ := by
  refine spec_bind (takes_spec' hc hs c p) fun g _ => ?_
  split
  · exact spec_bind (quorum_others_spec hc hs _ p) fun _ _ => (spec_ok _).2 formed_nil
  · exact (spec_ok _).2 formed_nil

theorem private_in_spec' (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f) (p : Usize) (hp : p.val < (allParties t).length)
    (hb : (allParties t).length * (c.entry.val.length + 32) ≤ Usize.max) :
    c.private_in cr p ⦃ r => FormedAs r.val ((f.sources t (allParties t)[p.val]).map fun _ => f.pieceAt t (allParties t)[p.val]) ⦄ := by
  obtain ⟨_, er, rfl⟩ := spec_imp_exists (route_is c)
  have big : 32 * (allParties t).length ≤ Usize.max := by
    have : (allParties t).length * 32 ≤ (allParties t).length * (c.entry.val.length + 32) := Nat.mul_le_mul_left _ (by omega)
    omega
  have tag : OctetsIs { count := wire.TAG, bits := 8#u32, modulus := 0#u64 } 32 := by simp [OctetsIs, wire.TAG]
  have hf0 := hf
  obtain ⟨hsend, -, hkind⟩ := hf
  unfold wire.Field.private_in
  simp only [er, bind_tc_ok]
  cases f
  case clear => exact hkind.elim
  case nonces | list | sum | octets | word | image =>
    rw [routeOf_kind hkind.1 (by norm_num), show Field.sources t _ _ = [] by simp [Field.sources, Field.targets]]
    exact untaken_spec hc hs c p
  case toCoordinator =>
    have k0 := hkind.1
    rw [show Field.sources t _ _ = [] by simp [Field.sources, Field.targets]]
    cases kept <;> rw [routeOf_kind k0 (by norm_num)] <;> exact untaken_spec hc hs c p
  case ciphertexts by' to' =>
    obtain ⟨k0, ⟨v, hv, hov⟩, -, e2, z⟩ := hkind
    have r := routeOf_kind k0 (by norm_num)
    have := taken_spec hc hs ok (c := c) (r ▸ nofun) p hp (e := [v]) (x := ([], 1568)) ⟨[], [v], rfl, .nil, .inr ⟨v, rfl, hov⟩⟩
      (fun k => wire.repeated (alloc.vec.Vec.deref c.entry) k) fun k hk =>
        spec_mono (repeated_spec _ k (by simp [alloc.vec.Vec.deref, hv]; omega)) fun r e => by simpa [alloc.vec.Vec.deref, hv] using e
    rw [r]
    rw [targetParties_zero z, e2, show sideParties t c.from = by' from hsend] at this
    exact spec_mono this fun _ h => h.formed
  case echo w by' to' x more =>
    obtain ⟨k0, -, -, -, e2, -⟩ := hkind
    have r := routeOf_kind k0 (by norm_num)
    have := taken_spec hc hs ok (c := c) (r ▸ nofun) p hp (e := [_]) (x := ([], 32)) ⟨[], [_], rfl, .nil, .inr ⟨_, rfl, tag⟩⟩
      (fun k => do
        let v ← wire.Vector.bytes wire.TAG
        let s ← Std.lift (Array.to_slice (Array.make 1#usize [v]))
        wire.repeated s k) fun k hk => by
        simp only [wire.Vector.bytes, wire.Vector.integers, bind_tc_ok, Std.lift]
        exact repeated_spec _ k (by show 1 * _ ≤ _; omega)
    rw [r]
    rw [e2, show sideParties t c.from = by' from hsend] at this
    exact spec_mono this fun _ h => h.formed
  case batched w x =>
    obtain ⟨k0, -, -, -, e2, -, z⟩ := hkind
    have r := routeOf_eight k0
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (symbols_spec' hc hs hf0)
    have := taken_spec hc hs ok (c := c) (r ▸ nofun) p hp (e := [v, _]) (x := ([(x.1, t.groups x.2)], 32)) ⟨[v], [_], rfl, .cons hv .nil, .inr ⟨_, rfl, tag⟩⟩
      (fun k => do
        let v ← c.symbols cr
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← Std.lift (Array.to_slice (Array.make 2#usize [v, v1]))
        wire.repeated s k) fun k hk => by
        simp only [ev, wire.Vector.bytes, wire.Vector.integers, bind_tc_ok, Std.lift]
        exact repeated_spec _ k (by show 2 * _ ≤ _; omega)
    rw [r]
    rw [targetParties_zero z, e2, show sideParties t c.from = t.partyList from hsend] at this
    exact spec_mono this fun _ h => h.formed
  case deal b =>
    obtain ⟨k0, hx, -, -⟩ := hkind
    have r : routeOf c = .Dealt := routeOf_kind k0 (by norm_num)
    have e3 : (alloc.vec.Vec.deref c.entry).val = c.entry.val := by simp [alloc.vec.Vec.deref]
    rw [r]
    refine spec_bind (takes_spec' hc hs c p) fun g hg => ?_
    subst hg
    rw [takersOf, r, if_pos rfl]
    by_cases hin : inSide t c.to p.val
    · rw [if_pos (decide_eq_true (show _ ∧ _ from hin))]
      refine spec_bind (quorum_others_spec hc hs _ p) fun _ _ => spec_bind (dealt_from_spec' gok hc hs ok hf0 p hp) fun i hi => ?_
      have hsrc : i.val ≤ (allParties t).length := by
        rw [hi]
        refine le_trans (List.length_filter_le _ _) ?_
        rw [← hsend, ← placesOf_parties t c.from]; simp only [List.length_take, List.length_drop, allParties]; omega
      have hl : (alloc.vec.Vec.deref c.entry).val.length * i.val ≤ Usize.max := by
        rw [e3, Nat.mul_comm]; exact (Nat.mul_le_mul hsrc (by omega)).trans hb
      refine spec_mono (repeated_spec _ i hl) fun r e => ?_
      rw [e, map_const_replicate, ← hi, e3]
      exact (replicate_forms (x := (dealForm t b, 0)) ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ _).formed
    · rw [if_neg (by simpa using show ¬ (_ ∧ _) from hin), spec_ok]
      have : (Field.deal b : MoulinMajority.Field G).sources t (allParties t)[p.val] = [] := List.filter_eq_nil_iff.2 fun a _ m => by
        rw [inSide_iff ok c.to hp, deal_to_side hf0, dealSide_parties] at hin
        exact hin (List.mem_of_mem_filter (of_decide_eq_true m))
      rw [this]; exact formed_nil
  case packed m =>
    obtain ⟨k0, -, -, ⟨-, pv, -⟩, z⟩ := hkind
    have all : allParties t = t.partyList := by rw [allParties, news_nil_of_packed z, List.append_nil]
    have hp' : p.val < t.partyList.length := all ▸ hp
    have lt : p.val < c.packing.val.private.val.length := pv.length_eq ▸ hp'
    have at' := pv.get lt hp'
    have fin : packed.routes.at (alloc.vec.Vec.deref c.packing.val.private) p ⦃ r => FormedAs r.val
        (((Field.packed m : MoulinMajority.Field G).sources t (allParties t)[p.val]).map fun _ => (Field.packed m : MoulinMajority.Field G).pieceAt t (allParties t)[p.val]) ⦄ := by
      refine spec_mono (at_spec' _ p (by simpa [alloc.vec.Vec.deref] using lt)) fun r e => ?_
      simp only [List.get_eq_getElem] at at'
      simp only [e, alloc.vec.Vec.deref, Slice.from_val, all]
      exact ⟨at'.1, at'.2.trans (by simp [Field.sources, piecesCount, Field.pieceAt, vectors])⟩
    split at k0
    · rw [routeOf_nine k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
    · rw [routeOf_ten k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
end Refine.MoulinMajorityFull.Loops
