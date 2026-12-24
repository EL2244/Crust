import Refine.MoulinMajorityFull.Proof.WireFieldPrivate
import Refine.MoulinMajorityFull.Proof.WireFieldSentBase
import MoulinMajority.Model.Bytes.Coordinator
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {cr : quorum.Quorum} {t : MoulinMajority.Task G}

theorem vec_to_vec (s : Slice wire.Vector) :
    alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec wire.Vector.Insts.CoreCloneClone s fun _ _ => rfl)
  simp [e]
theorem head_bytes_shaped {e : List wire.Vector} {form : Form} (he : List.Forall₂ VecIs e form) {v : wire.Vector}
    {k : ℕ} (hv : OctetsIs v (32 * k)) : Shaped (e ++ [v]) ((form, 0) :: List.replicate k ([], 32)) := by
  have F := Bits.forms_fit (vecs_forms he)
  refine shaped_of_fits (fun w hw => ?_) ?_ fun d => ?_
  · rcases List.mem_append.1 hw with m | m
    · obtain ⟨y, -, hy⟩ := forall₂_left he w m
      exact .inl ⟨y, hy⟩
    · obtain rfl := List.mem_singleton.1 m
      exact .inr ⟨_, hv⟩
  · rw [lenAll_append, F.1]
    simp [sizeOf', Bits.lenAll, octets_lenOf hv, Form.size]
    ring
  · rw [fitsAll_append, F.2.2, F.1, fitsAll_one_octets hv, cut_head_bytes (form, 0) rfl k 32 d]
    constructor <;> rintro ⟨⟨z, hz⟩, hl⟩ <;> exact ⟨⟨z, hz⟩, by rw [hl]; ring⟩
theorem octets_shaped {v : wire.Vector} {k n : ℕ} (hv : OctetsIs v (k * n)) : Shaped [v] (List.replicate k ([], n)) := by
  refine shaped_of_fits (fun w hw => by obtain rfl := List.mem_singleton.1 hw; exact .inr ⟨_, hv⟩) ?_ fun d => ?_
  · simp [Bits.lenAll, octets_lenOf hv, sizeOf', Form.size]
  · rw [fitsAll_one_octets hv, cut_isSome_iff, cut_bytes_iff]
theorem partners_length {t : MoulinMajority.Task G} (ok : t.Ok) (hnew : t.receivers = ∅) {p : ℕ} (hp : p < (allParties t).length) :
    (t.partners (allParties t)[p]).length = if (allParties t)[p] ∈ t.dealers ∨ t.slots ≠ 0 then t.parties.card - 1 else t.dealers.length := by
  have hn : t.receiverList = [] := by simp [Task.receiverList, hnew]
  have hj : (allParties t)[p] ∈ t.partyList := by
    have := List.getElem_mem hp; simpa [allParties, hn] using this
  unfold Task.partners
  split_ifs with hd
  · rw [hn, List.append_nil, List.length_erase_of_mem hj]
    simp [Task.partyList]
  · rw [List.erase_of_not_mem fun x => hd (.inl x)]
theorem sentForm_not {l : Link G} {j : Party G} {f : MoulinMajority.Field G} (h : j ∉ f.senders l.task) : sentForm l j f = [] := by
  unfold sentForm; simp [h]
theorem shaped_nil : Shaped ([] : List wire.Vector) [] := FormsAre.shaped ⟨[], rfl, .nil⟩

theorem sent_in_spec' (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f) (hcaps : ∀ a b, f ≠ .ciphertexts a b) (l : Link G) (hl : l.task = t) (hn : l.n = n)
    (hoct : (∀ s, f ≠ .octets s) ∨ t.receivers = ∅)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max) (p : Usize)
    (hp : p.val < (allParties t).length) :
    c.sent_in cr p ⦃ r => Shaped r.val (sentForm l (allParties t)[p.val] f) ⦄ := by
  subst hl hn
  have hsend := hf.1
  have hin := inSide_iff ok c.from hp
  unfold wire.Field.sent_in
  unfold wire.Field.sends
  refine spec_bind (quorum_has_spec hc hs c.from p) fun b hb' => ?_
  subst hb'
  by_cases h : inSide l.task c.from p.val
  · have hj : (allParties l.task)[p.val] ∈ f.senders l.task := by rw [← hsend]; exact hin.1 h
    simp only [h, decide_true]
    split
    swap
    · rename_i hh; exact absurd trivial hh
    refine spec_bind (entry_of_spec' hc hs c p) fun e he => ?_
    refine spec_bind (route_is c) fun r hr => ?_
    subst hr
    have hsm : (allParties l.task).length ≤ Usize.max := by unfold Small at hs; unfold allParties; omega
    cases f
    case nonces =>
      obtain ⟨-, -, k0, ⟨v, hv, ho⟩, heq⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      refine spec_mono (vec_to_vec e) fun r hr => ?_
      have : r.val = [v] := by rw [hr, he]; unfold entryAt; split <;> simp [heq, hv]
      unfold sentForm; simp only [hj, not_true, if_false]
      rw [this]; exact FormsAre.shaped ⟨[[v]], by simp, .cons ⟨[], [v], rfl, .nil, .inr ⟨v, rfl, ho⟩⟩ .nil⟩
    case list x =>
      obtain ⟨-, -, k0, hx, heq⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      refine spec_mono (vec_to_vec e) fun r hr => ?_
      have : r.val = c.entry.val := by rw [hr, he]; unfold entryAt; split <;> simp [heq]
      unfold sentForm; simp only [hj, not_true, if_false, Field.targets, List.map_nil, Field.entry]
      rw [this]; exact FormsAre.shaped ⟨[c.entry.val], by simp, .cons ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ .nil⟩
    case sum by' x =>
      obtain ⟨-, -, k0, hx, heq⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      refine spec_mono (vec_to_vec e) fun r hr => ?_
      have : r.val = c.entry.val := by rw [hr, he]; unfold entryAt; split <;> simp [heq]
      unfold sentForm; simp only [hj, not_true, if_false]
      rw [this]; exact FormsAre.shaped ⟨[c.entry.val], by simp, .cons ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ .nil⟩
    case toCoordinator by' x =>
      obtain ⟨-, -, k0, hx, heq⟩ := hf
      have fin : ∀ r : alloc.vec.Vec wire.Vector, r.val = e.val → Shaped r.val (sentForm l (allParties l.task)[p.val] (Field.toCoordinator by' x)) := by
        intro r hr
        have : r.val = c.entry.val := by rw [hr, he]; unfold entryAt; split <;> simp [heq]
        unfold sentForm; simp only [hj, not_true, if_false]
        rw [this]; exact FormsAre.shaped ⟨[c.entry.val], by simp, .cons ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ .nil⟩
      cases kept <;> simp only [Bool.false_eq_true, if_false, if_true] at k0 <;> rw [routeOf_kind k0 (by norm_num)] <;>
        simp only [routeOfNat] <;> exact spec_mono (vec_to_vec e) fin
    case ciphertexts a b => exact (hcaps a b rfl).elim
    case clear => exact hf.2.2.elim
    case packed m =>
      obtain ⟨-, -, k0, -, -, ⟨sv, -⟩, z⟩ := hf
      have all : allParties l.task = l.task.partyList := by rw [allParties, news_nil_of_packed z, List.append_nil]
      have hp' : p.val < l.task.partyList.length := all ▸ hp
      have lt : p.val < c.packing.val.sent.val.length := sv.length_eq ▸ hp'
      have at' := sv.get lt hp'
      have fin : packed.routes.at (alloc.vec.Vec.deref c.packing.val.sent) p ⦃ r =>
          Shaped r.val (sentForm l (allParties l.task)[p.val] (.packed m)) ⦄ := by
        refine spec_mono (at_spec' _ p (by simpa [alloc.vec.Vec.deref] using lt)) fun r e => ?_
        unfold sentForm
        simp only [hj, not_true, if_false]
        simp only [List.get_eq_getElem, VecsAre, List.forall₂_map_right_iff] at at'
        simp only [e, alloc.vec.Vec.deref, Slice.from_val, all]
        refine FormsAre.shaped ⟨_, (flatten_singletons _).symm, ?_⟩
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact at'.imp fun v x h => ⟨[v], [], rfl, .cons h .nil, .inl ⟨rfl, rfl⟩⟩
      split at k0
      · rw [routeOf_nine k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
      · rw [routeOf_ten k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
    case word k =>
      exact absurd hj (by simp [Field.senders])
    case image k =>
      exact absurd hj (by simp [Field.senders])
    case echo w by' to' x more =>
      obtain ⟨-, -, k0, -, hx, ho, hto, -⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      have hk := others_targets ok c.to hp
      have hl2 := sideParties_length_le (t := l.task) c.to
      have hel : e.val.length ≤ c.entry.val.length + c.other_entry.val.length := by rw [he]; exact entryAt_le c p.val
      have hbytes : ∀ m : Usize, wire.Vector.bytes m = Result.ok { count := m, bits := 8#u32, modulus := 0#u64 } := fun _ => rfl
      have hr : routeOf c = .Echo c.name := routeOf_kind k0 (by norm_num)
      have hA : 1 ≤ (allParties l.task).length := by omega
      have hE : e.val.length + 1 ≤ Usize.max := by
        have : (c.entry.val.length + c.other_entry.val.length + 33) ≤ (allParties l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h32 : 32 * (allParties l.task).length ≤ Usize.max := by
        have : (allParties l.task).length * 32 ≤ (allParties l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      step
      refine spec_bind (vec_extend_spec _ e (by simp [alloc.vec.Vec.with_capacity] <;> omega)) fun f1 hf1 => ?_
      refine spec_bind (tags_in_spec' hc hs h32 c p) fun i2 hi2 => ?_
      rw [if_pos ⟨⟨c.name, .inl hr⟩, h⟩, hk, hto] at hi2
      rw [hbytes]
      simp only [bind_tc_ok]
      step*
      · rw [hf1]; simp [alloc.vec.Vec.with_capacity]; omega
      · rw [r_post, hf1]
        simp only [alloc.vec.Vec.with_capacity, List.nil_append]
        unfold sentForm
        simp only [hj, not_true_eq_false, if_false, Field.targets, Field.entry, List.map_const']
        have hev : List.Forall₂ VecIs e.val (x ++ if (allParties l.task)[p.val] ∈ (if l.task.slots = 0 then l.task.dealers else Packed.holders l.task true) then more else []) := by
          rw [he]; unfold entryAt
          have d := addsEnd_echo ok k0 hp
          by_cases hd : p.val < addsEnd l.task c
          · rw [if_pos hd, if_pos (d.1 hd)]; simpa [VecsAre] using hx
          · rw [if_neg hd, if_neg (mt d.2 hd)]; simpa [VecsAre] using ho
        exact head_bytes_shaped hev ⟨hi2, rfl, rfl⟩
    case batched w x =>
      obtain ⟨-, -, k0, -, hx, heq, hto, -, z⟩ := hf
      have hr : routeOf c = .Spread c.name := routeOf_eight k0
      rw [hr]
      rw [← targetParties_zero z] at hto
      have hk := others_targets ok c.to hp
      have hl2 := sideParties_length_le (t := l.task) c.to
      have hel : e.val.length ≤ c.entry.val.length + c.other_entry.val.length := by rw [he]; exact entryAt_le c p.val
      have hbytes : ∀ m : Usize, wire.Vector.bytes m = Result.ok { count := m, bits := 8#u32, modulus := 0#u64 } := fun _ => rfl
      have hA : 1 ≤ (allParties l.task).length := by omega
      have hE : e.val.length + 1 ≤ Usize.max := by
        have : (c.entry.val.length + c.other_entry.val.length + 33) ≤ (allParties l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h32 : 32 * (allParties l.task).length ≤ Usize.max := by
        have : (allParties l.task).length * 32 ≤ (allParties l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      step
      refine spec_bind (vec_extend_spec _ e (by simp [alloc.vec.Vec.with_capacity] <;> omega)) fun f1 hf1 => ?_
      refine spec_bind (tags_in_spec' hc hs h32 c p) fun i2 hi2 => ?_
      rw [if_pos ⟨⟨c.name, .inr hr⟩, h⟩, hk, hto] at hi2
      rw [hbytes]
      simp only [bind_tc_ok]
      step*
      · rw [hf1]; simp [alloc.vec.Vec.with_capacity]; omega
      · rw [r_post, hf1]
        simp only [alloc.vec.Vec.with_capacity, List.nil_append]
        unfold sentForm
        simp only [hj, not_true_eq_false, if_false, Field.targets, List.map_const']
        have hev : List.Forall₂ VecIs e.val [x] := by
          rw [he]; unfold entryAt; split <;> simpa [VecsAre, heq] using hx
        exact head_bytes_shaped hev ⟨hi2, rfl, rfl⟩
    case deal b =>
      have hf' := hf
      obtain ⟨-, -, k0, hx, heq, -⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      have hel : e.val.length = c.entry.val.length := by rw [he]; unfold entryAt; split <;> simp [heq]
      refine spec_bind (dealt_to_spec' gok hc hs ok hf' p hp) fun k hk => ?_
      have hkl : k.val ≤ (allParties l.task).length := by
        rw [hk]
        refine le_trans (List.length_filter_le _ _) ?_
        rw [← dealSide_parties]; exact sideParties_length_le _
      have room : e.val.length * k.val ≤ Usize.max := by
        have : e.val.length * k.val ≤ (allParties l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul hkl (by omega)
        omega
      refine spec_mono (repeated_spec e k room) fun r hr => ?_
      rw [hr]
      unfold sentForm
      simp only [hj, not_true_eq_false, if_false, List.map_const', ← hk]
      have hev : e.val = c.entry.val := by rw [he]; unfold entryAt; split <;> simp [heq]
      exact FormsAre.shaped (replicate_forms ⟨e.val, [], by simp, by rw [hev]; exact hx, .inl ⟨rfl, rfl⟩⟩ _)
    case octets by' =>
      obtain ⟨-, -, k0, ⟨v, hv, ho⟩, ⟨w, hw, hwo⟩⟩ := hf
      rw [routeOf_kind k0 (by norm_num)]
      simp only [routeOfNat]
      refine spec_mono (vec_to_vec e) fun r hr => ?_
      have hnew : l.task.receivers = ∅ := hoct.resolve_left (fun h => h by' rfl)
      have hd := dealersEnd_parties ok hp
      have pl := partners_length ok hnew hp
      rw [hr, he]
      unfold sentForm
      simp only [hj, not_true_eq_false, if_false, map_const_replicate]
      rw [entryAt, addsEnd_kind (by omega)]
      have key : ∀ u : wire.Vector, ∀ m, OctetsIs u m → (l.n = 0 → m = l.task.candidates * 192) →
          (l.n ≠ 0 → l.n = 1 → m = (l.task.partners (allParties l.task)[p.val]).length * 192) → (l.n ≠ 0 → l.n ≠ 1 → m = l.task.audits * 64) →
          Shaped [u] (if l.n = 0 then List.replicate (l.task.candidates) ([], 192) else if l.n = 1 then
            List.replicate (l.task.partners (allParties l.task)[p.val]).length ([], 192) else List.replicate l.task.audits ([], 64)) := by
        intro u m hu a0 a1 a2
        obtain ⟨x1, x2, x3⟩ := hu
        split_ifs with h0 h1
        · exact octets_shaped (k := l.task.candidates) (n := 192) ⟨by rw [x1, a0 h0], x2, x3⟩
        · exact octets_shaped (k := (l.task.partners (allParties l.task)[p.val]).length) (n := 192) ⟨by rw [x1, a1 h0 h1], x2, x3⟩
        · exact octets_shaped (k := l.task.audits) (n := 64) ⟨by rw [x1, a2 h0 h1], x2, x3⟩
      by_cases hpd : p.val < dealersEnd l.task
      · rw [if_pos hpd, hv]
        rw [if_pos (.inl (hd.1 hpd))] at pl
        refine key v _ ho (fun h0 => by simp [octetsAt, h0]; ring) (fun h0 h1 => by simp [octetsAt, h0, h1, pl]; ring)
          (fun h0 h1 => by simp [octetsAt, h0, h1]; ring)
      · rw [if_neg hpd, hw]
        simp only [mt hd.2 hpd, false_or] at pl
        refine key w _ hwo (fun h0 => by simp [octetsAt, h0]; ring) (fun h0 h1 => by rw [pl]; simp [octetsAt, h1, Nat.mul_comm])
          (fun h0 h1 => by simp [octetsAt, h0, h1]; ring)
  · have : (allParties l.task)[p.val] ∉ f.senders l.task := by rw [← hsend]; exact fun m => h (hin.2 m)
    simp only [h, decide_false, Bool.false_eq_true, if_false, spec_ok]
    rw [sentForm_not this]
    exact shaped_nil

theorem sent_in_caps_spec' (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {by' to' : List (Party G)} (hf : FieldIs t n kept c (.ciphertexts by' to')) (p : Usize) (hp : p.val < (allParties t).length) :
    c.sent_in cr p ⦃ r => FormsAre r.val (if inSide t c.from p.val then
      ((Field.ciphertexts by' to' : MoulinMajority.Field G).targets t (allParties t)[p.val]).map (fun _ => (([] : Form), 1568)) else []) ⦄ := by
  obtain ⟨-, -, k0, ⟨v, hv, ho⟩, heq, hto, z⟩ := hf
  unfold wire.Field.sent_in wire.Field.sends
  refine spec_bind (quorum_has_spec hc hs c.from p) fun b hb' => ?_
  subst hb'
  have hsm : (allParties t).length ≤ Usize.max := by unfold Small at hs; unfold allParties; omega
  by_cases h : inSide t c.from p.val
  · simp only [h, decide_true, if_true]
    refine spec_bind (entry_of_spec' hc hs c p) fun e he => ?_
    refine spec_bind (route_is c) fun r hr => ?_
    subst hr
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat]
    have hev : e.val = [v] := by rw [he]; unfold entryAt; split <;> simp [heq, hv]
    refine spec_bind (other_takers_spec' hc hs c (by rw [routeOf_kind k0 (by norm_num)]; nofun) p) fun k hk => ?_
    have hk' : k.val = (to'.erase (allParties t)[p.val]).length := by rw [hk, others_targets ok c.to hp, targetParties_zero z, hto]
    have hl2 := sideParties_length_le (t := t) c.to
    rw [targetParties_zero z] at hk
    refine spec_mono (repeated_spec e k (by rw [hev]; simp; omega)) fun r hr => ?_
    rw [hr, hev, Field.targets, map_const_replicate, ← hk']
    exact replicate_forms ⟨[], [v], rfl, .nil, .inr ⟨v, rfl, ho⟩⟩ _
  · simp only [h, decide_false, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨[], rfl, .nil⟩
end Refine.MoulinMajorityFull.Loops
