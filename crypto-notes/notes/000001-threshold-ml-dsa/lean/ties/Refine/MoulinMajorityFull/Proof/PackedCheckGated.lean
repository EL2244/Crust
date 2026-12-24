import Refine.MoulinMajorityFull.Proof.PackedCheckGatedGame
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
import MoulinMajority.Proof.Packed.SizeAll
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset Classical

variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def GateHolds (t : MoulinMajority.Task G) (σ : Kp) (l : Party G → Vals) : Prop :=
  ∃ p w, fit G.point t.parties (deg t) (fun j => cut (24, 0) (l j)) = some p ∧
    fit G.point t.signers t.f (fun j => skip (24, 0) (l j)) = some w ∧
    (∑ s ∈ range t.slots, σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 *
      quad (curve (deg t) p (slotAt s)) 8)) + quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16

omit X in
theorem gateCode_iff {t : MoulinMajority.Task G} (ht : Packed.Ok t) (l : Party G → Vals) (hcut : ∀ j ∈ t.signers, l j = cut (56, 16) (l j)) (σ : Kp) :
    GateCode (t.partyList.map G.point) ((holders t true).map G.point) (deg t) t.f t.slots (fun s => σ ^ (s + 1))
      (fun s => (slotAt s : Moulin.Fp)) (rowsN t.partyList 16 fun j g => (l j g).1) (rowsN t.partyList 8 fun j g => (l j (16 + g)).1)
      (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1) (rowsN (holders t true) 8 fun j g => (l j (48 + g)).1)
      (rowsN (holders t true) 16 fun j g => (l j g).2) ↔ GateHolds t σ l := by
  have hS := (sizes G t ht).sizes
  have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
  have hkl : (holders t true).length = #t.signers := by simp [holders]
  have hd : deg t + 1 ≤ t.partyList.length := by rw [hol]; omega
  have hf : t.f + 1 ≤ (holders t true).length := by rw [hkl]; omega
  have hK : t.signers ⊆ t.parties := hS.2.2.2.2.2.2.1
  constructor
  · rintro ⟨A1, A2, EQ, B1, B2, B3⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((old_fit_iff l).2 ⟨A1, B1⟩)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((keep_fit_iff l hcut).2 ⟨A2, B2, B3⟩)
    exact ⟨p, w, hp, hw, (gate_eq_iff ht.setup ht.task hK hd hf hp hw σ).1 EQ⟩
  · rintro ⟨p, w, hp, hw, E⟩
    obtain ⟨A1, B1⟩ := (old_fit_iff l).1 (by rw [hp]; rfl)
    obtain ⟨A2, B2, B3⟩ := (keep_fit_iff l hcut).1 (by rw [hw]; rfl)
    exact ⟨A1, A2, (gate_eq_iff ht.setup ht.task hK hd hf hp hw σ).2 E, B1, B2, B3⟩

theorem gated_spec {t : MoulinMajority.Task G} (ht : Packed.Ok t) {d : link.received.Received} {c : quorum.Quorum}
    (hc : link.received.Received.impl.quorum d = ok c) (hcr : QuorumIs c t) {l : Party G → Vals} (hg : GatedK d t l)
    (k : Usize) (hk : k.val = t.slots) (factors : Slice field.Kp) {σ : Kp}
    (hf : Check.Tab Check.Is4 factors.val t.slots fun s => σ ^ (s + 1)) :
    packed.check.gated d k factors ⦃ r => if GateHolds t σ l then r = .Ok () else ∃ x, x ≠ Test.FreeName ∧ r = .Err (.Failed x) ⦄ := by
  have hS := (sizes G t ht).sizes
  have ub : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hnew : t.receivers = ∅ := hS.2.2.2.2.2.2.2.2.2
  have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
  have hkl : (holders t true).length = #t.signers := by simp [holders]
  have hnews : t.receiverList = [] := by simp [Task.receiverList, hnew]
  have hsub := Finset.card_le_card hS.2.2.2.2.2.2.1
  have hsmall : Small t := by simp only [Small, hnews, List.append_nil]; rw [hol]; omega
  have hnp : NewPoints t := fun k hk => by simp [hnews] at hk
  have hK : t.signers ⊆ t.parties := hS.2.2.2.2.2.2.1
  have hx : Set.InjOn G.point {j | j ∈ t.partyList} := fun a ha b hb e =>
    ((ht.setup.2 t.committee).1.injOn) (ht.task.1 (olds_mem.1 ha)) (ht.task.1 (olds_mem.1 hb)) e
  have hxK : Set.InjOn G.point {j | j ∈ holders t true} := fun a ha b hb e =>
    ((ht.setup.2 t.committee).1.injOn) (ht.task.1 (hK (mem_signersSort.1 ha))) (ht.task.1 (hK (mem_signersSort.1 hb))) e
  have h128 : ∀ j, G.point j ≤ 128 := fun a => (ht.setup.1 a).2
  unfold packed.check.gated
  rw [hc, bind_tc_ok]
  obtain ⟨hcut, g0, g1, g2, g3, g4, -⟩ := hg
  unfold RowsP at g0 g1 g2 g3
  unfold RowsQ at g4
  step with g0 as ⟨v, hv⟩
  step with g1 as ⟨v1, hv1⟩
  step with g2 as ⟨v2, hv2⟩
  step with g3 as ⟨v3, hv3⟩
  step with g4 as ⟨v4, hv4⟩
  step with quorum_points_spec ht.setup hnp hcr hsmall .Old as ⟨v5, hv5⟩
  step with quorum_points_spec ht.setup hnp hcr hsmall .Signers as ⟨v6, hv6⟩
  simp only [sideParties] at hv5 hv6
  have hdv5 : (alloc.vec.Vec.deref v5).val.map (·.val) = t.partyList.map G.point := by
    rw [← hv5]; simp [alloc.vec.Vec.deref, nats]
  have hdv6 : (alloc.vec.Vec.deref v6).val.map (·.val) = (holders t true).map G.point := by
    rw [← hv6]; simp [alloc.vec.Vec.deref, nats]
  have l5 : (alloc.vec.Vec.deref v5).val.length = t.partyList.length := by
    have := congrArg List.length hdv5; simpa using this
  have l6 : (alloc.vec.Vec.deref v6).val.length = (holders t true).length := by
    have := congrArg List.length hdv6; simpa using this
  have hf' : c.f.val = t.f := hcr.f
  unfold packed.check.gate_holds
  step as ⟨i, hi⟩
  step as ⟨dd, hdd⟩
  have hdd' : dd.val = deg t := by rw [hdd, hi, hf', hk]; simp [deg]
  have tabok {W K : Type} {R : W → K → Prop} {good : W → Prop} (hR : ∀ w x, R w x → good w) {rs : List W} {n : ℕ}
      {F : ℕ → K} (h : Check.Tab R rs n F) : (∀ y ∈ rs, good y) ∧ rs.length = n := by
    refine ⟨fun y hy => ?_, h.1⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
    exact hR _ _ (h.2 m hm)
  have hP : ∀ w x, Check.IsP w x → FpOk w := fun w x h => h.1
  have hQ : ∀ w x, Check.IsQ w x → FqOk w := fun w x h => h.1
  refine spec_mono (gate_at_spec (alloc.vec.Vec.deref v5) (alloc.vec.Vec.deref v6) dd c.f k factors
    { first := v, plain := v1, kept := v2, kept_p := v3, kept_q := v4 } ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (F := fun s => σ ^ (s + 1)) ?_) ?_
  · rw [l5, hdd', hol]; omega
  · rw [l6, hf', hkl]; omega
  · rw [l5, hol]; omega
  · rw [l6, hkl]; omega
  · rw [hdv5]; exact numL_nodup_fst (olds_nodup t) hx (fun j _ => h128 j)
  · rw [hdv6]; exact numL_nodup_fst (Finset.sort_nodup _ _) hxK (fun j _ => h128 j)
  · rw [hdv6]; exact numL_nodup_snd (Finset.sort_nodup _ _) hxK (fun j _ => h128 j)
  · rw [hk]; omega
  · rw [hk]; omega
  · obtain ⟨a, b⟩ := tabok hP hv; exact ⟨a, by rw [b, l5, Nat.mul_comm]⟩
  · obtain ⟨a, b⟩ := tabok hP hv1; exact ⟨a, by rw [b, l5, Nat.mul_comm]⟩
  · obtain ⟨a, b⟩ := tabok hP hv2; exact ⟨a, by rw [b, l6, Nat.mul_comm]; rfl⟩
  · obtain ⟨a, b⟩ := tabok hP hv3; exact ⟨a, by rw [b, l6, Nat.mul_comm]; rfl⟩
  · obtain ⟨a, b⟩ := tabok hQ hv4; exact ⟨a, by rw [b, l6, Nat.mul_comm]; rfl⟩
  · rw [hk]; exact hf
  · intro r hr
    have e0 := tab_rowsN (ls := t.partyList) (n := 16) (v := fun j g => (l j g).1) Check.IsP fpOf (fun w x h => h.2) hv
    have e1 := tab_rowsN (ls := t.partyList) (n := 8) (v := fun j g => (l j (16 + g)).1) Check.IsP fpOf (fun w x h => h.2) hv1
    have e2 := tab_rowsN (ls := holders t true) (n := 24) (v := fun j g => (l j (24 + g)).1) Check.IsP fpOf (fun w x h => h.2) hv2
    have e3 := tab_rowsN (ls := holders t true) (n := 8) (v := fun j g => (l j (48 + g)).1) Check.IsP fpOf (fun w x h => h.2) hv3
    have e4 := tab_rowsN (ls := holders t true) (n := 16) (v := fun j g => (l j g).2) Check.IsQ fqOf (fun w x h => h.2) hv4
    dsimp only at hr
    rw [hdv5, hdv6, hdd', hf', hk, e0, e1, e2, e3, e4] at hr
    have hiff := gateCode_iff ht l hcut σ
    by_cases hgh : GateHolds t σ l
    · rw [if_pos hgh]; rw [if_pos (hiff.2 hgh)] at hr; exact hr
    · rw [if_neg hgh]; rw [if_neg (fun h => hgh (hiff.1 h))] at hr; exact hr
end Refine.MoulinMajorityFull.Packed
