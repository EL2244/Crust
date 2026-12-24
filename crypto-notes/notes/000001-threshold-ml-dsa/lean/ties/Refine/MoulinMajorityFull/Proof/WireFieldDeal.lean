import Refine.MoulinMajorityFull.Proof.QuorumLoops
import Refine.MoulinMajorityFull.Proof.WireFieldLoops
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {cr : quorum.Quorum} {t : MoulinMajority.Task G}

def dealsTest (t : MoulinMajority.Task G) (b : Bool) (i j : ℕ) : Prop :=
  i < dealersEnd t ∧ inSide t (dealSide t b) j ∧ i ≠ j ∧ j ∉ seededOf t (dealSide t b) i

theorem filter_range'_step (g : ℕ → Bool) {k e : ℕ} (h : k < e) :
    ((List.range' k (e - k)).filter g).length = (if g k then 1 else 0) + ((List.range' (k + 1) (e - (k + 1))).filter g).length := by
  rw [show e - k = (e - (k + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  split <;> simp_all; omega

theorem dealt_to_loop_spec (gok : G.Ok) (ht : t.Ok) (hc : QuorumIs cr t) (hs : Small t) (b : Bool) (i : U32) (n : wire.Name)
    (i1 : U8) (v v1 : alloc.vec.Vec wire.Vector) (s : Side) (pk : alloc.sync.Arc packed.routes.Packing)
    (nm : alloc.vec.Vec U8) (place e count o : Usize)
    (hp : place.val < (allParties t).length) (ho : o.val ≤ e.val) (room : count.val + (e.val - o.val) ≤ Usize.max) :
    wire.Field.dealt_to_loop i n i1 v v1 s (dealSide t b) pk nm cr place e count o ⦃ r => r.val = count.val +
      ((List.range' o.val (e.val - o.val)).filter fun q => decide (dealsTest t b place.val q)).length ⦄ := by
  unfold wire.Field.dealt_to_loop
  refine loop.spec_decr_nat (fun x => e.val - x.2.val) (fun x => o.val ≤ x.2.val ∧ x.2.val ≤ e.val ∧
    x.1.val + ((List.range' x.2.val (e.val - x.2.val)).filter fun q => decide (dealsTest t b place.val q)).length =
      count.val + ((List.range' o.val (e.val - o.val)).filter fun q => decide (dealsTest t b place.val q)).length ∧
    x.1.val + (e.val - x.2.val) ≤ Usize.max) _ _ _ ?_ ⟨le_rfl, ho, rfl, room⟩
  rintro ⟨k, q⟩ ⟨a1, a2, a3, a4⟩
  unfold wire.Field.dealt_to_loop.body wire.Field.deals
  dsimp only at *
  split
  · rename_i hq
    have hq' : q.val < e.val := hq
    have st := filter_range'_step (fun x => decide (dealsTest t b place.val x)) hq'
    refine spec_bind (spec_mono (quorum_deals_spec gok ht hc hs b place q hp)
      (P₁ := fun r => r = decide (dealsTest t b place.val q.val)) fun r hr => by rw [hr]; exact decide_eq_decide.2 Iff.rfl) fun r hr => ?_
    subst hr
    by_cases d : dealsTest t b place.val q.val
    · simp only [d, decide_true, if_true] at st ⊢
      step*
      rw [other1_post] at *
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · simp only [d, decide_false, if_false, Bool.false_eq_true] at st ⊢
      step*
  · rename_i hq
    have hq' : ¬ q.val < e.val := hq
    simp only [spec_ok]
    rw [← a3, show e.val - q.val = 0 by omega]
    simp

theorem dealt_from_loop_spec (gok : G.Ok) (ht : t.Ok) (hc : QuorumIs cr t) (hs : Small t) (b : Bool) (i : U32) (n : wire.Name)
    (i1 : U8) (v v1 : alloc.vec.Vec wire.Vector) (s : Side) (pk : alloc.sync.Arc packed.routes.Packing)
    (nm : alloc.vec.Vec U8) (place e count o : Usize)
    (he : e.val ≤ (allParties t).length) (ho : o.val ≤ e.val) (room : count.val + (e.val - o.val) ≤ Usize.max) :
    wire.Field.dealt_from_loop i n i1 v v1 s (dealSide t b) pk nm cr place e count o ⦃ r => r.val = count.val +
      ((List.range' o.val (e.val - o.val)).filter fun q => decide (dealsTest t b q place.val)).length ⦄ := by
  unfold wire.Field.dealt_from_loop
  refine loop.spec_decr_nat (fun x => e.val - x.2.val) (fun x => o.val ≤ x.2.val ∧ x.2.val ≤ e.val ∧
    x.1.val + ((List.range' x.2.val (e.val - x.2.val)).filter fun q => decide (dealsTest t b q place.val)).length =
      count.val + ((List.range' o.val (e.val - o.val)).filter fun q => decide (dealsTest t b q place.val)).length ∧
    x.1.val + (e.val - x.2.val) ≤ Usize.max) _ _ _ ?_ ⟨le_rfl, ho, rfl, room⟩
  rintro ⟨k, q⟩ ⟨a1, a2, a3, a4⟩
  unfold wire.Field.dealt_from_loop.body wire.Field.deals
  dsimp only at *
  split
  · rename_i hq
    have hq' : q.val < e.val := hq
    have st := filter_range'_step (fun x => decide (dealsTest t b x place.val)) hq'
    refine spec_bind (spec_mono (quorum_deals_spec gok ht hc hs b q place (by omega))
      (P₁ := fun r => r = decide (dealsTest t b q.val place.val)) fun r hr => by rw [hr]; exact decide_eq_decide.2 Iff.rfl) fun r hr => ?_
    subst hr
    by_cases d : dealsTest t b q.val place.val
    · simp only [d, decide_true, if_true] at st ⊢
      step*
      rw [other1_post] at *
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · simp only [d, decide_false, if_false, Bool.false_eq_true] at st ⊢
      step*
  · rename_i hq
    have hq' : ¬ q.val < e.val := hq
    simp only [spec_ok]
    rw [← a3, show e.val - q.val = 0 by omega]
    simp

theorem filter_length_forall₂ {α β : Type} {R : α → β → Prop} {g : α → Bool} {P : β → Bool} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → (∀ a b, R a b → g a = P b) →
      (l1.filter g).length = (l2.filter P).length
  | _, _, .nil, _ => rfl
  | _, _, .cons (a := a) (b := y) r rs, h => by
    simp only [List.filter_cons]
    rw [h _ _ r]
    split <;> simp [filter_length_forall₂ rs h]

theorem deal_to_side {n : ℕ} {kept : Bool} {c : wire.Field} {b : Bool} (hf : FieldIs t n kept c (.deal b)) :
    c.to = dealSide t b := by
  obtain ⟨-, -, -, -, -, hto⟩ := hf
  rw [hto]; rfl

theorem dealt_to_spec' (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {b : Bool} (hf : FieldIs t n kept c (.deal b)) (p : Usize) (hp : p.val < (allParties t).length) :
    c.dealt_to cr p ⦃ r => r.val = ((Field.deal b : MoulinMajority.Field G).targets t (allParties t)[p.val]).length ⦄ := by
  have hto := deal_to_side hf
  have hle := placesOf_le t (dealSide t b)
  have hlen := placesOf_le_length t (dealSide t b)
  unfold wire.Field.dealt_to
  refine spec_bind (quorum_places_spec hc hs c.to) fun rg ⟨h1, h2⟩ => ?_
  rw [hto] at h1 h2 ⊢
  have hsm : (allParties t).length ≤ Usize.max := by unfold Small at hs; unfold allParties; omega
  refine spec_mono (dealt_to_loop_spec gok ok hc hs b _ _ _ _ _ _ _ _ p rg.end 0#usize rg.start hp (by rw [h1, h2]; omega)
    (by rw [h1, h2]; simp; omega)) fun r e => ?_
  rw [e, h1, h2]
  simp only [Field.targets]
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, Nat.zero_add]
  rw [← dealSide_parties]
  exact filter_length_forall₂ (forall₂_of_map_eq (sideParties_map t (dealSide t b))) fun q y ⟨_, e⟩ => by
    obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact decide_eq_decide.2 (deals_unseeded gok ok b hp hq)

theorem dealt_from_spec' (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {b : Bool} (hf : FieldIs t n kept c (.deal b)) (p : Usize) (hp : p.val < (allParties t).length) :
    c.dealt_from cr p ⦃ r => r.val = ((Field.deal b : MoulinMajority.Field G).sources t (allParties t)[p.val]).length ⦄ := by
  have hto := deal_to_side hf
  have hsend : sideParties t c.from = t.dealers := hf.1
  have hle := placesOf_le t c.from
  have hlen := placesOf_le_length t c.from
  have hsm : (allParties t).length ≤ Usize.max := by unfold Small at hs; unfold allParties; omega
  unfold wire.Field.dealt_from
  refine spec_bind (quorum_places_spec hc hs c.from) fun rg ⟨h1, h2⟩ => ?_
  rw [hto]
  refine spec_mono (dealt_from_loop_spec gok ok hc hs b _ _ _ _ _ _ _ _ p rg.end 0#usize rg.start (by rw [h2]; omega)
    (by rw [h1, h2]; omega) (by rw [h1, h2]; simp; omega)) fun r e => ?_
  rw [e, h1, h2]
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, Nat.zero_add]
  simp only [Field.sources, Field.senders, Bool.false_eq_true, if_false]
  rw [← hsend]
  refine filter_length_forall₂ (forall₂_of_map_eq (sideParties_map t c.from)) fun q y ⟨_, e⟩ => ?_
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [decide_eq_decide]
  simp only [Field.targets, List.mem_filter, decide_eq_true_eq]
  have u := deals_unseeded gok ok b hq hp
  unfold dealsTest
  rw [u]
  exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩

def packedCount (fs : List (MoulinMajority.Field G)) : ℕ := fs.countP isPacked
theorem common_form_loop_spec (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} (cs : Slice wire.Field)
    (fs : List (MoulinMajority.Field G)) (hf : List.Forall₂ (FieldIs t n kept) cs.val fs)
    (hb : ∀ c ∈ cs.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max)
    (hn : piecesCount (fs.flatMap (commonAt t)) + packedCount fs ≤ Usize.max) (form : alloc.vec.Vec wire.Vector) (i : Usize)
    (hi : i.val ≤ cs.val.length) (hform : Shaped form.val ((fs.take i.val).flatMap (commonAt t)))
    (hl : form.val.length ≤ piecesCount ((fs.take i.val).flatMap (commonAt t)) + packedCount (fs.take i.val)) :
    wire.common_form_loop cs cr form i ⦃ r => Shaped r.val (fs.flatMap (commonAt t)) ⦄ := by
  have hlen := hf.length_eq
  unfold wire.common_form_loop
  refine loop.spec_decr_nat (fun x => cs.val.length - x.2.val) (fun x => x.2.val ≤ cs.val.length ∧
    Shaped x.1.val ((fs.take x.2.val).flatMap (commonAt t)) ∧
    x.1.val.length ≤ piecesCount ((fs.take x.2.val).flatMap (commonAt t)) + packedCount (fs.take x.2.val)) _ _ _ ?_ ⟨hi, hform, hl⟩
  rintro ⟨f, k⟩ ⟨a1, a2, le1⟩
  unfold wire.common_form_loop.body
  dsimp only at *
  split
  · rename_i hk
    have hk' : k.val < cs.val.length := by simpa using hk
    have hfk : FieldIs t n kept cs.val[k.val] (fs[k.val]'(hlen ▸ hk')) := List.forall₂_iff_get.1 hf |>.2 _ _ _
    step as ⟨c, hc'⟩
    subst hc'
    refine spec_bind (common_in_spec' hc hs ok hfk (hb _ (List.getElem_mem _))) fun v ⟨hv, le2⟩ => ?_
    have tk : fs.take (k.val + 1) = fs.take k.val ++ [fs[k.val]'(hlen ▸ hk')] := List.take_succ_eq_append_getElem _
    have e : (fs.take (k.val + 1)).flatMap (commonAt t) = (fs.take k.val).flatMap (commonAt t) ++ commonAt t (fs[k.val]'(hlen ▸ hk')) := by
      rw [tk, List.flatMap_append, List.flatMap_singleton]
    have e2 : packedCount (fs.take (k.val + 1)) = packedCount (fs.take k.val) + if isPacked (fs[k.val]'(hlen ▸ hk')) then 1 else 0 := by
      rw [tk, packedCount, List.countP_append, List.countP_singleton]; rfl
    have tot : piecesCount ((fs.take (k.val + 1)).flatMap (commonAt t)) ≤ piecesCount (fs.flatMap (commonAt t)) := by
      conv_rhs => rw [← List.take_append_drop (k.val + 1) fs]
      rw [List.flatMap_append, piecesCount_append]; omega
    have tot2 : packedCount (fs.take (k.val + 1)) ≤ packedCount fs := (List.take_sublist _ _).countP_le
    rw [e, piecesCount_append] at tot
    refine spec_bind (vec_extend_spec f (alloc.vec.Vec.deref v) (by simp [alloc.vec.Vec.deref]; omega)) fun f' hf' => ?_
    step*
    refine ⟨by simp_all, ?_, ?_, by omega⟩
    · rw [i2_post, e, hf']
      simpa [alloc.vec.Vec.deref] using a2.append hv
    · rw [i2_post, e, hf', piecesCount_append, e2]
      simp only [alloc.vec.Vec.deref, List.length_append, Slice.from_val]; omega
  · rename_i hk
    have hk' : ¬ k.val < cs.val.length := by simpa using hk
    simp only [spec_ok]
    rwa [show k.val = fs.length by omega, List.take_length] at a2

theorem common_form_spec' (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} (cs : Slice wire.Field)
    (fs : List (MoulinMajority.Field G)) (hf : List.Forall₂ (FieldIs t n kept) cs.val fs)
    (hb : ∀ c ∈ cs.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max)
    (hn : piecesCount (fs.flatMap (commonAt t)) + packedCount fs ≤ Usize.max) :
    wire.common_form cs cr ⦃ r => Shaped r.val (fs.flatMap (commonAt t)) ⦄ := by
  unfold wire.common_form
  exact common_form_loop_spec hc hs ok cs fs hf hb hn _ 0#usize (by simp) (FormsAre.shaped ⟨[], rfl, by simp⟩) (by simp [alloc.vec.Vec.new])
end Refine.MoulinMajorityFull.Loops
