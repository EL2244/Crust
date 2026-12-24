import Refine.MoulinHelped.Proof.Channel.Draw
import Refine.MoulinHelped.Proof.Short.Flow
import Refine.MoulinHelped.Proof.Short.Gap
import Refine.MoulinHelped.Proof.Short.Math
import Refine.MoulinHelped.Proof.Sign.Lists
import Refine.MoulinHelped.Proof.Tags.Small
open Common Refine.Helped.Sign Refine.Moulin Moulin MoulinMajority MoulinHelped MoulinHelped.MacField
/-! # Rows of values, weights and pads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {n : ℕ} {x : ℕ → ZMod m}

theorem holds_p {l : List U64} {f : ℕ → Fp} : Tags.Holds fpLaws l n f ↔ Sign.Tab l n f :=
  ⟨fun h => ⟨h.1, fun i hi => by rw [← (h.2 i (h.1 ▸ hi)).2]; exact (ZMod.val_natCast_of_lt (h.2 i (h.1 ▸ hi)).1).symm⟩,
    fun h => ⟨h.1, fun i _ => Fips.okp_of (h.2 i _)⟩⟩
theorem holds_q {l : List U32} {f : ℕ → Fq} : Tags.Holds fqLaws l n f ↔ Sign.Tab l n f :=
  ⟨fun h => ⟨h.1, fun i hi => by rw [← (h.2 i (h.1 ▸ hi)).2]; exact (ZMod.val_natCast_of_lt (h.2 i (h.1 ▸ hi)).1).symm⟩,
    fun h => ⟨h.1, fun i _ => Fips.ok_of (h.2 i _)⟩⟩
theorem holds_in {b : Bool} {L : Laws I (modulus b)} {l : List F} {z : Vals} : Tags.Holds L l n (fun i => half b (z i)) ↔ HoldsIn L b l n z := by
  rw [holdsIn_iff]
  refine ⟨fun h => ⟨h.goods, List.ext_getElem (by simp [h.1]) fun i h1 _ => by simpa using (h.2 i (by simpa [h.1] using h1)).2⟩, fun ⟨g, e⟩ => ?_⟩
  have len : l.length = n := by simpa using congrArg List.length e
  exact ⟨len, fun i hi => ⟨g _ (List.getElem_mem _), by simpa [hi, len ▸ hi] using congrArg (·[i]?) e⟩⟩
theorem wp_of {l : List U64} {f : ℕ → Fp} (h : Tags.Holds fpLaws l n f) : Wp l n f := ⟨h.1, fun i hi => h.2 i (h.1 ▸ hi)⟩
theorem holdsQ_of {l : List U32} {z : Vals} (h : Tags.Holds fqLaws l n fun i => (z i).2) : HoldsQ l n z := Sign.holdsQ_tab.2 (holds_q.1 h)
theorem deref {v : alloc.vec.Vec F} (h : Tags.Holds L v.val n x) : Tags.Holds L v.deref.val n x := by rwa [deref_val]
theorem holds_set {l : List F} {y : ℕ → ZMod m} (h : Tags.Holds L l n x) {i : ℕ} {a : F} (e : L.good a ∧ L.val a = y i)
    (r : ∀ j < n, j ≠ i → x j = y j) : Tags.Holds L (l.set i a) n y :=
  ⟨by simp [h.1], fun j hj => by
    rw [List.getElem_set]; split
    · subst_vars; exact e
    · exact r j hj (Ne.symm ‹_›) ▸ h.2 j hj⟩
theorem slice_at {s : Slice F} (h : Tags.Holds L s.val n x) (i : Usize) (hi : i.val < n) : s.index_usize i ⦃ a => L.good a ∧ L.val a = x i.val ⦄ := by
  have := h.1
  step as ⟨a, e⟩
  exact e ▸ h.2 _ hi
theorem vec_at {v : alloc.vec.Vec F} (h : Tags.Holds L v.val n x) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i ⦃ a => L.good a ∧ L.val a = x i.val ⦄ := by
  have := h.1
  step as ⟨a, e⟩
  exact e ▸ h.2 _ hi
theorem vec_from {v : alloc.vec.Vec F} (h : Tags.Holds L v.val n x) (a : Usize) (ha : a.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F) v ⟨a⟩ ⦃ s => Tags.Holds L s.val (n - a.val) fun i => x (a.val + i) ⦄ := by
  have := h.1
  step as ⟨s, e⟩
  exact e ▸ h.drop _ ha
theorem holds_slice {l : List F} (h : Tags.Holds L l n x) {a b k : ℕ} (e : b = a + k) (hb : b ≤ n) : Tags.Holds L (l.slice a b) k fun i => x (a + i) := by
  rw [List.slice, show b - a = k by omega]; exact (h.drop a (by omega)).take k (by omega)
theorem holds_zero {z : F} (hz : L.good z ∧ L.val z = 0) (n : ℕ) : Tags.Holds L (List.replicate n z) n fun _ => 0 :=
  ⟨by simp, fun _ _ => by simpa using hz⟩
theorem zero_p : fpLaws.good field.Fp.ZERO ∧ fpLaws.val field.Fp.ZERO = 0 := by unfold field.Fp.ZERO; exact ⟨by show _ < _; decide, by simp [fpOf]⟩
theorem zero_q : fqLaws.good field.Fq.ZERO ∧ fqLaws.val field.Fq.ZERO = 0 := by unfold field.Fq.ZERO; exact ⟨by show _ < _; decide, by simp [fqOf]⟩
theorem unc {α β γ : Type} (f : α → β → γ) (x : α × β) : Std.uncurry f x = f x.1 x.2 := uncurry_apply_pair ..
theorem deal_none : deal.none = ok (alloc.vec.Vec.new U64, alloc.vec.Vec.new U32) := by simp only [deal.none, secret_new, bind_tc_ok]

/-- add appends the sums of two rows. -/
theorem add_spec (out : alloc.vec.Vec F) {a c : Slice F} {k : ℕ} {y z : ℕ → ZMod m} (ho : Tags.Holds L out.val n x) (ha : Tags.Holds L a.val k y)
    (hc : Tags.Holds L c.val k z) (e : ∀ i < k, x (n + i) = y i + z i) (hn : n + k ≤ 2 ^ 30) :
    short.add I out a c ⦃ r => Tags.Holds L (show alloc.vec.Vec F from r).val (n + k) x ⦄ := by
  unfold short.add short.add_loop
  have la : a.len.val = k := by simpa using ha.1
  refine index_loop _ (fun p (r : alloc.vec.Vec F) => Tags.Holds L r.val (n + p) x) _ _ _ _ (by simp) ho ?_ ?_
  · intro p it it' r hp u J
    simp only [short.add_loop.body, u, bind_tc_ok]
    exact spec_bind (slice_at ha p (by omega)) fun s hs => spec_bind (slice_at hc p (by omega)) fun t ht => spec_bind (L.add s t hs.1 ht.1) fun w hw =>
      spec_bind (Tags.push_spec _ r w (by rw [J.1]; scalar_tac)) fun r' er => (spec_ok _).2
        ⟨_, rfl, er ▸ J.push ⟨hw.1, by rw [hw.2, hs.2, ht.2, e _ (by omega)]⟩⟩
  · intro it it' r u J
    simp only [short.add_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ J⟩

variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G}
/-- The weight of a party among the parties s, and 0 at the follower. -/
def weightAs (role : Role) (s : Finset (Party G)) (i : Party G) : Twin := if role = .follower then 0 else weightIn s i
/-- weigh multiplies each value by the weight. -/
theorem weigh_spec {b : Bool} {L : Laws I (modulus b)} {x} (h : ChannelIs role early skew ch H) {ps : Slice Usize} {ls : List (Party G)}
    (nd : ls.Nodup) (hs : ls ⊆ H.l.task.partyList) (e : nats ps.val = placesOf H.l.task ls) {v : Slice F} (hv : Tags.Holds L v.val n x) :
    deposit.weigh I ch.group ps ch.me v ⦃ r => Tags.Holds L r.val n fun i => half b (weightAs role ls.toFinset H.l.party) * x i ⦄ := by
  unfold deposit.weigh deposit.weigh_loop
  have w : group.Group.weight I ch.group ps ch.me ⦃ r => L.good r ∧ L.val r = half b (weightAs role ls.toFinset H.l.party) ⦄ := by
    unfold weightAs
    split
    · rw [map_zero]
      exact GroupIs.weight_out L (by rw [e, h.me, if_pos ‹_›]; exact size_not_mem fun _ a => List.mem_append_left _ (hs a))
    · exact h.group.weight_spec L nd (.inl hs) e h.member (h.me_eq ‹_›)
  refine spec_bind w fun w hw => ?_
  have lv : v.len.val = n := by simpa using hv.1
  refine index_loop _ (fun p (r : Slice F) => Tags.Holds L r.val n fun i => if i < p then L.val w * x i else x i) _ _ _ _ (by simp)
    (hv.congr (by simp)) ?_ ?_
  · intro p it it' r hp u J
    have := J.1
    simp only [deposit.weigh_loop.body, u, bind_tc_ok]
    refine spec_bind (slice_at J p (by omega)) fun s hs => spec_bind (L.mul w s hw.1 hs.1) fun t ht => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, Slice.set_val_eq]
    exact holds_set J ⟨ht.1, by rw [ht.2, hs.2]; simp⟩ fun j _ c => by simp only [show j < p.val + 1 ↔ j < p.val by omega]
  · intro it it' r u J
    simp only [deposit.weigh_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun i hi => by rw [if_pos (by omega), hw.2]⟩
/-- padded adds the pad of the round. -/
theorem padded_spec {b : Bool} {L : Laws I (modulus b)} {z : Vals} (S : Side L b) (h : ChannelIs .live early skew ch H) (hK : H.Keyed)
    (hm : H.l.party ∈ H.l.task.signers) {cx : Array U8 64#usize} (hx : bytes cx.val = H.context) {ps : Slice Usize} (e : nats ps.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·)))
    {v : alloc.vec.Vec F} (hv : HoldsIn L b v.val n z) (hn : n ≤ 2 ^ 21) : short.padded (X := X.ext) I ch cx ps v ⦃ r =>
      HoldsIn L b (show alloc.vec.Vec F from r).val n (z + H.padsAt X) ⦄ := by
  unfold short.padded
  erw [secret_deref_mut, bind_tc_ok]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  exact spec_bind (h.mask_holds hK S H.l.task.keepers_old hm hx e hv hn) fun r hr => (spec_ok _).2 hr

/-- Element i of a row, in F4 and in F8. -/
theorem read4 {s : Slice U64} {z : Vals} (h : Tags.Holds fpLaws s.val n fun k => (z k).1) (i : Usize) (hi : 4 * i.val + 4 ≤ n) :
    field.F4.Insts.Moulin_coreFieldElementFp.read s i ⦃ r => F4Ok r ∧ f4Of r = (MacField.element z i.val).1 ⦄ :=
  spec_mono (f4ElemLaws.read s i (h.1 ▸ hi) h.goods) fun r ⟨g, c⟩ => ⟨g, f4_ext fun k => (c k).trans (((h.2 _ (by omega)).2).trans
    (congrFun (Small.vals4.apply_symm_apply fun c => (z (4 * i.val + c)).1) k).symm)⟩
theorem read8 {s : Slice U32} {z : Vals} (h : Tags.Holds fqLaws s.val n fun k => (z k).2) (i : Usize) (hi : 8 * i.val + 8 ≤ n) :
    field.F8.Insts.Moulin_coreFieldElementFq.read s i ⦃ r => F8Ok r ∧ f8Of r = (MacField.element z i.val).2 ⦄ := read8_spec (holdsQ_of h) i hi
theorem values4 {r : field.F4} (g : F4Ok r) : Tags.Holds fpLaws (Array.to_slice r).val 4 (nth (Small.vals4 (f4Of r))) := by
  rw [Array.val_to_slice]; exact ⟨by simp, fun i hi => ⟨g ⟨i, hi⟩, by rw [nth, dif_pos hi, vals4_f4Of]; rfl⟩⟩
theorem values8 {r : field.F8} (g : F8Ok r) : Tags.Holds fqLaws (Array.to_slice r).val 8 (nth (Small.vals8 (f8Of r))) := by
  rw [Array.val_to_slice]; exact ⟨by simp, fun i hi => ⟨g ⟨i, hi⟩, by rw [nth, dif_pos hi, vals8_f8Of]; rfl⟩⟩
theorem inRow_p {l : List ℕ} {w : ℕ × ℕ} {y : ℕ → Vals} {i k : ℕ} (hi : i < l.length) (hk : k < w.1) : (inRow l w y (w.1 * i + k)).1 = (y l[i] k).1 :=
  (if_pos (by show _ < w.1 * _; nlinarith)).trans (byAttempt_at (x := fun τ g => (y τ g).1) hi hk)
theorem inRow_q {l : List ℕ} {w : ℕ × ℕ} {y : ℕ → Vals} {i k : ℕ} (hi : i < l.length) (hk : k < w.2) : (inRow l w y (w.2 * i + k)).2 = (y l[i] k).2 :=
  (if_pos (by show _ < w.2 * _; nlinarith)).trans (byAttempt_at (x := fun τ g => (y τ g).2) hi hk)
end Refine.Helped.Short
