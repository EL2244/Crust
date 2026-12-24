import Refine.Ogive.Proof.Chain.Open
/-! # The first Flags request -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem forall_at {α β : Type} [Inhabited β] {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {k : ℕ}
    (hk : k < b.length) : ∃ hk' : k < a.length, R a[k] b[k]! := by
  have hl := h.length_eq
  refine ⟨by omega, ?_⟩
  rw [getElem!_pos b k hk]
  exact (List.forall₂_iff_get.1 h).2 k (by omega) hk
omit X in
theorem index_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val] ⦄ := by
  step as ⟨x, hx⟩
  exact hx
omit X in
theorem index_rel {α β : Type} [Inhabited β] {R : α → β → Prop} (v : alloc.vec.Vec α) {b : List β} (h : List.Forall₂ R v.val b)
    (i : Usize) (hi : i.val < b.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => R x b[i.val]! ⦄ := by
  obtain ⟨k, hk⟩ := forall_at h hi
  exact spec_mono (index_at v i k) fun x hx => hx ▸ hk
omit X in
theorem range_at (v : alloc.vec.Vec U8) (a e : Usize) (h : a.val ≤ e.val) (he : e.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := e } ⦃ s =>
      bytes s.val = part (bytes v.val) a.val (e.val - a.val) ∧ s.val.length = e.val - a.val ⦄ := by
  unfold alloc.vec.Vec.index
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, e⟩ v.slice (by scalar_tac) he) fun s hs => ?_
  exact ⟨by rw [hs.1, slice_part, bytes_part]; rfl, hs.2⟩
/-- The list as it stands between the steps of a Flags request. -/
abbrev Mid (τ : Terms) (y : list.List) (l : Listing) : Prop := IsListing τ { y with step := .Tested } { l with last := .tested }

theorem open_chain_spec (hX : Computes φ) {xg g xp p y l} (hg : IsGroup xg g) (hp : IsPool g.τ xp p) (pairs : g.τ.form ≠ .three)
    (link : Array U8 32#usize) (hl : IsListing g.τ y l) (first : l.last = .listed) (coin : alloc.vec.Vec U8) (hc : coin.val.length = 64) :
    chain.open_chain xg xp link y coin ⦃ r y' => Gave (fun v z => Same v z.2 ∧ v.val.length = 64 ∧ Mid g.τ y' z.1 ∧
      z.1.attempts = l.attempts ∧ z.1.done = l.done) r (openChain φ g p (bytes link.val) l (bytes coin.val)) ⦄ := by
  obtain ⟨hv, hpl, hat, hi⟩ := hp.places
  obtain ⟨h4, hr⟩ := four pairs hp.set.2.2
  rw [← hpl] at h4 hr
  have hp4 : p.p < 4 := by rw [← h4]; exact (List.getElem?_eq_some_iff.1 hi).1
  have hi' : p.places[p.p]! = p.i := by rw [List.getElem!_eq_getElem?_getD, hi]; rfl
  have mem (k : ℕ) (hk : k < 4) : 1 ≤ p.places[k]! ∧ p.places[k]! ≤ 16 := hr _ (Rime.Tie.get_mem (by omega))
  have e1 : (xp.at &&& 2#usize).val = 2 * (p.p / 2) := by
    rw [UScalar.val_and, hat]; interval_cases p.p <;> rfl
  have e2 : (xp.at &&& 1#usize).val = p.p % 2 := by
    rw [UScalar.val_and, hat]; interval_cases p.p <;> rfl
  have hfar : y.chain.far.val = [] := by simpa using hl.chain.1.far.trans (hl.far.1 first)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hl.names
  unfold chain.open_chain openChain
  simp only [lift, bind_tc_ok, full, full_mut]
  generalize xp.at &&& 2#usize = f at e1
  have hf : f.val = 0 ∨ f.val = 2 := by omega
  rw [← e1, show 3 - f.val = 2 - f.val + 1 by omega]
  refine spec_bind (index_rel _ hp.links.1 0#usize (by rw [hp.links.2.1, if_neg pairs]; decide)) fun own hG =>
    spec_bind (word_at _ hv f (by omega)) fun a ha => spec_bind (half_spec hX hG _ _) fun u hu =>
    spec_bind (uadd _ _ (by simp; omega)) fun j hj => spec_bind (word_at _ hv j (by simp at hj; omega)) fun b hb =>
    spec_bind (half_spec hX hG _ _) fun w hw => spec_bind (xor_into u w) fun s hs =>
    spec_bind (far_loop hX hg hG hv h4 f hf _ _ hfar _) ?_
  rintro ⟨c, a1⟩ ⟨c1, c2, c3, c4⟩
  replace hj : j.val = f.val + 1 := by simpa using hj
  refine spec_bind (umul _ _ (by simp; omega)) fun i3 h3 => spec_bind (umul _ _ (by simp; omega)) fun i4 h4' =>
    spec_bind (uadd _ _ (by simp at h4' ⊢; omega)) fun i5 h5 =>
    spec_bind (range_at _ _ _ (by simp at *; omega) (by simp at *; omega)) fun t ⟨ht, _⟩ => spec_bind (same_spec _ _) fun ok' hok => ?_
  replace h3 : i3.val = 16 * f.val := by simpa using h3
  replace h5 : i5.val - i3.val = 32 := by simp at h4' h5; omega
  rw [to_slice_val, c4, hs, hu, hw, ha, hb, hj, ht, h5, h3, n3] at hok
  simp only [Nat.add_zero] at hok c3
  subst hok
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, show (0#usize).val = 0 from rfl, decide_eq_true_eq] at *
  split
  next k =>
    rw [need_pos k, step_ok]
    refine spec_bind (opened_spec hX hg _ _) fun d hd => ?_
    rw [deref_val, n3] at hd
    simp only [wiped_new, bind_tc_ok]
    refine spec_bind (mate_loop hX hg hG hv h4 f hf d _ rfl) fun v1 hv1 =>
      spec_bind (start_loop hX hg d c c3 v1 (by rw [← bytes_length, hv1]; simp)) ?_
    rintro ⟨c', v2⟩ ⟨rfl, hv2⟩
    have l2 : v2.val.length = 128 := by rw [← bytes_length, hv2, hv1]; simp [chainStart]
    refine spec_bind (word_at _ hv f (by omega)) fun a' ha' => spec_bind (only_at _ (ha' ▸ mem _ (by omega))) fun sa hsa =>
      spec_bind (uadd _ _ (by simp; omega)) fun j' hj' => spec_bind (word_at _ hv j' (by simp at hj'; omega)) fun b' hb' =>
      spec_bind (only_at _ (hb' ▸ mem _ (by simp at hj'; omega))) fun sb hsb => spec_bind (begin_spec hX _ _ _ _) fun ch hch =>
      spec_bind (umul _ _ (by rw [e2]; simp; omega)) fun k1 hk1 => spec_bind (uadd _ _ (by rw [hk1, e2]; simp; omega)) fun k2 hk2 =>
      spec_bind (range_at _ _ _ (by omega) (by rw [hk2, hk1, e2, l2]; simp; omega)) fun m ⟨hm, lm⟩ =>
      spec_bind (chain_start_spec hX _ _ _) fun st hst =>
      spec_bind (join_spec _ _ (by have := usize_big; simp only [Slice.length, lm, hk2]; simp; omega)) fun out hout => (spec_ok _).2 ?_
    replace hj' : j'.val = f.val + 1 := by simpa using hj'
    replace hk1 : k1.val = 32 * (p.p % 2) := by rw [hk1, e2]; rfl
    replace hk2 : k2.val - k1.val = 32 := by simp at hk2; omega
    rw [hk2] at hm lm
    have em : bytes m.val = p.links[0]!.H φ "mate" [bytes d.val, le 2 p.i] 32 := by
      rw [hm, hk1, hv2, hv1, ← hi']
      rcases Nat.mod_two_eq_zero_or_one p.p with z | z
      · rw [z, show f.val = p.p by omega]; simp [part]
      · rw [z, show f.val + 1 = p.p by omega]; simp [part]
    simp only [step_pure]
    refine ⟨?_, by rw [hout]; simp [lm], ?_, rfl, rfl⟩
    · simp only [Same, hout, bytes_append, to_slice_val, em, hst, hd, hg.terms.form]; rfl
    · refine ⟨⟨n1, n2, n3, n4, rfl, hd, rfl⟩, hl.slots, hl.attempts, hl.done, ⟨hl.stage.1, hl.stage.2.1, by simp⟩,
        ⟨⟨?_, c3, c2 ▸ hl.chain.1.places⟩, hl.chain.2⟩, by simp, fun _ _ => rfl, fun h => absurd h pairs⟩
      simp only [hch, deref_val, hv2, hv1, hd, UScalar.val_or, hsa, hsb, ha', hb', hj', hg.terms.form]
  next k =>
    rw [need_neg k, step_err]
    exact (spec_ok _).2 rfl
end Refine.Ogive.Chain
