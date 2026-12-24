import Refine.GyreHelped.Proof.FinishParts
/-! # The coordinator's calls -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow
attribute [-simp] List.ofFn_succ

variable [Wide] {O : Oracles} {P : Setting} {p : key.Public} {x : finish.Session} {s : Session P}

omit [Wide] in
theorem IsSession.facts (h : IsSession x s) : x.signers.val.length = P.T ∧ s.a.S.length = P.T ∧
    Upto x.share.val (3764 + 11 * P.T) (fun c => (s.a.share.flat s.a.S).getD c 0) ∧ IsName x.label x.group x.lane s.a.id ∧
    (x.e.val.length = 308 ↔ s.e ≠ none) ∧ (x.psi.val.length = 1280 ↔ s.psi ≠ none) := by
  have hT : s.a.S.length = P.T := h.share.formed.2.1
  refine ⟨hT ▸ (signers_get h.share.S).1, hT, ?_, h.share.id, ?_, ?_⟩
  · have := h.share.share.upto
    rwa [Share.flat_length, hT] at this
  · have := h.first
    cases e : s.e <;> rw [e] at this
    · simp [this.1]
    · simpa using this.claim.length
  · have := h.second
    cases e : s.psi <;> rw [e] at this
    · simp [this]
    · simpa using this.1.length

theorem sum_one_spec (h : IsSession x s) (rs : Slice (alloc.vec.Vec U8)) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.sum_one rs ⦃ r => Gives (fun v e => Holds v.val (ofFn e)) r (s.sumOne (owned rs.val)) ⦄ := by
  obtain ⟨hT, -, hs, -⟩ := h.facts
  have := sizes
  have wide := Wide.max
  unfold finish.Session.sum_one Session.sumOne
  step with sum_spec x rs key.E_VALUES (by omega) hT sm as ⟨r, hr⟩
  rw [sizes.2.2.1] at hr
  revert hr
  rcases P.sum 308 (owned rs.val) with err | f <;> rcases r with v | err' <;> intro hr <;> simp only [Gives] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  simp only [branch_ok, bind_tc_ok]
  have : finish.Session.sum_one_loop ⟨0#usize, key.E_VALUES⟩ x v ⦃ w => Upto w.val key.E_VALUES.val fun c =>
      f c + (s.a.share.flat s.a.S).getD (2816 + c) 0 ⦄ := by
    unfold finish.Session.sum_one_loop
    refine upto_loop _ _ v (by rw [sizes.2.2.1]; exact hr) ?_ ?_
    · intro i it it' y hi e hl hy
      have := hs.1
      simp only [finish.Session.sum_one_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step with at_e as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨b, hb⟩
      step with add_is (a := a) (by rw [ha, ← getElem!_pos]; exact hy) (hs.at _ hb) as ⟨d, hd⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨d, _, by rwa [h2, h1] at hd, by simp [hback], rfl⟩
    · intro it it' y e
      simp [finish.Session.sum_one_loop.body, e]
  step with this as ⟨w, hw⟩
  rw [sizes.2.2.1] at hw
  have := hw.holds
  simp only [flat_e'] at this
  exact this

theorem sum_two_spec (hp : IsPublic p P) (h : IsSession x s) (rs : Slice (alloc.vec.Vec U8)) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.sum_two p rs ⦃ r => Gives (fun v w => Holds v.1.val (ofFn w.1) ∧ Holds v.2.val (ofFn w.2)) r (s.sumTwo (owned rs.val)) ⦄ := by
  obtain ⟨hT, -, hs, -, he, -⟩ := h.facts
  have := sizes
  have wide := Wide.max
  have := hs.1
  have first := h.first
  unfold finish.Session.sum_two Session.sumTwo
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vec_len_val, sizes, he, not_not]
  revert first
  rcases s.e with _ | e <;> intro first
  · exact (spec_ok _).2 rfl
  simp only [reduceCtorEq, if_false]
  step as ⟨n, hn⟩
  step with sum_spec x rs n (by omega) hT sm as ⟨r, hr⟩
  rw [show n.val = 2816 by omega] at hr
  revert hr
  rcases P.sum 2816 (owned rs.val) with err | f <;> rcases r with v | err' <;> intro hr <;> simp only [Gives] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  simp only [branch_ok, bind_tc_ok]
  have mu : Wrapped.chal H s.mu (Layer.highOfPacked s.a.d e) = s.c e := rfl
  step with ct_spec x.c_hat hp first.challenge as ⟨ct, hct⟩
  have hct := hct.upto_ofFn
  have := hr.1
  have := hct.1
  have one : finish.Session.sum_two_loop0 ⟨0#usize, key.N1⟩ x.share v (alloc.vec.Vec.with_capacity U32 key.N1) ⦃ w =>
      Upto w.val key.N1.val fun c => f c + (s.a.share.flat s.a.S).getD c 0 ⦄ := by
    unfold finish.Session.sum_two_loop0
    refine push_upto _ _ _ rfl ?_ ?_
    · intro i it it' y hi e hl
      simp only [finish.Session.sum_two_loop0.body, e, bind_tc_ok]
      have z : sign.AT_XI.val = 0 := by simp [sign.AT_XI]
      step as ⟨a, ha⟩
      step as ⟨i2, h2⟩
      step as ⟨b, hb⟩
      step with add_is (hr.at _ ha) (hs.at _ hb) as ⟨d, hd⟩
      step as ⟨y', hy'⟩
      exact ⟨d, _, by rwa [h2, z, zero_add] at hd, hy', rfl⟩
    · intro it it' y e
      simp [finish.Session.sum_two_loop0.body, e]
  have two : finish.Session.sum_two_loop1 ⟨0#usize, key.N2⟩ x.share v ct (alloc.vec.Vec.with_capacity U32 key.N2) ⦃ w =>
      Upto w.val key.N2.val fun c => f (1280 + c) + (s.a.share.flat s.a.S).getD (1280 + c) 0 - 16 * (ofFn (scale (s.c e) P.t)).getD c 0 ⦄ := by
    unfold finish.Session.sum_two_loop1
    refine push_upto _ _ _ rfl ?_ ?_
    · intro i it it' y hi e hl
      simp only [finish.Session.sum_two_loop1.body, e, bind_tc_ok]
      have z : sign.AT_X.val = 1280 := by simp [sign.AT_X, sizes]
      step as ⟨i1, h1⟩
      step as ⟨a, ha⟩
      step as ⟨i2, h2⟩
      step as ⟨b, hb⟩
      step with add_is (hr.at _ ha) (hs.at _ hb) as ⟨d, hd⟩
      step as ⟨c, hc⟩
      step with mul_is (is_num (a := 16#u32) 16 rfl) (hct.at _ hc) as ⟨g, hg⟩
      step with sub_is hd hg as ⟨u, hu⟩
      step as ⟨y', hy'⟩
      exact ⟨u, _, by rwa [h2, z, h1, sizes.1] at hu, hy', rfl⟩
    · intro it it' y e
      simp [finish.Session.sum_two_loop1.body, e]
  step with one as ⟨u, hu⟩
  step with two as ⟨w, hw⟩
  rw [sizes.1] at hu
  rw [sizes.2.1] at hw
  have h1 := Upto.holds (n := 5 * 256) hu
  have h2 := Upto.holds (n := 6 * 256) hw
  simp only [flat_xi] at h1
  simp only [flat_x] at h2
  refine ⟨h1, ?_⟩
  convert h2 using 2
  funext i
  simp

theorem locks_spec (h : IsSession x s) (rs : Slice (alloc.vec.Vec U8)) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.locks rs ⦃ r => Gives (fun v w => Holds v.1.val (ofFn w.1) ∧ HoldsF v.2.val (s.a.S.map w.2)) r (s.locks (owned rs.val)) ⦄ := by
  obtain ⟨hT, hS, hs, -, -, he⟩ := h.facts
  have := sizes
  have wide := Wide.max
  have := hs.1
  have hN := P.signers
  unfold finish.Session.locks Session.locks
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vec_len_val, sizes, he, not_not]
  split_ifs
  · exact (spec_ok _).2 rfl
  have lt : x.signers.len.val = P.T := by rw [vec_len_val, hT]
  step as ⟨n0, hn0⟩
  step as ⟨n, hn⟩
  step with sum_spec x rs n (by omega) hT sm as ⟨r, hr⟩
  rw [show n.val = 640 + 11 * P.T by omega] at hr
  revert hr
  rcases P.sum (640 + 11 * P.T) (owned rs.val) with err | f <;> rcases r with v | err' <;> intro hr <;> simp only [Gives] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  simp only [branch_ok, bind_tc_ok]
  have := hr.1
  have one : finish.Session.locks_loop0 ⟨0#usize, key.M_VALUES⟩ x.share v (alloc.vec.Vec.with_capacity U32 key.M_VALUES) ⦃ w =>
      Upto w.val key.M_VALUES.val fun c => f c + (s.a.share.flat s.a.S).getD (3124 + c) 0 ⦄ := by
    unfold finish.Session.locks_loop0
    refine push_upto _ _ _ rfl ?_ ?_
    · intro i it it' y hi e hl
      simp only [finish.Session.locks_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step with at_m as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨b, hb⟩
      step with add_is (hr.at _ ha) (hs.at _ hb) as ⟨d, hd⟩
      step as ⟨y', hy'⟩
      exact ⟨d, _, by rwa [h2, h1] at hd, hy', rfl⟩
    · intro it it' y e
      simp [finish.Session.locks_loop0.body, e]
  let g : Fin P.N → F11 := elemsAt s.a.S f 640 + s.a.share.2.2.2.2
  have two : finish.Session.locks_loop1 ⟨0#usize, x.signers.len⟩ x.share v (alloc.vec.Vec.with_capacity _ x.signers.len) ⦃ w =>
      HoldsF w.val (s.a.S.map g) ⦄ := by
    unfold finish.Session.locks_loop1
    refine index_loop _ (fun k (w : alloc.vec.Vec (extension.Ext 11#usize)) => HoldsF w.val ((s.a.S.take k).map g)) _ _ _ _ (by simp)
      (by simp [HoldsF]) ?_ ?_
    · intro k it it' w hk e hw
      have hk' : k.val < s.a.S.length := by omega
      have lw : w.val.length ≤ k.val := by rw [hw.length_eq, List.length_map, List.length_take]; omega
      simp only [finish.Session.locks_loop1.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step with at_spec v.deref i1 (by rw [deref_val]; exact upto_iff.1 hr) (by simp; omega) as ⟨a, ha⟩
      step as ⟨i2, h2⟩
      step with at_tags as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step with at_spec x.share.deref i4 (by rw [deref_val]; exact h.share.share) (by rw [Share.flat_length]; omega) as ⟨b, hb⟩
      rw [show i4.val = 3764 + 11 * (⟨k.val, hk'⟩ : Fin s.a.S.length).val by simp; omega, flat_tag] at hb
      step with plus_spec ha hb as ⟨c, hc⟩
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw', List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.map_append]
      refine List.rel_append hw (.cons ?_ .nil)
      refine (?_ : _ = g s.a.S[k.val]) ▸ hc
      simp only [g, Pi.add_apply, elemsAt, List.getElem_mem, if_true, h.share.formed.1.idxOf_getElem]
      refine congrArg₂ (· + ·) (congrArg elem (funext fun b => ?_)) rfl
      have := b.2
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, show i1.val = 640 + 11 * k.val by omega]
    · intro it it' w e hw
      simp only [finish.Session.locks_loop1.body, e, bind_tc_ok]
      rw [lt, ← hS, List.take_length] at hw
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  step with one as ⟨u, hu⟩
  step with two as ⟨w, hw⟩
  rw [sizes.2.2.2] at hu
  have h1 := hu.holds
  simp only [flat_m'] at h1
  exact ⟨h1, hw⟩

variable [X : Ext] (hX : Plays X O)
include hX

theorem unlock_spec (h : IsSession x s) (rs : Slice (alloc.vec.Vec U8)) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.unlock rs ⦃ r => Gives (fun v m => Holds v.val (ofFn m)) r (s.unlock O (owned rs.val)) ⦄ := by
  obtain ⟨hT, hS, -⟩ := h.facts
  obtain ⟨-, hg⟩ := signers_get h.share.S
  unfold finish.Session.unlock Session.unlock
  step with locks_spec h rs sm as ⟨r, hr⟩
  revert hr
  rcases s.locks (owned rs.val) with err | f <;> rcases r with ⟨v, l⟩ | err' <;> intro hr <;> simp only [Gives] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨hv, hl⟩ := hr
  have ll : l.val.length = s.a.S.length := by simpa using hl.length_eq
  let G (i : Fin P.N) := unlocking O s.chain i (f.2 i)
  have : finish.Session.unlock_loop0 ⟨0#usize, x.signers.len⟩ x.signers x.chain v l ⦃ w =>
      Holds w.val (ofFn (f.1 - (s.a.S.map G).sum)) ⦄ := by
    unfold finish.Session.unlock_loop0
    refine index_loop _ (fun k w => Holds w.val (ofFn (f.1 - ((s.a.S.take k).map G).sum))) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
    · intro k it it' w hk e hw
      rw [vec_len_val] at hk
      have hk' : k.val < s.a.S.length := by omega
      simp only [finish.Session.unlock_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      have ej : j.val = s.a.S[k.val].val := by rw [← hg _ hk', hj, getElem!_pos x.signers.val _ hk]
      have ea : IsF a (f.2 s.a.S[k.val]) := by
        simpa [ha, IsF] using (List.forall₂_iff_get.1 hl).2 k.val (by omega) (by simpa using hk')
      step with unlocking_spec hX x.chain j a ea as ⟨u, hu⟩
      rw [h.chain, ej] at hu
      have hu := hu.upto_ofFn
      have : finish.Session.unlock_loop0_loop0 ⟨0#usize, key.M_VALUES⟩ w u ⦃ y => Upto y.val key.M_VALUES.val fun c =>
          (ofFn (f.1 - ((s.a.S.take k.val).map G).sum)).getD c 0 - (ofFn (G s.a.S[k.val])).getD c 0 ⦄ := by
        unfold finish.Session.unlock_loop0_loop0
        refine upto_loop _ _ w (by rw [sizes.2.2.2]; exact hw.upto_ofFn) ?_ ?_
        · intro i it it' y hi e hl hy
          have := sizes
          have := hu.1
          simp only [finish.Session.unlock_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          step as ⟨c, hc⟩
          step with sub_is (a := a) (by rw [ha, ← getElem!_pos]; exact hy) (hu.at _ hc) as ⟨d, hd⟩
          step as ⟨_, back, _, hback⟩
          exact ⟨d, _, hd, by simp [hback], rfl⟩
        · intro it it' y e
          simp [finish.Session.unlock_loop0_loop0.body, e]
      step with this as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [sizes.2.2.2] at hy
      convert hy.holds using 2
      funext c
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.map_append, List.sum_append]
      simp [sub_sub, G]
    · intro it it' w e hw
      simp only [finish.Session.unlock_loop0.body, e, bind_tc_ok]
      rw [vec_len_val, hT, ← hS, List.take_length] at hw
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  step with this as ⟨w, hw⟩
  step with unpack_mask_spec w.deref (by rw [deref_val]; exact hw) as ⟨m, hm⟩
  rwa [← List.sum_toFinset _ h.share.formed.1] at hm
end Refine.GyreHelped
