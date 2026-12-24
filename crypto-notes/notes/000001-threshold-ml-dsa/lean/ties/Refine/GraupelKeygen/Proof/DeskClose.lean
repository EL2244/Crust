import Refine.GraupelKeygen.Proof.DeskTake
/-! # src/coordinator.rs: the replies from round 23 on -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open moulin_mpc
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Desk
omit X in theorem owned_get {v : List (alloc.vec.Vec U8)} {n F} (h : owned v = upTo n F) {j} (hj : j < v.length) : bytes v[j].val = F j := by
  have := List.getElem_of_eq h (i := j) (by simpa [owned] using hj)
  simpa [owned] using this
omit X in theorem replies_to (r : coordinator.Replies) {n F} (h : owned r.private.val = upTo n F) (j : Usize) (hj : j.val < n)
    (room : r.common.val.length + (F j).length ≤ Usize.max) : coordinator.Replies.to r j ⦃ y => bytes y.val = bytes r.common.val ++ F j ⦄ := by
  have pl : r.private.val.length = n := by simpa [owned] using congrArg List.length h
  have e := owned_get h (j := j) (by omega)
  have l : r.private.val[j.val].val.length = (F j).length := by rw [← e, bytes_length]
  unfold coordinator.Replies.to
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity])) fun b hb => ?_
  step as ⟨v1, hv1⟩
  refine spec_mono (extend_spec _ _ (by simp [hb, hv1, alloc.vec.Vec.with_capacity]; omega)) fun y hy => ?_
  rw [hy, hb, deref_val, deref_val, hv1, bytes_append, e]; rfl

/-- The point that uploader i sends to place j. -/
def piece (C : Committee) (pts : ℕ → Bytes) (i j : ℕ) : Bytes :=
  ((pts i).drop (pointBytes * ((Finset.range j).filter (C.Travels i)).card)).take pointBytes
omit X in theorem hand_spec (w : Wide) {C : Committee} (hv : 2 ≤ C.T ∧ C.T ≤ C.N ∧ C.N ≤ 128) (P Q : Slice (alloc.vec.Vec U8)) {pts F}
    (hP : owned P.val = upTo C.T pts) (hl : ∀ i < C.T, (pts i).length = pointBytes * (C.N - C.T)) (hQ : owned Q.val = upTo C.N F)
    (hF : ∀ j < C.N, (F j).length ≤ 2 ^ 60) : coordinator.hand P Q ⦃ R => owned R.val = upTo C.N fun j =>
      F j ++ ((List.range C.T).filter (C.Travels · j)).flatMap (piece C pts · j) ⦄ := by
  obtain ⟨T2, TN, N128⟩ := hv
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have pl : P.val.length = C.T := by simpa [owned] using congrArg List.length hP
  have short (a j) (ha : a ≤ 128) : (((List.range a).filter (C.Travels · j)).flatMap (piece C pts · j)).length ≤ 128 * pointBytes :=
    (flatMap_le (B := pointBytes) fun _ _ => List.length_take_le ..).trans
      (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (by simpa using ha)))
  unfold coordinator.hand coordinator.hand_loop0
  refine spec_mono (run_loop _ (fun a (R : Slice (alloc.vec.Vec U8)) => owned R.val = upTo C.N fun j =>
      F j ++ ((List.range a).filter (C.Travels · j)).flatMap (piece C pts · j)) id (by simp) (by simpa using hQ)
    (fun i it it' R _ hi e hR => ?_) fun it it' s e => by simp only [coordinator.hand_loop0.body, e, bind_tc_ok]; rfl)
    fun r ⟨_, h, e⟩ => by simpa [e, pl] using h
  have iT : i.val < C.T := by simpa [pl] using hi
  have rl : R.val.length = C.N := by simpa [owned] using congrArg List.length hR
  simp only [coordinator.hand_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  generalize hG : (fun j => F j ++ ((List.range i.val).filter (C.Travels · j)).flatMap (piece C pts · j)) = G at hR
  have gl (j) (hj : j < C.N) : (G j).length ≤ 2 ^ 61 := by
    have := short i j (by omega); have := hF j hj
    rw [← hG, List.length_append]; simp only [pointBytes] at *; omega
  unfold coordinator.hand_loop0_loop0
  refine spec_bind (run_loop _ (fun m (x : Slice (alloc.vec.Vec U8) × Usize) => x.2.val = ((Finset.range m).filter (C.Travels i)).card ∧
      owned x.1.val = upTo C.N fun j => G j ++ if j < m ∧ C.Travels i j then piece C pts i j else []) (·.1) (by simp)
    ⟨by simp, by simpa using hR⟩ (fun m it it' x _ hm e hx => ?_)
    fun it it' s e => by simp only [coordinator.hand_loop0_loop0.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨S, k⟩ := x
    obtain ⟨hk, hS⟩ := hx
    dsimp only at hk hS
    have mN : m.val < C.N := by simpa [rl] using hm
    have sl : S.val.length = C.N := by simpa [owned] using congrArg List.length hS
    simp only [coordinator.hand_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (travels_spec i m _ _ C (by simp [pl]) (by simp [sl]) (by simp [sl]; omega) (by simp [sl]; omega) (by simp [sl]; omega))
      fun b hb => ?_
    step as ⟨v, hv⟩
    step as ⟨u, back, hu, hback⟩
    have ev : bytes v.val = pts i := hv ▸ owned_get hP (by omega)
    have eu : bytes u.val = G m := by rw [hu, owned_get hS (by omega), if_neg (by omega), List.append_nil]
    have count : ((Finset.range (m.val + 1)).filter (C.Travels i)).card = k.val + if C.Travels i m then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert, hk]; split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have set {z : alloc.vec.Vec U8} (hz : bytes z.val = G m ++ if C.Travels i m then piece C pts i m else []) :
        owned (back z).val = upTo C.N fun j => G j ++ if j < m.val + 1 ∧ C.Travels i j then piece C pts i j else [] := by
      rw [hback, Slice.set_val_eq, owned, List.map_set, ← owned, hS]
      refine List.ext_getElem (by simp) fun a _ _ => ?_
      simp only [List.getElem_set, upTo_getElem]
      split
      · rename_i c; subst c; simp [hz]
      · rename_i c; simp only [show a < m.val + 1 ↔ a < m.val by omega]
    unfold coordinator.hand_one
    cases b
    · have no : ¬ C.Travels i m := by simpa using hb
      simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [count, if_neg no]; rfl, set (by rw [if_neg no, List.append_nil, eu])⟩
    have yes := hb.1 rfl
    have top : k.val + 1 ≤ C.N - C.T := by
      rw [← (travels_count C ⟨by omega, TN⟩ (show i.val < C.N by omega)).2, ← (if_pos yes : (if C.Travels i m then 1 else 0) = 1), ← count]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 mN))
    have vl : v.val.length = 323820 * (C.N - C.T) := by rw [← bytes_length, ev, hl i iT]
    have := Nat.mul_le_mul_left 323820 top
    have := gl m mN
    simp only [if_true, LawfulMonad.bind_assoc]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨a4, ha4⟩
    rw [ha] at ha1; rw [ha3, ha2] at ha4
    refine spec_bind (slice_range v.deref (by omega) (by rw [deref_val]; omega)) fun s hs => ?_
    have es : bytes s.val = piece C pts i m := by
      rw [hs, deref_val, ev, ha1, ha4, piece, ← hk]; congr 1; simp only [pointBytes]; omega
    have sl' : s.val.length ≤ 323820 := by rw [← bytes_length, es]; exact List.length_take_le ..
    refine spec_bind (extend_spec u s (by rw [← bytes_length u.val, eu]; omega)) fun z hz => ?_
    step as ⟨k1, hk1⟩
    exact ⟨_, rfl, by rw [count, if_pos yes]; exact hk1, set (by rw [hz, bytes_append, eu, es, if_pos yes])⟩
  · rintro _ ⟨⟨S, k⟩, ⟨-, hS⟩, rfl⟩
    refine (spec_ok _).2 ⟨_, rfl, hS.trans (upTo_congr fun j hj => ?_)⟩
    rw [← hG, List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
    congr 2
    by_cases c : C.Travels i j <;> simp [c, rl, hj]

theorem close_empty (G : gather.Gather) {n} (h : G.fields.val = []) (hp : PartiesAre G.parties (first n)) :
    gather.Gather.close G (alloc.vec.Vec.new _) ⦃ r => r.1.common.val = [] ∧ owned r.2.val = upTo n fun _ => [] ⦄ := by
  have n128 : n ≤ 128 := by simpa [first] using hp.fine.1
  have big := usize_big
  unfold gather.Gather.close
  refine spec_bind (count_spec hp) fun m hm => ?_
  rw [places_first _ _ (by simp), List.length_range] at hm
  unfold gather.Gather.close_loop0 gather.Gather.close_loop1
  refine spec_bind (push_upTo (fun v : alloc.vec.Vec U8 => bytes v.val) (fun _ => []) _ rfl (fun i it it' s hi e hs => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]; rfl) fun P hP => ?_
  · simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]
    step as ⟨s', hs'⟩
    exact ⟨_, _, rfl, hs', rfl⟩
  refine spec_bind (run_loop _ (fun _ x => x = (G, alloc.vec.Vec.new U8, P)) id (by simp) rfl (fun i _ _ _ _ hi => by simp [h] at hi)
    fun it it' s e => by simp only [gather.Gather.close_loop1.body, e, bind_tc_ok]; rfl) ?_
  rintro _ ⟨_, rfl, rfl⟩
  simp only [id, Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun L : channel.Landed => L.common.val = []) ?_ fun L hL => (spec_ok _).2 ⟨hL, by rw [← hm]; exact hP⟩
  unfold channel.Landed.whole channel.Landed.whole_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (run_loop _ (fun _ _ => True) id (by simp) trivial (fun i _ _ _ _ hi => by simp [h] at hi)
    fun it it' s e => by simp only [channel.Landed.whole_loop.body, e, bind_tc_ok]; rfl) ?_
  rintro ⟨A, B⟩ -
  exact spec_bind (Pₘ := fun _ => True) (by
    simp [moulin_core.secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun _ _ => (spec_ok _).2 rfl

variable {l : coordinator.Late} {g : Open}
theorem summed_spec' (w : Wide) (h : OpenIs l g) (hT : g.com.T ≤ 128) : coordinator.summed l.uploads ⦃ v =>
    bytes v.val = (g.uploads.landed []).common.flatten ∧ v.val.length ≤ 2 ^ 48 ⦄ := by
  have up := h.uploads
  unfold coordinator.summed
  split_ifs at up with d
  · obtain ⟨H, eH, hH⟩ := up
    rw [show l.uploads = some H from eH]
    refine spec_bind (close_one w (many _) ((holds_iff (T := g.com.T) (many _) hT rfl rfl).1 hH)) fun ⟨L, _⟩ hL => ?_
    simp only [Std.uncurry_apply_pair, channel.Landed.all_common, bind_tc_ok]
    exact spec_mono (to_vec_spec _) fun r hr => by rw [hr, deref_val]; exact hL
  · rw [up]
    exact (spec_ok _).2 ⟨by simp [Open.uploads, Gather.landed, Gather.common, no_uploads d, plain, bytes], by simp⟩
/-- The common bytes and the private parts of the fields of all parties. -/
theorem all_spec (w : Wide) (h : OpenIs l g) (none' : g.owing = []) : gather.Gather.close l.all (alloc.vec.Vec.new _) ⦃ r =>
    bytes r.1.common.val = (g.all.landed []).common.flatten ∧ r.1.common.val.length ≤ 2 ^ 60 ∧
    (owned r.2.val = upTo g.com.N fun j => g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f) ∧
      ∀ j < g.com.N, (g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f).length ≤ 2 ^ 60 ⦄ := by
  by_cases c : g.round = 24
  · have e : g.all.fields = [] := by simp [Open.all, c, ofAll]
    refine spec_mono (close_empty l.all (n := g.com.N) (by simpa [e] using h.all.fields.eq) h.all.are) fun r hr => ?_
    simp [hr.1, hr.2, Gather.landed, e]
  · have all : g.all.owing = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj => by
      obtain ⟨a, b⟩ := mem_all.1 hj
      have : j ∈ g.owing := mem_owing.2 ⟨by rwa [if_neg c], by simpa [Open.all, c] using b⟩
      simp [none'] at this
    refine spec_mono (gather_close w h.all all .nil (hands_all g)) fun r ⟨hL, hQ, short⟩ => ?_
    have hc : bytes r.1.common.val = (g.all.landed []).common.flatten := by simpa [Gather.landed] using hL.common
    have hQ' : owned r.2.val = upTo g.com.N fun j => g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f := by
      rw [hQ, show g.all.parties = first g.com.N from rfl, places_first _ _ (by simp)]; rfl
    refine ⟨hc, by rw [← bytes_length, hc]; exact hL.short, hQ', fun j hj => ?_⟩
    have rl : r.2.val.length = g.com.N := by simpa [owned] using congrArg List.length hQ'
    rw [← owned_get hQ' (j := j) (by omega), bytes_length]
    exact short _ (List.getElem_mem _)
end Desk
end Refine.GraupelKeygen
