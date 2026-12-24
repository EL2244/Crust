import Refine.RimeEarned.Proof.FixedSet.Keygen.Run
/-! # The search for a piece, and round 3 -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : Run}

/-! ## The search -/
/-- v holds a piece that passes line 1 of the key check. -/
def Found (ρ : Row) (v : alloc.vec.Vec SignedPoly) (X : ℕ → ℤ) : Prop := 
  Holds (ρ.l + ρ.k) v.val X ∧ Within (256 * (ρ.l + ρ.k)) (2 ^ 19) X ∧ FixedSet.Short ρ X
theorem try_draw_spec (C : Computes φ) (h : IsRun φ x u) {s} (hs : piece.shape x.run.d.row = ok s) {key} (hk : bytes key.val = u.key φ) (r : U8) :
    keygen.KeyGen.try_draw x s key r ⦃ y => let z := piece φ u.t.d.ρ (u.key φ) u.t.sid u.U r.val
      (y.ended = true ↔ ∀ X ∈ z, FixedSet.Short u.t.d.ρ X) ∧ if y.ended then Option.Rel (Found u.t.d.ρ) y.found z else y.found = none ⦄ := by
  unfold keygen.KeyGen.try_draw keygen.KeyGen.row
  rw [bind_tc_ok]
  refine spec_bind (set_spec h) fun v hv => ?_
  have hv' := deref_bytes hv.1
  refine spec_bind (piece_draw_spec C h.t.d.row h.t.d.fixed hs key x.run.sid _ r (by
    have := length_of hv'; simp only [Slice.length]; omega)) fun o ho => ?_
  rw [hk, h.t.sid, hv'] at ho
  generalize piece φ u.t.d.ρ (u.key φ) u.t.sid u.U r.val = z at ho
  cases ho with
  | none => exact (spec_ok _).2 ⟨by simp, .none⟩
  | @some w X hw =>
    simp only [bind_tc_ok, ct.open]
    refine spec_bind (norms_spec h.t.d.row _ ((deref_val w).symm ▸ hw.1) hw.2) fun b hb => ?_
    split
    · next c => exact (spec_ok _).2 ⟨by simpa using hb.1 c, .some ⟨hw.1, hw.2, hb.1 c⟩⟩
    · next c => exact (spec_ok _).2 ⟨by simpa using mt hb.2 c, rfl⟩
theorem next_draw_spec (C : Computes φ) (h : IsRun φ x u) {key} (hk : bytes key.val = u.key φ) (a : U8) (ha : a.val ≤ 64) (p : ℕ → Bool)
    (hp : ∀ r, p r = true ↔ ∀ X ∈ piece φ u.t.d.ρ (u.key φ) u.t.sid u.U r, FixedSet.Short u.t.d.ρ X) :
    keygen.KeyGen.next_draw x key a ⦃ r o => ((List.range' a.val (64 - a.val)).find? p = none ∧ o = none) ∨
      (List.range' a.val (64 - a.val)).find? p = some r.val ∧ r.val < 64 ∧
        Option.Rel (Found u.t.d.ρ) o (piece φ u.t.d.ρ (u.key φ) u.t.sid u.U r.val) ⦄ := by
  unfold keygen.KeyGen.next_draw keygen.KeyGen.row keygen.KeyGen.next_draw_loop
  obtain ⟨s, hs⟩ := shape_returns h.t.d.row h.t.d.fixed
  have tries : piece.TRIES.val = 64 := by unfold piece.TRIES; rfl
  simp only [bind_tc_ok, hs]
  refine spec_bind (Pₘ := fun y : U8 × keygen.Try => ((List.range' a.val (64 - a.val)).find? p = none ∧ y.2.found = none) ∨
      (List.range' a.val (64 - a.val)).find? p = some y.1.val ∧ y.1.val < 64 ∧
        Option.Rel (Found u.t.d.ρ) y.2.found (piece φ u.t.d.ρ (u.key φ) u.t.sid u.U y.1.val)) ?_
    fun ⟨r, l⟩ hy => (spec_ok _).2 hy
  refine span_loop steps8 _ (fun k (y : U8 × keygen.Try) => if y.2.ended then (List.range' a.val (k - a.val)).find? p = some y.1.val ∧
      y.1.val < 64 ∧ Option.Rel (Found u.t.d.ρ) y.2.found (piece φ u.t.d.ρ (u.key φ) u.t.sid u.U y.1.val)
    else (List.range' a.val (k - a.val)).find? p = none ∧ y.2.found = none) _ _ _ _ (by simp) ?_ ?_
  · rintro r it it' ⟨k, l⟩ h1 h2 en hy
    simp only [keygen.KeyGen.next_draw_loop.body, en, bind_tc_ok]
    have e : List.range' a.val (r.val + 1 - a.val) = List.range' a.val (r.val - a.val) ++ [r.val] := by simpa using map_succ id h1
    dsimp only at hy
    split
    · next c =>
      rw [if_pos c] at hy
      exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [if_pos c, e, List.find?_append, hy.1]; exact ⟨rfl, hy.2⟩⟩)
    · next c =>
      rw [if_neg c] at hy
      refine spec_bind (try_draw_spec C h hs hk r) fun y ⟨y1, y2⟩ => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [e, List.find?_append, hy.1]
      dsimp only
      split <;> rename_i c
      · rw [if_pos c] at y2; exact ⟨by simp [(hp _).2 (y1.1 c)], by omega, y2⟩
      · rw [if_neg c] at y2; exact ⟨by simpa using mt (hp _).1 (mt y1.2 c), y2⟩
  · rintro it it' ⟨k, l⟩ en hy
    simp only [keygen.KeyGen.next_draw_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [tries, max_eq_right ha] at hy
    dsimp only at hy ⊢
    split at hy
    exacts [.inr hy, .inl hy]
theorem search_spec (C : Computes φ) (h : IsRun φ x u) (h3 : u.t.round = 3) (sm : Small u) (g : Guarded x) (a : U8) (ha : a.val ≤ 64) :
    keygen.KeyGen.search x a ⦃ (Gives (runs φ).next · (u.search φ a.val)) ⦄ := by
  unfold keygen.KeyGen.search keygen.KeyGen.row Run.search
  simp only [bind_tc_ok, whole]
  refine spec_bind (piece_seed_spec C h) fun w hw => spec_bind (set_spec h) fun v hv => ?_
  have hv' := deref_bytes hv.1
  have lv : v.deref.length ≤ 3 := by have := length_of hv'; simp only [Slice.length]; omega
  refine spec_bind (piece_key_spec C h.t.d.row _ _ _ (by simp at lv ⊢; omega)) fun key hk => ?_
  rw [arr_bytes hw, h.t.sid, hv'] at hk
  refine spec_bind (next_draw_spec C h hk a ha _ fun r => decide_eq_true_iff) fun ⟨r, o⟩ ho => ?_
  rcases ho with ⟨e, rfl⟩ | ⟨e, e2, e3⟩ <;> rw [e]
  · exact (spec_ok _).2 rfl
  rw [must_some, ok_bind]
  generalize piece φ u.t.d.ρ (u.key φ) u.t.sid u.U r.val = z at e3
  cases e3 with
  | none => exact (spec_ok _).2 rfl
  | @some y X hy =>
    refine spec_bind (set_spec h) fun v hv => ?_
    have hv' := deref_bytes hv.1
    refine spec_bind (check_label_spec C h.t.d.row _ _ r (by have := length_of hv'; simp only [Slice.length]; omega)) fun l hl => ?_
    rw [h.t.sid, hv'] at hl
    refine spec_bind (sampled_new_spec h.t.d.row _ ((deref_val y).symm ▸ hy.1) hy.2.2 key l) fun s hs => ?_
    obtain ⟨t, ht⟩ := tables_returns
    rw [ht, bind_tc_ok]
    rw [hk, hl] at hs
    exact (spec_ok _).2 ⟨⟨h, h3⟩, ⟨rfl, e2⟩, ⟨hy.1, hy.2.1⟩, hl, hs, ht, sm, g⟩

/-! ## Round 3 -/
def sent (φ : Fns) (u : Run) (j : ℕ) : Bytes × Bytes := let ek := (u.t.entry 2 j).take 1568; φ.enc ek (u.draw φ "m" [le 2 j, ek] 32)
def secretTo (φ : Fns) (u : Run) (j : ℕ) : Bytes := pairSecret φ (sent φ u j).2 u.t.views[2]! u.i j (sent φ u j).1
theorem send_spec (C : Computes φ) (h : IsRun φ x u) (h3 : 3 ≤ u.t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ u.t.d.ρ.T) :
    keygen.KeyGen.send x j ⦃ p => bytes p.mac.val = tag φ (secretTo φ u j.val) ∧ bytes p.ct.val = (sent φ u j.val).1 ∧
      (sent φ u j.val).1.length = 1568 ∧ bytes p.key.val = pairKey φ u.t.d.ρ.P (secretTo φ u j.val) ⦄ := by
  unfold keygen.KeyGen.send keygen.KeyGen.row
  simp only [lift, bind_tc_ok]
  have l : (u.t.entry 2 j.val).length = 1600 := (h.t.lens 2 (by omega) (by omega)).2 _ hj.1 hj.2
  refine spec_bind (entry_spec h.t 2#usize j (by simp; omega) hj) fun s hs => ?_
  refine spec_bind (slice_to hs _ (by rw [kem_val]; exact (l ▸ by omega : 1568 ≤ (u.t.entry 2 j.val).length))) fun ek he => ?_
  have he : bytes ek.val = (u.t.entry 2 j.val).take 1568 := kem_val ▸ he
  have le : ek.length = 1568 := (length_of he).trans (by simp [l])
  refine spec_bind (draw_spec h "m" (by decide) (by decide)) fun f h0 => spec_bind (word_short h0 j rfl) fun f h1 => ?_
  refine spec_bind (part_short h1 he (by simp [l])) fun f h2 => spec_bind (secret_spec C h2.1 _) fun c hc => ?_
  refine spec_bind (C.enc ek c le (he ▸ h.t.valid h3 _ hj.1 hj.2)) fun ⟨ct, k⟩ ⟨lc, hk⟩ => ?_
  have hk : (bytes ct.val, bytes k.val) = sent φ u j.val := by rw [hk, he, hc]; rfl
  have k1 : bytes ct.val = (sent φ u j.val).1 := congrArg Prod.fst hk
  have k2 : bytes k.val = (sent φ u j.val).2 := congrArg Prod.snd hk
  have lc : (sent φ u j.val).1.length = 1568 := (length_of k1).symm.trans lc
  refine spec_bind (views_spec h.t.views.1 2#usize (by have := h.t.views.2; simp; omega)) fun a ha => ?_
  refine spec_bind (pair_secret_spec C k a x.i j (deref_bytes k1) (by omega)) fun ps hps => ?_
  have hps : bytes ps.val = secretTo φ u j.val := by rw [hps, k2, ha, h.i.1]; rfl
  simp only [wipe.Wiped.new, bind_tc_ok]
  exact spec_bind (tag_spec C ps) fun m hm => spec_bind (pair_key_spec C h.t.d.row.set ps) fun w hw => (spec_ok _).2 ⟨hps ▸ hm, k1, lc, hps ▸ hw⟩
theorem send_all_spec (C : Computes φ) (h : IsRun φ x u) (h3 : 3 ≤ u.t.round) (a b : U16) (ha : a.val = u.i + 1) (hb : b.val = u.t.d.ρ.T + 1) :
    keygen.KeyGen.send_all x a b ⦃ tags cts keys => bytes tags.val = u.above.flatMap (tag φ <| secretTo φ u ·) ∧
      bytes cts.val = u.above.flatMap (sent φ u · |>.1) ∧ cts.length ≤ 2 ^ 15 ∧ bytes keys.val = u.above.flatMap (pairKey φ u.t.d.ρ.P <| secretTo φ u ·) ⦄ := by
  unfold keygen.KeyGen.send_all keygen.KeyGen.send_all_loop
  have := usize_big; have hT := h.t.T; have hi := h.i
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  have := kem_val
  step as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  step as ⟨i5, e6⟩
  rw [← above_eq ha hb]
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    bytes y.1.val = (List.range' a.val (k - a.val)).flatMap (tag φ <| secretTo φ u ·) ∧
    bytes y.2.1.val = (List.range' a.val (k - a.val)).flatMap (sent φ u · |>.1) ∧ y.2.1.length ≤ 1568 * (k - a.val) ∧
    bytes y.2.2.val = (List.range' a.val (k - a.val)).flatMap (pairKey φ u.t.d.ρ.P <| secretTo φ u ·)) _ _ _ _ (by simp) ?_ ?_
  · rintro j it it' ⟨o1, o2, o3⟩ h1 h2 en ⟨a1, a2, a3, a4⟩
    simp only [keygen.KeyGen.send_all_loop.body, en, bind_tc_ok, lift, whole]
    dsimp only at a1 a2 a3 a4
    refine spec_bind (send_spec C h h3 j (by omega)) fun p ⟨p1, p2, p3, p4⟩ => ?_
    have l1 : ((List.range' a.val (j.val - a.val)).flatMap (tag φ <| secretTo φ u ·)).length = 64 * (j.val - a.val) :=
      flat_length fun _ _ _ => HK_length ..
    have l4 : ((List.range' a.val (j.val - a.val)).flatMap (pairKey φ u.t.d.ρ.P <| secretTo φ u ·)).length = 32 * (j.val - a.val) :=
      flat_length fun _ _ _ => HR_length ..
    have l2 : o2.val.length = _ := length_of a2
    have a3 : o2.val.length ≤ 1568 * (j.val - a.val) := a3
    refine spec_bind (extend_bytes a1 (arr_bytes p1) (by rw [l1, arr_length p1]; simp; omega)) fun o1' b1 => ?_
    refine spec_bind (extend_bytes a2 (deref_bytes p2) (by omega)) fun o2' b2 => ?_
    refine spec_bind (extend_bytes a4 (arr_bytes p4) (by rw [l4, arr_length p4]; simp; omega)) fun o3' b3 => ?_
    refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [flat_succ _ h1]; exact b1, by rw [flat_succ _ h1]; exact b2, ?_, by rw [flat_succ _ h1]; exact b3⟩)
    have := length_of b2
    rw [List.length_append] at this
    show o2'.val.length ≤ _; omega
  · rintro it it' ⟨o1, o2, o3⟩ en ⟨a1, a2, a3, a4⟩
    simp only [keygen.KeyGen.send_all_loop.body, en, bind_tc_ok]
    rw [max_eq_right (by omega)] at a1 a2 a3 a4
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, a3.trans (by omega), a4⟩
theorem flat_part {f : ℕ → Bytes} {a n m j : ℕ} (h : ∀ j, (f j).length = m) (h1 : a ≤ j) (h2 : j < a + n) :
    part ((List.range' a n).flatMap f) (m * (j - a)) m = f j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt (show k < n by omega)
  rw [show k + l + 1 = k + (l + 1) by omega, ← List.range'_append_1, List.flatMap_append, part,
    List.drop_left' (by rw [flat_length fun j _ _ => h j]; congr 1; omega), List.range'_succ, List.flatMap_cons, List.take_left' (h _)]
theorem identifiers_spec (C : Computes φ) (h : IsRun φ x u) {f : ℕ → Bytes} (hf : ∀ j, (f j).length = 32) (hu : u.upper = u.above.flatMap f) :
    keygen.KeyGen.identifiers x ⦃ v => bytes v.val = keyId φ u.t.d.ρ.P (ownKey φ u.t.d.ρ.P (u.deal φ "root" [0, 0])) u.t.sid u.i u.i ++
      u.above.flatMap (fun j => keyId φ u.t.d.ρ.P (f j) u.t.sid u.i j) ∧ v.length ≤ 2 ^ 12 ⦄ := by
  unfold keygen.KeyGen.identifiers keygen.KeyGen.put_pair_ids keygen.KeyGen.put_pair_ids_loop keygen.KeyGen.row
  have := usize_big; have hT := h.t.T; have hi := h.i
  have lk k i j : (keyId φ u.t.d.ρ.P k u.t.sid i j).length = 64 := by simp [keyId, Fns.block]
  simp only [lift, bind_tc_ok, whole, wipe.Wiped.new]
  refine spec_bind (own_root_spec C h) fun w hw => spec_bind (own_key_spec C _ _ (by simp)) fun k hk => ?_
  refine spec_bind (t_spec h.t.d) fun T0 e0 => ?_
  step as ⟨c1, d1⟩
  step as ⟨c2, d2⟩
  refine spec_bind (key_id_spec C _ k _ x.i x.i (by omega)) fun a ha =>
    spec_bind (extend_bytes (a := alloc.vec.Vec.with_capacity U8 c2) (x := []) rfl (arr_bytes ha) (by rw [arr_length ha]; simp)) fun o ho => ?_
  rw [List.nil_append, hk, arr_bytes hw, h.t.sid, hi.1, h.t.d.row.set] at ho
  step as ⟨i, e1⟩
  refine spec_bind (t_spec h.t.d) fun T e2 => ?_
  step as ⟨i2, e3⟩
  refine spec_bind (append_loop _ (fun j => keyId φ u.t.d.ρ.P (f j) u.t.sid u.i j) _ _ _ ho (by omega) (fun j it it' o h1 h2 en ho => ?_)
    fun it it' o en => by simp only [keygen.KeyGen.put_pair_ids_loop.body, en, bind_tc_ok]; rfl) fun r hr => (spec_ok _).2 ?_
  · simp only [keygen.KeyGen.put_pair_ids_loop.body, en, bind_tc_ok]
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    have up : bytes x.upper.deref.val = u.above.flatMap f := hu ▸ deref_bytes h.upper
    have lu : x.upper.deref.val.length = 32 * (u.t.d.ρ.T - u.i) := (length_of up).trans (flat_length fun j _ _ => hf j)
    refine spec_bind (cut_spec _ _ j4 (by simp only [Slice.length, lu]; simp; omega)) fun key hk => ?_
    have hk : bytes key.val = f j.val := by
      rw [hk, part, bytes_take, bytes_drop, up, show j4.val = 32 * (j.val - (u.i + 1)) by omega]
      exact flat_part hf (by omega) (by omega)
    rw [keygen.KeyGen.row, bind_tc_ok]
    refine spec_bind (key_id_spec C _ key _ x.i j (by omega)) fun d hd => ?_
    rw [hk, h.t.sid, hi.1, h.t.d.row.set] at hd
    have : ((List.range' i.val (j.val - i.val)).flatMap fun j => keyId φ u.t.d.ρ.P (f j) u.t.sid u.i j).length = 64 * (j.val - i.val) :=
      flat_length fun _ _ _ => lk ..
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_bytes rfl (arr_bytes hd) (by rw [ho, List.length_append, this, lk, lk]; omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, ho'⟩
  · refine ⟨by rw [hr, above_eq (u := u) (by omega) (by omega)], (length_of hr).trans_le ?_⟩
    rw [List.length_append, lk, flat_length (m := 64) fun _ _ _ => lk ..]; omega
theorem xor_zero (a b c : Bytes) {n : ℕ} (h : a.length = n) : xorBytes (a ++ b) (List.replicate n 0 ++ c) = a ++ xorBytes b c := by
  subst h
  induction a with
  | nil => rfl
  | cons y a ih =>
    simp only [xorBytes, List.length_cons, List.replicate_succ, List.cons_append, List.zipWith_cons_cons] at ih ⊢
    rw [ih]; simp
theorem matrix_row {y ρ} (h : IsRow y ρ) (rho) : group.matrix y.set rho ⦃ (Gives (IsMatrix · ·) · (matrix ρ.P (bytes rho.val))) ⦄ :=
  h.set ▸ matrix_spec y.set rho
theorem hidden_image_spec (C : Computes φ) (h : IsRun φ x u) (h3 : 3 ≤ u.t.round) (v : Slice SignedPoly) {X}
    (hv : Holds (u.t.d.ρ.l + u.t.d.ρ.k) v.val X) (hX : Within (256 * (u.t.d.ρ.l + u.t.d.ρ.k)) (2 ^ 19) X) :
    keygen.KeyGen.hidden_image x v ⦃ (Gives (fun v z => Same v z ∧ z.length ≤ 6000) · (do
      pure (xorBytes (u.t.imagePad φ u.i (u.opening φ)) (List.replicate 64 0 ++ packQ (image (← matrix u.t.d.ρ.P u.t.rho) X))))) ⦄ := by
  unfold keygen.KeyGen.hidden_image keygen.KeyGen.row
  have := usize_big; have li := imageLen_range h.t.d.row.sizes
  rw [bind_tc_ok]
  refine spec_bind (matrix_row h.t.d.row _) fun r hr => ?_
  rw [h.t.rho] at hr
  refine try_then hr (fun _ => residual_err _) fun m A _ hm => spec_bind (opening_spec C h h3) fun w hw => ?_
  refine spec_bind (image_pad_spec C h.t h3 x.i (deref_bytes hw) (by simp [Run.opening])) fun o ho => ?_
  rw [h.i.1] at ho
  have lo : o.val.length = 64 + imageLen u.t.d.ρ := (length_of ho).trans (by simp [Board.imagePad])
  step as ⟨s, back, b1, b2, b3⟩
  refine spec_bind (image_spec hm v hv hX) fun g hg => ?_
  have lg : g.deref.val.length = imageLen u.t.d.ρ := by rw [deref_val]; exact hg.2
  have ls : s.val.length = imageLen u.t.d.ρ := by rw [b1]; simp; omega
  refine spec_bind (xor_spec s _ (ls.trans lg.symm)) fun y hy => (spec_ok _).2 ?_
  have ly : y.val.length = imageLen u.t.d.ρ := hy.2.trans ls
  have e : bytes (back y).val = xorBytes (u.t.imagePad φ u.i (u.opening φ)) (List.replicate 64 0 ++ packQ (image A X)) := by
    have l64 : ((bytes o.val).take 64).length = 64 := by simp; omega
    rw [← ho, ← List.take_append_drop 64 (bytes o.val)]
    rw [xor_zero _ _ _ l64, b3, ← deref_bytes hg.1, show (bytes o.val).drop 64 = bytes s.val by rw [b1, ← bytes_drop],
      ← hy.1, ← bytes_take, ← bytes_append, Basics.setSlice_fit _ _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
  refine ⟨e, ?_⟩
  rw [xor_length, ← length_of ho]; omega
theorem third_spec (C : Computes φ) (h : IsRun φ x u) (h3 : u.t.round = 3) (sm : Small u) (r : U8) (v : Slice SignedPoly) {X}
    (hv : Holds (u.t.d.ρ.l + u.t.d.ρ.k) v.val X) (hX : Within (256 * (u.t.d.ρ.l + u.t.d.ρ.k)) (2 ^ 19) X) :
    keygen.KeyGen.third x r v ⦃ (Gives (runs φ).next · (u.third φ r.val X)) ⦄ := by
  unfold keygen.KeyGen.third Run.third
  have := usize_big; have hT := h.t.T; have hi := h.i
  step as ⟨i, e1⟩
  refine spec_bind (t_spec h.t.d) fun T e2 => ?_
  step as ⟨i2, e3⟩
  refine spec_bind (send_all_spec C h h3.ge i i2 (by omega) (by omega)) fun ⟨tags, cts, keys⟩ ⟨a1, a2, a3, a4⟩ => ?_
  have h' (mine : alloc.vec.Vec U8) : IsRun φ { x with upper := keys, kept := r, mine := mine }
      { u with upper := u.above.flatMap (pairKey φ u.t.d.ρ.P <| secretTo φ u ·), kept := r.val, mine := bytes mine.val } :=
    { h with upper := a4, kept := rfl, mine := rfl }
  refine spec_bind (identifiers_spec C (h' x.mine) (f := (pairKey φ u.t.d.ρ.P <| secretTo φ u ·)) (fun _ => HR_length ..) rfl)
    fun ids ⟨b1, b2⟩ => ?_
  have l1 : (u.above.flatMap (tag φ <| secretTo φ u ·)).length = 64 * (u.t.d.ρ.T - u.i) := flat_length fun _ _ _ => HK_length ..
  have l2 := length_of b1
  have b2 : ids.val.length ≤ 2 ^ 12 := b2
  refine spec_bind (join_bytes (deref_bytes a1) (deref_bytes b1) (by omega)) fun v1 c1 => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (hidden_image_spec C (h' x.mine) h3.ge v hv hX) fun y hy => ?_
  have l3 := length_of c1
  rw [List.length_append] at l3
  dsimp only at hy ⊢
  cases e : matrix u.t.d.ρ.P u.t.rho <;> rw [e] at hy <;> rcases y with y | w
  · exact hy.elim
  · exact then_err (leave_spec hy)
  swap; · exact hy.elim
  have l4 := hy.2
  refine then_ok (spec_bind (join_bytes (deref_bytes rfl) (deref_bytes hy.1) (by rw [bytes_length]; omega)) fun v2 c2 => ?_)
  have l5 := length_of c2
  have l6 := length_of a2
  have a3 : cts.val.length ≤ 2 ^ 15 := a3
  rw [List.length_append, bytes_length] at l5
  refine spec_bind (join_bytes (deref_bytes rfl) (deref_bytes a2) (by rw [bytes_length]; omega)) fun m c3 => ?_
  rw [c1, ← List.append_assoc] at c2
  have := h' v2
  rw [c2] at this c3
  have lu : (u.above.flatMap (pairKey φ u.t.d.ρ.P <| secretTo φ u ·)).length = 32 * (u.t.d.ρ.T - u.i) := flat_length fun _ _ _ => HR_length ..
  exact spec_bind (hold_spec C ⟨this, h3.trans_le (by omega), fun _ => lu, sm.1, lu.trans_le (by omega),
    (length_of c2).symm.trans_le (by omega)⟩ m c3) fun p hp => (spec_ok _).2 hp
end Refine.RimeEarned.FixedSet.Keygen
