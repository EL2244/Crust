import Refine.Ogive.Proof.Keygen.Hidden
/-! # Round 3 -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : KeyRun}

def sentTo (φ : Fns) (u : KeyRun) (l : ℕ) : Rime.B 1568 × Rime.Key :=
  let ek := (u.t.entry 2 l).take 1568; φ.rime.enc (fix 1568 ek) (fix 32 (u.draw φ "m" [le 2 l, ek] 32))
def secretTo (φ : Fns) (u : KeyRun) (l : ℕ) : Bytes := pairSecret φ (sentTo φ u l).2.bytes u.t.views[2]! u.i l (sentTo φ u l).1.bytes
def paddedTo (φ : Fns) (u : KeyRun) (l : ℕ) : Bytes := padded φ (secretTo φ u l) (u.dealTo φ l)
theorem private_length (h : IsKeyRun φ x u) (l : ℕ) : ((sentTo φ u l).1.bytes ++ paddedTo φ u l).length ≤ 1728 := by
  have : (u.τ.sent u.i l).length ≤ 5 := h.t.fit.sent_le u.i l
  rw [List.length_append, paddedTo, padded_length, dealTo_length, show (sentTo φ u l).1.bytes.length = 1568 from List.length_ofFn]; omega
theorem send_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : 3 ≤ u.t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ u.τ.N) :
    keygen.KeyGen.send x j ⦃ p => bytes p.mac.val = dealTag φ (secretTo φ u j.val) (paddedTo φ u j.val) ∧
      bytes p.private.val = (sentTo φ u j.val).1.bytes ++ paddedTo φ u j.val ∧ bytes p.key.val = pairKey φ u.τ.form (secretTo φ u j.val) ⦄ := by
  unfold keygen.KeyGen.send
  simp only [lift, bind_tc_ok, terms_eq]
  have l : (u.t.entry 2 j.val).length = 1600 := (h.t.lens 2 (by omega) (by omega)).2 _ hj.1 hj.2
  refine spec_bind (entry_spec h.t 2#usize j (by simp; omega) hj) fun s hs => ?_
  refine spec_bind (slice_to hs _ (by rw [kem_val]; exact (l ▸ by omega : 1568 ≤ (u.t.entry 2 j.val).length))) fun ek he => ?_
  have he : bytes ek.val = (u.t.entry 2 j.val).take 1568 := kem_val ▸ he
  have le : ek.length = 1568 := (length_of he).trans (by simp [l])
  refine spec_bind (draw_spec C h "m") fun f h0 => spec_bind (put_word C h0 j rfl) fun f h1 => ?_
  refine spec_bind (put C h1 he) fun f h2 => spec_bind (secret_spec C h2 _) fun c hc => ?_
  refine spec_bind (encaps_spec C ek c le (by rw [he, fix_take]; exact h.t.valid h3 _ hj.1 hj.2)) fun ⟨ct, k⟩ ⟨k1, k2⟩ => ?_
  have k1 : bytes ct.val = (sentTo φ u j.val).1.bytes := by rw [k1, he, hc]; rfl
  have k2 : bytes k.val = (sentTo φ u j.val).2.bytes := by rw [k2, he, hc]; rfl
  refine spec_bind (second_view h.t h3) fun a ha => spec_bind (pair_secret_spec C k a x.i j (deref_bytes k1)) fun ps hps => ?_
  have hps : bytes ps.val = secretTo φ u j.val := by rw [hps, k2, ha, h.i.1]; rfl
  refine spec_bind (deal_to_spec C h j) fun w hw => spec_bind (padded_spec C ps (deref_bytes hw)) fun y hy => ?_
  have hy : bytes y.val = paddedTo φ u j.val := by rw [hy, hps]; rfl
  refine spec_bind (tag_spec C ps (deref_bytes hy)) fun m hm => ?_
  refine spec_bind (join_bytes (deref_bytes k1) (deref_bytes hy) (by have := private_length h j.val; rw [List.length_append] at this; omega))
    fun v hv => spec_bind (pair_key_spec C h.terms ps) fun w hw => (spec_ok _).2 ⟨hps ▸ hm, hv, hps ▸ hw⟩
theorem send_all_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : 3 ≤ u.t.round) (a b : U16) (ha : a.val = u.i + 1) (hb : b.val = u.τ.N + 1) :
    keygen.KeyGen.send_all x a b ⦃ tags cts keys => bytes tags.val = (u.τ.above u.i).flatMap (fun l => dealTag φ (secretTo φ u l) (paddedTo φ u l)) ∧
      bytes cts.val = (u.τ.above u.i).flatMap (fun l => (sentTo φ u l).1.bytes ++ paddedTo φ u l) ∧
      bytes keys.val = (u.τ.above u.i).flatMap (pairKey φ u.τ.form <| secretTo φ u ·) ⦄ := by
  unfold keygen.KeyGen.send_all keygen.KeyGen.send_all_loop
  have := usize_big; have hT := h.N; have hi := h.i
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  simp only [wiped_new, bind_tc_ok]
  rw [← above_eq ha hb]
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    bytes y.1.val = (List.range' a.val (k - a.val)).flatMap (fun l => dealTag φ (secretTo φ u l) (paddedTo φ u l)) ∧
    bytes y.2.1.val = (List.range' a.val (k - a.val)).flatMap (fun l => (sentTo φ u l).1.bytes ++ paddedTo φ u l) ∧
    bytes y.2.2.val = (List.range' a.val (k - a.val)).flatMap (pairKey φ u.τ.form <| secretTo φ u ·)) _ _ _ _ (by simp) ?_ ?_
  · rintro j it it' ⟨o1, o2, o3⟩ h1 h2 en ⟨a1, a2, a4⟩
    simp only [keygen.KeyGen.send_all_loop.body, en, bind_tc_ok, lift, whole]
    dsimp only at a1 a2 a4
    refine spec_bind (send_spec C h h3 j (by omega)) fun p ⟨p1, p2, p4⟩ => ?_
    have l1 : ((List.range' a.val (j.val - a.val)).flatMap (fun l => dealTag φ (secretTo φ u l) (paddedTo φ u l))).length = 64 * (j.val - a.val) :=
      flat_length fun _ _ _ => HK_length ..
    have l2 : ((List.range' a.val (j.val - a.val)).flatMap (fun l => (sentTo φ u l).1.bytes ++ paddedTo φ u l)).length ≤ 1728 * (j.val - a.val) :=
      flat_le fun _ _ _ => private_length h _
    have l4 : ((List.range' a.val (j.val - a.val)).flatMap (pairKey φ u.τ.form <| secretTo φ u ·)).length = 32 * (j.val - a.val) :=
      flat_length fun _ _ _ => H_length ..
    have := private_length h j.val
    refine spec_bind (extend_bytes a1 (arr_bytes p1) (by rw [l1, arr_length p1]; simp; omega)) fun o1' b1 => ?_
    refine spec_bind (extend_bytes a2 (deref_bytes p2) (by omega)) fun o2' b2 => ?_
    refine spec_bind (extend_bytes a4 (arr_bytes p4) (by rw [l4, arr_length p4]; simp; omega)) fun o3' b3 => ?_
    exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [flat_succ _ h1]; exact b1, by rw [flat_succ _ h1]; exact b2, by rw [flat_succ _ h1]; exact b3⟩)
  · rintro it it' ⟨o1, o2, o3⟩ en ⟨a1, a2, a4⟩
    simp only [keygen.KeyGen.send_all_loop.body, en, bind_tc_ok]
    rw [max_eq_right (by omega)] at a1 a2 a4
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, a4⟩
theorem seed_ids_spec (C : Computes φ) (h : IsKeyRun φ x u) {l : Slice U16} {L : List ℕ} (hl : nats l.val = L) (h5 : L.length ≤ 5) :
    keygen.KeyGen.seed_ids x l ⦃ v => bytes v.val = L.flatMap fun U => seedId φ u.τ.form (u.seedOf φ U) u.t.sid U ⦄ := by
  unfold keygen.KeyGen.seed_ids keygen.KeyGen.seed_ids_loop
  have len U : (seedId φ u.τ.form (u.seedOf φ U) u.t.sid U).length = 64 := by simp [seedId]
  refine list_loop _ (fun U => seedId φ u.τ.form (u.seedOf φ U) u.t.sid U) L _ (by rw [← hl]; simp) _ (x := []) rfl
    (fun m it it' o hm en ho => ?_) fun it it' o en => by unfold nextOf at en; simp only [keygen.KeyGen.seed_ids_loop.body, en, bind_tc_ok]; rfl
  unfold nextOf at en
  simp only [keygen.KeyGen.seed_ids_loop.body, keygen.KeyGen.seed_id, en, bind_tc_ok, whole, lift, terms_eq, bind_assoc_eq]
  refine spec_bind (nats_spec hl m hm) fun c hc => spec_bind (dealt_seed_spec C h c) fun w hw => ?_
  refine spec_bind (seed_id_spec C h.terms _ _ c) fun a ha => ?_
  rw [arr_bytes hw, h.t.sid, hc] at ha
  have : ((L.take m.val).flatMap fun U => seedId φ u.τ.form (u.seedOf φ U) u.t.sid U).length = 64 * (L.take m.val).length :=
    flat_len fun _ _ => len _
  exact spec_bind (extend_bytes rfl (arr_bytes ha) (by rw [ho]; simp only [List.nil_append, this, List.length_take, len]; omega))
    fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
theorem keyId_length (fm k s i j) : (keyId φ fm k s i j).length = 64 := F_length _ _ _ _ (by omega)
theorem pair_ids_spec (C : Computes φ) (h : IsKeyRun φ x u) {f : ℕ → Bytes} (hf : ∀ j, (f j).length = 32) (hu : u.upper = (u.τ.above u.i).flatMap f) :
    keygen.KeyGen.pair_ids x ⦃ v => bytes v.val = keyId φ u.τ.form (rootKey φ u.τ.form (u.root φ)) u.t.sid u.i u.i ++
      (u.τ.above u.i).flatMap fun j => keyId φ u.τ.form (f j) u.t.sid u.i j ⦄ := by
  unfold keygen.KeyGen.pair_ids keygen.KeyGen.own_id keygen.KeyGen.put_pair_ids keygen.KeyGen.put_pair_ids_loop
  have := usize_big; have hT := h.N; have hi := h.i; have := h.terms.N
  simp only [lift, bind_tc_ok, whole, terms_eq, bind_assoc_eq]
  refine spec_bind (own_root_spec C h) fun w hw => spec_bind (root_key_spec C h.terms _) fun k hk => ?_
  refine spec_bind (key_id_spec C h.terms k _ x.i x.i (by omega) (by omega)) fun a ha => spec_bind (vec_bytes (arr_bytes ha)) fun o ho => ?_
  rw [hk, arr_bytes hw, h.t.sid, hi.1] at ho
  step as ⟨i, e1⟩
  step as ⟨i2, e3⟩
  refine spec_mono (append_loop _ (fun j => keyId φ u.τ.form (f j) u.t.sid u.i j) _ _ _ ho (by omega) (fun j it it' o h1 h2 en ho => ?_)
    fun it it' o en => by simp only [keygen.KeyGen.put_pair_ids_loop.body, en, bind_tc_ok]; rfl) fun r hr => ?_
  · simp only [keygen.KeyGen.put_pair_ids_loop.body, keygen.KeyGen.pair_id, en, bind_tc_ok, terms_eq, bind_assoc_eq]
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    have up : bytes x.upper.deref.val = (u.τ.above u.i).flatMap f := hu ▸ deref_bytes h.upper
    have lu : x.upper.deref.val.length = 32 * (u.τ.N - u.i) := (length_of up).trans (flat_length fun j _ _ => hf j)
    refine spec_bind (cut_spec _ _ j4 (by simp only [Slice.length, lu]; simp; omega)) fun key hk => ?_
    have hk : bytes key.val = f j.val := by
      rw [hk, up, show j4.val = 32 * (j.val - (u.i + 1)) by omega]
      refine (part_flat (fun j _ => hf j) (by simp [Terms.above]; omega)).trans (congrArg f ?_)
      simp [Terms.above]; omega
    refine spec_bind (key_id_spec C h.terms key _ x.i j (by omega) (by omega)) fun d hd => ?_
    rw [hk, h.t.sid, hi.1] at hd
    have : ((List.range' i.val (j.val - i.val)).flatMap fun j => keyId φ u.τ.form (f j) u.t.sid u.i j).length = 64 * (j.val - i.val) :=
      flat_length fun _ _ _ => keyId_length ..
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_bytes rfl (arr_bytes hd) (by rw [ho, List.length_append, this, keyId_length, keyId_length]; omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, ho'⟩
  · rw [hr, above_eq (u := u) (by omega) (by omega)]
theorem identifiers_spec (C : Computes φ) (h : IsKeyRun φ x u) {f : ℕ → Bytes} (hf : ∀ j, (f j).length = 32)
    (hu : u.upper = (u.τ.above u.i).flatMap f) : keygen.KeyGen.identifiers x ⦃ v => v.val.length ≤ 2 ^ 12 ∧ bytes v.val =
      if u.τ.form = .three then (u.τ.dealt u.i).flatMap fun U => seedId φ u.τ.form (u.seedOf φ U) u.t.sid U
      else keyId φ u.τ.form (rootKey φ u.τ.form (u.root φ)) u.t.sid u.i u.i ++
        (u.τ.above u.i).flatMap fun j => keyId φ u.τ.form (f j) u.t.sid u.i j ⦄ := by
  unfold keygen.KeyGen.identifiers
  have hT := h.N; have d5 := h.t.fit.dealt_le u.i
  simp only [terms_eq, seeded_eq h.terms, bind_tc_ok]
  split <;> rename_i c
  · rw [if_pos (of_decide_eq_true c)]
    refine spec_bind (own_dealt_spec h) fun v hv => spec_mono (seed_ids_spec C h (deref_nats hv) d5) fun r hr => ⟨?_, hr⟩
    rw [length_of hr, flat_len (m := 64) fun _ _ => by simp [seedId]]; exact (Nat.mul_le_mul_left _ d5).trans (by norm_num)
  · rw [if_neg fun e => c (decide_eq_true e)]
    refine spec_mono (pair_ids_spec C h hf hu) fun r hr => ⟨?_, hr⟩
    rw [length_of hr, List.length_append, keyId_length, Terms.above, flat_length (m := 64) fun _ _ _ => keyId_length ..]; omega
theorem third_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : u.t.round = 3) : keygen.KeyGen.third x ⦃ r x' =>
    Gave (fun m z => IsKeying (Waits φ) (.Round x' m) z) r (u.third φ) ⦄ := by
  unfold keygen.KeyGen.third KeyRun.third
  have := usize_big; have hT := h.N; have hi := h.i; have := h.terms.N
  simp only [terms_eq, bind_tc_ok]
  step as ⟨i, e1⟩
  step as ⟨i2, e3⟩
  refine spec_bind (send_all_spec C h h3.ge i i2 (by omega) (by omega)) fun ⟨tags, cts, keys⟩ ⟨a1, a2, a4⟩ => ?_
  have h' (mine : alloc.vec.Vec U8) : IsKeyRun φ { x with upper := keys, mine := mine }
      { u with upper := (u.τ.above u.i).flatMap (pairKey φ u.τ.form <| secretTo φ u ·), mine := bytes mine.val } :=
    { h with upper := a4, mine := rfl }
  refine spec_bind (hidden_images_spec C (h' x.mine) h3.ge) fun y hy => ?_
  have hy : Gave (fun v z => Same v z ∧ z.length = u.τ.hiddenLen u.i) y (u.hidden φ) := hy
  rcases hy.cases with ⟨y, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 rfl))
  refine then_ok (spec_bind (identifiers_spec C (h' x.mine) (f := (pairKey φ u.τ.form <| secretTo φ u ·)) (fun _ => H_length ..) rfl)
    fun ids ⟨b2, b1⟩ => ?_)
  have l1 : ((u.τ.above u.i).flatMap fun l => dealTag φ (secretTo φ u l) (paddedTo φ u l)).length = 64 * (u.τ.N - u.i) :=
    flat_length fun _ _ _ => HK_length ..
  have l2 := length_of b1
  refine spec_bind (join_bytes (deref_bytes a1) (deref_bytes b1) (by omega)) fun v1 c1 => ?_
  have l3 := length_of c1
  rw [List.length_append] at l3
  have l4 : z.length ≤ 25000 := by have := h.t.fit.dealt_le u.i; have := hidden_cases u.τ u.i; have := hz.2; dsimp only [KeyRun.τ] at *; omega
  refine spec_bind (join_bytes (deref_bytes rfl) (deref_bytes hz.1) (by rw [bytes_length]; omega)) fun v2 c2 => ?_
  have l5 := length_of c2
  have l6 : ((u.τ.above u.i).flatMap fun l => (sentTo φ u l).1.bytes ++ paddedTo φ u l).length ≤ 1728 * (u.τ.N - u.i) :=
    flat_le fun _ _ _ => private_length h _
  rw [List.length_append, bytes_length] at l5
  refine spec_bind (join_bytes (deref_bytes rfl) (deref_bytes a2) (by rw [bytes_length]; omega)) fun m c3 => ?_
  rw [c1] at c2
  have := h' v2
  rw [c2] at this c3
  exact (spec_ok _).2 ⟨⟨this, h3.trans_le (by omega), fun _ => flat_length fun _ _ _ => H_length ..⟩, c3⟩
end Refine.Ogive.Keygen
