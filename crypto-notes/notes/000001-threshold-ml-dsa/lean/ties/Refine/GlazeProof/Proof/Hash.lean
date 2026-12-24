import Refine.GlazeProof.Proof.HashDraws
/-! # Hashes, the transcript and the challenges -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

@[step] theorem grind_spec {T} (t : hash.Transcript) (h : After t.x "glaze-proof/transcript" T) (nonce : U64) (k : U32) (hk : k.val = 12) :
    proof.grind_ok t nonce k ⦃ b => b = true ↔ number (Mldsa.read
      (challenges cshake "glaze-proof/transcript" (T ++ taggedN "nonce" nonce.val) "grind") 0 8) % 2 ^ 12 = 0 ⦄ := by
  unfold proof.grind_ok hash.Transcript.Insts.CoreCloneClone.clone
  step with Mldsa.xof_clone_spec t.x as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step with tag_number ⟨x⟩ s nonce "nonce" (hx ▸ h) (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t2, h2⟩
  step as ⟨s1, hs1⟩
  step with tag_stream t2 s1 "grind" h2 (by rw [hs1]; decide) (by rw [hs1]; simp) as ⟨s2, g⟩
  step as ⟨s3, back, h3, h4⟩
  step with Mldsa.squeeze_spec s2 s3 g as ⟨z, y, e1, e2, e3⟩
  rw [if_neg (fun e => by rw [e] at hk; cases hk)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have n : s3.val.length = 8 := by rw [h3]; simp
  have b : (back y).val = y.val := by
    rw [h4]; simp only [Array.from_slice]
    rw [dif_pos (by rw [e1, n]; rfl)]; simp
  have v2 : i2.val = 2 ^ 12 - 1 := by rw [hi2, hi1, hk]; simp [U64.size, U64.numBits]
  rw [decide_eq_true_iff, UScalar.eq_equiv, hi3, Scalar.and_low v2, le_word _ i hi, b, e2, n]; rfl
@[step] theorem block_digest_spec (su : proof.Setup) (L : Level) (hL : Small L) (h : ParamsIs su.p L) (c : Slice U8) (hc : c.length < 2 ^ 30)
    (root : Digest) (test : Slice field.Fp) (V : List F) (hv : Holds test.val V) :
    proof.block_digest su c root test ⦃ d => used L.hash d =
      digest cshake L "glaze-proof/block-commitment" (encodeString (bytes c.val) ++ used L.hash root ++ elements V) ⦄ := by
  unfold proof.block_digest
  have := hL.hash
  have := h.hash
  step as ⟨s, hs⟩
  step with new_spec' s "glaze-proof/block-commitment" su.p.hash_bytes (by rw [hs]; decide) (by decide) (by rw [hs]; simp) as ⟨k, k1, k2⟩
  step with start_spec k as ⟨x, hx⟩
  step with after_string x c (hx ▸ k1) (by omega) as ⟨x1, t1⟩
  step as ⟨s1, e, _⟩
  step with after_absorb x1 s1 t1 as ⟨x2, t2⟩
  step with after_elements x2 test V t2 hv as ⟨x3, t3⟩
  refine spec_mono (end_spec k x3 L t3 (k2 ▸ h.hash) hL.hash) fun d hd => ?_
  rw [used_of (digest_length ..) hd, head_of e, h.hash, List.nil_append]
theorem block_gamma_runs (su : proof.Setup) (L : Level) (hL : Small L) (h : SetupIs su L) (c : Slice U8) (hc : c.length < 2 ^ 30)
    (root : Digest) : Runs (proof.block_gamma su c root) (matrix (challenges cshake "glaze-proof/block"
      (tagged "context" (bytes c.val) ++ tagged "root" (used L.hash root)) "degree test") L.tests L.nr) fun r x => Rows r.val x := by
  unfold proof.block_gamma pcs.test_challenge
  have := hL.hash
  have := h.p.hash
  refine Runs.step ?_
  step as ⟨s, hs⟩
  refine Runs.step (spec_mono (transcript_new s "glaze-proof/block" (by rw [hs]; decide) (by decide) (by rw [hs]; simp)) fun t ht => ?_)
  refine Runs.step ?_
  step as ⟨s1, hs1⟩
  refine Runs.step (spec_mono (tag_bytes t s1 c "context" ht (by rw [hs1]; decide) (by rw [hs1]; simp) (by omega)) fun t1 ht1 => ?_)
  refine Runs.step ?_
  step as ⟨s2, hs2⟩
  refine Runs.step ?_
  step as ⟨s3, e, n3⟩
  refine Runs.step (spec_mono (tag_bytes t1 s2 s3 "root" ht1 (by rw [hs2]; decide) (by rw [hs2]; simp) (by omega)) fun t2 ht2 => ?_)
  refine Runs.step ?_
  step as ⟨s4, hs4⟩
  refine Runs.step (spec_mono (tag_stream t2 s4 "degree test" ht2 (by rw [hs4]; decide) (by rw [hs4]; simp)) fun s5 g => ?_)
  rw [head_of e, h.p.hash, List.nil_append] at g
  rw [← h.shape.eta, ← h.shape.nr, ← Option.map_id' (x := matrix _ _ _)]
  refine Runs.map (sample_rows_runs s5 g _ _) ?_
  rintro ⟨v, _⟩ y - hv
  exact (spec_ok _).2 hv

/-! ## The statement -/
theorem flatMap_take {α β : Type} (l : List α) (g : α → List β) {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).flatMap g = (l.take i).flatMap g ++ g l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append]; simp
theorem challenge_bytes_spec (c : Std.Array I8 256#usize) :
    proof.challenge_bytes c ⦃ a => bytes a.val = (ints c.val).flatMap fun x => le 1 (x % 2 ^ 8).toNat ⦄ := by
  unfold proof.challenge_bytes proof.challenge_bytes_loop
  refine spec_mono (fill_loop _ (fun j v => byte v = byte (IScalar.hcast .U8 c.val[j]!)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [proof.challenge_bytes_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    exact ⟨v, by rw [hv, hu]; simp_lists, by rw [hy]⟩
  · intro it it' x e
    simp [proof.challenge_bytes_loop.body, e]
  · intro r h
    have one : ∀ x : I8, le 1 (x.val % 2 ^ 8).toNat = [byte (IScalar.hcast .U8 x)] := fun x => by
      rw [← le_one, IScalar.hcast_val_eq]; rfl
    rw [ints, List.flatMap_map]
    simp only [one]
    rw [← List.map_eq_flatMap]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < 256 := by simpa using h1
    have := h.1 j (by simp) hj
    rw [getElem!_pos r.val j (by simpa using hj), getElem!_pos c.val j (by simpa using hj)] at this
    simp [bytes, this]
theorem rotation_bytes_spec (c : Slice I16) (hc : c.length < 2 ^ 30) : proof.rotation_bytes c ⦃ a =>
    bytes a.val = (ints c.val).flatMap (fun x => le 2 (x % 2 ^ 16).toNat) ∧ a.val.length = 2 * c.length ⦄ := by
  unfold proof.rotation_bytes proof.rotation_bytes_loop
  have := @usize_big
  have hc' : c.val.length < 2 ^ 30 := hc
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (a : alloc.vec.Vec U8) => bytes a.val = ((ints c.val).take k).flatMap (fun x => le 2 (x % 2 ^ 16).toNat) ∧
    a.val.length = 2 * k) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' a hi e ⟨h1, h2⟩
    have hi : i.val < c.val.length := by simpa using hi
    simp only [proof.rotation_bytes_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨s, hs⟩
    have ls : s.val.length = 2 := by rw [hs]; simp
    step as ⟨b, hb⟩
    refine ⟨b, rfl, ?_, by rw [hb, List.length_append]; omega⟩
    rw [hb, bytes_append, h1, flatMap_take _ _ (by simpa using hi), hs, to_slice_val, hw, le2, hv, IScalar.hcast_val_eq, hu]
    simp [ints]
  · rintro it it' a e ⟨h1, h2⟩
    simp only [proof.rotation_bytes_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨a, rfl, ?_, by simpa using h2⟩
    rwa [List.take_of_length_le (by simp)] at h1
theorem put_ends_spec (v : alloc.vec.Vec U8) (c : Std.Array U32 63#usize) (hv : v.val.length ≤ 1000) : proof.put_ends v c ⦃ a =>
    bytes a.val = bytes v.val ++ (nats c.val).flatMap (le 4) ∧ a.val.length = v.val.length + 252 ⦄ := by
  unfold proof.put_ends proof.put_ends_loop
  have := @usize_big
  refine index_loop _ (fun k (a : alloc.vec.Vec U8) => bytes a.val = bytes v.val ++ ((nats c.val).take k).flatMap (le 4) ∧
    a.val.length = v.val.length + 4 * k) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro i it it' a hi e ⟨h1, h2⟩
    have hi : i.val < 63 := hi
    simp only [proof.put_ends_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨s, hs⟩
    have ls : s.val.length = 4 := by rw [hs]; simp
    step as ⟨b, hb⟩
    refine ⟨b, rfl, ?_, by rw [hb, List.length_append]; omega⟩
    rw [hb, bytes_append, h1, flatMap_take _ _ (by simpa using hi), hs, to_slice_val, hw, le4, hu, List.append_assoc]
    simp [nats]
  · rintro it it' a e ⟨h1, h2⟩
    simp only [proof.put_ends_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨a, rfl, ?_, h2⟩
    rwa [List.take_of_length_le (by simp)] at h1
theorem bytes_nats (l : List U8) : (nats l).flatMap (le 1) = bytes l := by
  rw [nats, List.flatMap_map]
  simp only [le_one]
  exact List.map_eq_flatMap.symm
set_option maxHeartbeats 1000000 in
theorem absorb_statement_spec {l T} (t : hash.Transcript) (ht : After t.x l T) (p : params.Params) (L : Level) (hL : Small L)
    (h : ParamsIs p L) (st : relation.Statement) (hs : InputOk st) :
    proof.absorb_statement t p st ⦃ y => After y.x l (T ++ statement L (input st)) ⦄ := by
  unfold proof.absorb_statement
  obtain ⟨c, n1, n2, n3, n4, n5⟩ := hs
  have := hL.hash
  have := h.hash
  have hb : p.hash_bytes.val ≤ st.block.to_slice.length := by simp; omega
  simp only [List.mem_append, List.mem_cons] at c
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step with tag_number t s i "lambda" ht (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t1, h1⟩
  step as ⟨s1, hs⟩
  step with tag_bytes t1 s1 st.party "party" h1 (by rw [hs]; decide) (by rw [hs]; simp) (by omega) as ⟨t2, h2⟩
  step as ⟨s2, hs⟩
  step with tag_bytes t2 s2 st.content "content" h2 (by rw [hs]; decide) (by rw [hs]; simp) (by omega) as ⟨t3, h3⟩
  step as ⟨s3, hs⟩
  step with tag_number t3 s3 st.attempt "attempt" h3 (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t4, h4⟩
  step as ⟨s4, hs⟩
  step with challenge_bytes_spec st.challenge as ⟨a, ha⟩
  step as ⟨s5, e5⟩
  step with tag_bytes t4 s4 s5 "challenge" h4 (by rw [hs]; decide) (by rw [hs]; simp) (by rw [e5]; simp) as ⟨t5, h5⟩
  step as ⟨s6, hs⟩
  step with rotation_bytes_spec st.rotation n3 as ⟨v, hv, lv⟩
  step with tag_bytes t5 s6 v.deref "rotation" h5 (by rw [hs]; decide) (by rw [hs]; simp) (by simp; omega) as ⟨t6, h6⟩
  step as ⟨s8, hs⟩
  step as ⟨s9, e9⟩
  step with tag_bytes t6 s8 s9 "shifts" h6 (by rw [hs]; decide) (by rw [hs]; simp) (by rw [e9]; simp) as ⟨t7, h7⟩
  step as ⟨i1, _⟩
  step with put_ends_spec (alloc.vec.Vec.with_capacity U8 i1) st.low (by simp) as ⟨e1, a1, l1⟩
  step with put_ends_spec e1 st.high (by simp at l1; omega) as ⟨e2, a2, l2⟩
  step as ⟨s10, hs⟩
  step with tag_bytes t7 s10 e2.deref "shells" h7 (by rw [hs]; decide) (by rw [hs]; simp) (by simp at l1 ⊢; omega) as ⟨t8, h8⟩
  step as ⟨s12, hs⟩
  step as ⟨s13, e13⟩
  step with tag_fps t8 s12 s13 (st.link_challenge.val.map fp) "link challenge" h8 (by rw [hs]; decide) (by rw [hs]; simp)
    (by rw [e13, to_slice_val]; exact Holds.of fun w m => c w (by simp [m])) as ⟨t9, h9⟩
  step as ⟨s14, hs⟩
  step as ⟨s15, e15⟩
  step with tag_fps t9 s14 s15 [fp st.sent] "sent" h9 (by rw [hs]; decide) (by rw [hs]; simp)
    (by rw [e15]; exact Holds.single (c _ (by simp)) rfl) as ⟨t10, h10⟩
  step as ⟨s16, hs⟩
  step as ⟨s17, e17⟩
  step with tag_fps t10 s16 s17 (st.links.val.map fp) "links" h10 (by rw [hs]; decide) (by rw [hs]; simp)
    (by rw [e17, to_slice_val]; exact Holds.of fun w m => c w (by simp [m])) as ⟨t11, h11⟩
  step as ⟨s18, hs⟩
  step with tag_number t11 s18 st.b_scaled "b" h11 (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t12, h12⟩
  step as ⟨s19, hs⟩
  step as ⟨s20, e20⟩
  step with tag_fps t12 s19 s20 [fp st.half_b2] "half b2" h12 (by rw [hs]; decide) (by rw [hs]; simp)
    (by rw [e20]; exact Holds.single (c _ (by simp)) rfl) as ⟨t13, h13⟩
  step as ⟨s21, hs⟩
  step with tag_number t13 s21 st.multiplier "multiplier" h13 (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t14, h14⟩
  step as ⟨s22, hs⟩
  step with tag_bytes t14 s22 st.block_context "block context" h14 (by rw [hs]; decide) (by rw [hs]; simp) (by omega) as ⟨t15, h15⟩
  step as ⟨s23, hs⟩
  step as ⟨s24, e24, n24⟩
  step with tag_bytes t15 s23 s24 "block" h15 (by rw [hs]; decide) (by rw [hs]; simp) (by omega) as ⟨t16, h16⟩
  step as ⟨s25, hs⟩
  refine spec_mono (tag_fps t16 s25 st.opened (st.opened.val.map fp) "opened" h16 (by rw [hs]; decide) (by rw [hs]; simp)
    (Holds.of fun w m => c w (by simp [m]))) fun y hy => ?_
  have vi : i.val = L.lambda := by rw [hi, ← h.lambda]; simp
  rw [vi, e5, to_slice_val, ha, deref_val, hv, e9, to_slice_val, ← bytes_nats st.shifts.val, deref_val, a2, a1, head_of e24, h.hash] at hy
  simpa only [statement, input, used, List.append_assoc, List.flatMap_append, with_capacity_val, bytes_nil, List.nil_append] using hy
@[step] theorem opening_spec (p : params.Params) (L : Level) (hL : Small L) (h : ParamsIs p L) (st : relation.Statement) (hs : InputOk st)
    (root : Digest) (test post : Slice field.Fp) (A B : List F) (ha : Holds test.val A) (hb : Holds post.val B) :
    proof.opening p st root test post ⦃ t => After t.x "glaze-proof/transcript"
      (statement L (input st) ++ tagged "root" (used L.hash root) ++ taggedF "test" A ++ taggedF "post" B) ⦄ := by
  unfold proof.opening
  have := hL.hash
  have := h.hash
  step as ⟨s, e⟩
  step with transcript_new s "glaze-proof/transcript" (by rw [e]; decide) (by decide) (by rw [e]; simp) as ⟨t, ht⟩
  step with absorb_statement_spec t ht p L hL h st hs as ⟨t1, h1⟩
  step as ⟨s1, e⟩
  step as ⟨s2, e2, n2⟩
  step with tag_bytes t1 s1 s2 "root" h1 (by rw [e]; decide) (by rw [e]; simp) (by omega) as ⟨t2, h2⟩
  step as ⟨s3, e⟩
  step with tag_fps t2 s3 test A "test" h2 (by rw [e]; decide) (by rw [e]; simp) ha as ⟨t3, h3⟩
  step as ⟨s4, e⟩
  refine spec_mono (tag_fps t3 s4 post B "post" h3 (by rw [e]; decide) (by rw [e]; simp) hb) fun y hy => ?_
  rwa [head_of e2, h.hash, List.nil_append] at hy
@[step] theorem absorb_q_spec {l T} (t : hash.Transcript) (h : After t.x l T) (q : Slice Fps) (Q : List (List F)) (hq : Rows q.val Q) :
    proof.absorb_q t q ⦃ y => After y.x l (T ++ Q.flatMap (taggedF "q")) ⦄ := by
  unfold proof.absorb_q proof.absorb_q_loop
  have n := hq.length_eq
  refine index_loop _ (fun k (y : hash.Transcript) => After y.x l (T ++ (Q.take k).flatMap (taggedF "q"))) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < q.val.length := by simpa using hi
    simp only [proof.absorb_q_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step with tag_fps y s v.deref Q[i.val] "q" hy (by rw [hs]; decide) (by rw [hs]; simp)
      (by rw [deref_val, hv]; exact hq.get hi (by omega)) as ⟨z, hz⟩
    exact ⟨z, rfl, by rwa [flatMap_take _ _ (by omega), ← List.append_assoc]⟩
  · intro it it' y e hy
    simp only [proof.absorb_q_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp; omega)] at hy
theorem ternary_spec (c : Std.Array I8 256#usize) : proof.ternary c ⦃ b => b = true ↔ ∀ x ∈ ints c.val, -1 ≤ x ∧ x ≤ 1 ⦄ := by
  unfold proof.ternary proof.ternary_loop
  refine spec_mono (all_loop _ (fun j => -1 ≤ c.val[j]!.val ∧ c.val[j]!.val ≤ 1) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < 256 := hi
    simp only [proof.ternary_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have : u = c.val[i.val]! := by rw [hu]; simp_lists
    rw [← this]
    split
    · rename_i k
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, ← hu]
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      scalar_tac
    · rename_i k
      simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [Bool.and_false, Bool.false_eq_true, false_iff]
      scalar_tac
  · intro it it' x e
    simp [proof.ternary_loop.body, e]
  · intro r h
    rw [h, ints, List.forall_mem_map, List.forall_mem_iff_getElem]
    refine ⟨fun a j hj => ?_, fun a => ⟨rfl, fun j _ hj => ?_⟩⟩
    · have := a.2 j (by simp) (by simpa using hj)
      rwa [getElem!_pos c.val j hj] at this
    · have hj' : j < c.val.length := by simpa using hj
      rw [getElem!_pos c.val j hj']; exact a j hj'
@[step] theorem well_formed_spec (st : relation.Statement) : proof.well_formed st ⦃ b => b = true ↔ WellFormed (input st) ⦄ := by
  have leaf : relation.LEAF ⦃ i => i.val = 1035 ⦄ := by
    unfold relation.LEAF relation.TAIL_LEN
    have : relation.NA.val = 257 := by simp [relation.NA]
    have : relation.A_DIGITS.val = 4 := by simp [relation.A_DIGITS]
    step*
  have na : relation.NA.val = 257 := by simp [relation.NA]
  have g0 : (nats st.shifts.val).getD 0 0 = (st.shifts.val[0]'(by simp)).val := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp [nats]
  have g1 : (nats st.shifts.val).getD 1 0 = (st.shifts.val[1]'(by simp)).val := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp [nats]
  unfold proof.well_formed WellFormed input
  simp only [g0, g1, List.length_map, show ∀ l : List I16, (ints l).length = l.length from ints_length]
  step with leaf as ⟨i1, h1⟩
  split
  swap; · refine (spec_ok _).2 ⟨nofun, fun a => ?_⟩; scalar_tac
  step as ⟨i3, h3⟩
  split
  swap; · refine (spec_ok _).2 ⟨nofun, fun a => ?_⟩; scalar_tac
  step as ⟨i4, h4⟩
  split
  swap; · refine (spec_ok _).2 ⟨nofun, fun a => ?_⟩; scalar_tac
  step as ⟨i5, h5⟩
  split
  swap; · refine (spec_ok _).2 ⟨nofun, fun a => ?_⟩; scalar_tac
  step with ternary_spec st.challenge as ⟨b, hb⟩
  split
  swap; · rename_i k; exact (spec_ok _).2 ⟨nofun, fun a => (k (hb.2 a.2.2.2.2.1)).elim⟩
  rename_i k
  step as ⟨i6, h6⟩
  have v6 : i6.val = 2 ^ 16 := by rw [h6]; simp [U64.size, U64.numBits]
  split
  swap; · refine (spec_ok _).2 ⟨nofun, fun a => ?_⟩; scalar_tac
  step as ⟨i7, h7⟩
  have v7 : i7.val = 2 ^ 20 := by rw [h7]; simp [U64.size, U64.numBits]
  rw [decide_eq_true_iff]
  exact ⟨fun a => ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, hb.1 k, by scalar_tac, by scalar_tac⟩,
    fun a => by scalar_tac⟩
theorem digests : Digests := by
  intro L hL p h c place v x salt hv n1 n2 n3
  have hL := small hL
  unfold proof.leaf_digest
  step as ⟨s, hs⟩
  step with new_spec' s "glaze-proof/attempt-leaf" p.hash_bytes (by rw [hs]; decide) (by decide) (by rw [hs]; simp) as ⟨k, k1, k2⟩
  step with start_spec k as ⟨y, hy⟩
  step with after_string y c (hy ▸ k1) (by omega) as ⟨x1, t1⟩
  step with after_number x1 place t1 as ⟨x2, t2⟩
  step as ⟨i, hi⟩
  step with after_number x2 i t2 as ⟨x3, t3⟩
  step with after_elements x3 v x t3 hv as ⟨x4, t4⟩
  step with after_string x4 salt t4 (by omega) as ⟨x5, t5⟩
  have : i.val = x.length := by rw [hi, usize_cast_u64, ← hv.length]; simp
  rw [this, List.nil_append] at t5
  exact end_spec k x5 L t5 (k2 ▸ h.hash) hL.hash

end Refine.Glaze.Argument
