import Refine.Ogive.Proof.Keygen.Relay
import Refine.Ogive.Proof.Recover.Load
/-! # A party's run: its reading, its draws, and rounds 1 and 2 -/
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

structure IsKeyRun (φ : Fns) (x : keygen.KeyGen) (u : KeyRun) : Prop where
  (t : IsBoard φ x.run u.t) (seed : bytes x.seed.val = u.seed) (i : x.i.val = u.i ∧ 1 ≤ u.i ∧ u.i ≤ u.τ.N)
  (root : bytes x.root.val = u.run) (role : bytes x.role.val = u.role) (dz : bytes x.dz.val = u.dz)
  (lower : Same x.lower u.lower ∧ (4 ≤ u.t.round → u.lower.length = 32 * (u.i - 1))) (upper : Same x.upper u.upper)
  (deals : owned x.deals.val = u.deals ∧ (4 ≤ u.t.round → u.deals.length = u.i - 1 ∧
    ∀ j, 1 ≤ j → j < u.i → (u.deals[j - 1]!).length = 32 * (u.τ.sent j u.i).length))
  (mine : Same x.mine u.mine)
/-- A run that waits for a reply. -/
def Waits (φ : Fns) (x : keygen.KeyGen) (u : KeyRun) : Prop :=
  IsKeyRun φ x u ∧ u.t.round ≤ 4 ∧ (3 ≤ u.t.round → u.upper.length = 32 * (u.τ.N - u.i))
variable {x : keygen.KeyGen} {u : KeyRun}
theorem terms_eq (x : keygen.KeyGen) : keygen.KeyGen.terms x = ok x.run.d.terms := rfl
theorem IsKeyRun.terms (h : IsKeyRun φ x u) : IsTerms x.run.d.terms u.τ := h.t.terms
theorem IsKeyRun.N (h : IsKeyRun φ x u) : 3 ≤ u.τ.N ∧ u.τ.N ≤ 16 := h.t.N

theorem pair_secret_spec (C : Computes φ) (key view) (i j : U16) {s : Slice U8} {ct : Bytes} (hs : bytes s.val = ct) :
    keygen.pair_secret key view i j s ⦃ a => bytes a.val = pairSecret φ (bytes key.val) (bytes view.val) i.val j.val ct ⦄ := by
  unfold keygen.pair_secret
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_lit C "pair") fun f h0 => spec_bind (put C h0 (arr_bytes rfl)) fun f h1 => ?_
  refine spec_bind (put C h1 (arr_bytes rfl)) fun f h2 => spec_bind (put_word C h2 i rfl) fun f h3 => ?_
  exact spec_bind (put_word C h3 j rfl) fun f h4 => spec_bind (put C h4 hs) fun f h5 => secret_spec C h5 _
@[simp] theorem padded_length (ps y : Bytes) : (padded φ ps y).length = y.length := by simp [padded]
theorem padded_spec (C : Computes φ) (ps) {s : Slice U8} {b : Bytes} (hs : bytes s.val = b) :
    keygen.padded ps s ⦃ v => bytes v.val = padded φ (bytes ps.val) b ⦄ := by
  unfold keygen.padded
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hk_lit C "pad") fun f h0 => spec_bind (put C h0 (arr_bytes rfl)) fun f h1 => spec_bind (stream_spec C h1 _) fun o ho => ?_
  have lo : o.val.length = s.val.length := (length_of ho).trans (by simp)
  refine spec_bind (xor_spec _ s lo.le) fun r hr => (spec_ok _).2 (hr.2.trans ?_)
  exact congrArg₂ xor (ho.trans (by rw [show s.len.val = _ from length_of hs]; rfl)) hs
theorem tag_spec (C : Computes φ) (ps) {s : Slice U8} {b : Bytes} (hs : bytes s.val = b) :
    keygen.tag ps s ⦃ a => bytes a.val = dealTag φ (bytes ps.val) b ⦄ := by
  unfold keygen.tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_lit C "tag") fun f h0 => spec_bind (put C h0 (arr_bytes rfl)) fun f h1 => ?_
  exact spec_bind (put C h1 hs) fun f h2 => public_spec C h2 _
theorem pair_key_spec (C : Computes φ) {y τ} (h : IsTerms y τ) (ps) : keygen.pair_key y ps ⦃ a => bytes a.val = pairKey φ τ.form (bytes ps.val) ⦄ := by
  unfold keygen.pair_key
  simp only [lift, bind_tc_ok, whole]
  refine spec_bind (hk_lit C "give") fun f h0 => spec_bind (put C h0 (arr_bytes rfl)) fun f h1 => spec_bind (secret_spec C h1 _) fun a ha => ?_
  exact spec_bind (h_of C h.form "dkg/pairkey") fun f h2 => spec_bind (put C h2 (arr_bytes ha)) fun f h3 => secret_spec C h3 _
theorem draw_spec (C : Computes φ) (h : IsKeyRun φ x u) {s : Slice U8} (title : String) (hs : bytes s.val = ascii title := by decide) :
    keygen.KeyGen.draw x s ⦃ f => IsFrame f ("rime/keygen/" ++ "draw") [u.run, u.t.view, ascii title] ⦄ := by
  unfold keygen.KeyGen.draw
  simp only [lift, bind_tc_ok, whole]
  refine spec_bind (hk_lit C "draw") fun f h0 => spec_bind (put C h0 (arr_bytes h.root)) fun f h1 => spec_bind (view_spec h.t) fun a ha => ?_
  exact spec_bind (put C h1 (arr_bytes ha)) fun f h2 => put C h2 hs
theorem deal_spec (C : Computes φ) (h : IsKeyRun φ x u) {s y : Slice U8} (title : String) {b : Bytes} (hy : bytes y.val = b)
    (hs : bytes s.val = ascii title := by decide) :
    keygen.KeyGen.deal x s y ⦃ f => IsFrame f (u.τ.form.head ++ "dkg/draw") [u.role, ascii title, b] ⦄ := by
  unfold keygen.KeyGen.deal
  simp only [lift, bind_tc_ok, whole, terms_eq]
  refine spec_bind (h_of C h.terms.form "dkg/draw") fun f h0 => spec_bind (put C h0 (arr_bytes h.role)) fun f h1 => ?_
  exact spec_bind (put C h1 hs) fun f h2 => put C h2 hy
theorem coin_spec (C : Computes φ) (h : IsKeyRun φ x u) : keygen.KeyGen.coin x ⦃ a => bytes a.val = u.coin φ ⦄ := by
  unfold keygen.KeyGen.coin
  simp only [lift, bind_tc_ok]
  exact spec_bind (deal_spec C h "coin" (b := [0, 0]) (by decide)) fun f hf => secret_spec C hf _
theorem own_root_spec (C : Computes φ) (h : IsKeyRun φ x u) : keygen.KeyGen.own_root x ⦃ a => bytes a.val = u.root φ ⦄ := by
  unfold keygen.KeyGen.own_root
  simp only [lift, bind_tc_ok]
  exact spec_bind (deal_spec C h "root" (b := [0, 0]) (by decide)) fun f hf => secret_spec C hf _
theorem dealt_seed_spec (C : Computes φ) (h : IsKeyRun φ x u) (c : U16) : keygen.KeyGen.dealt_seed x c ⦃ a => bytes a.val = u.seedOf φ c.val ⦄ := by
  unfold keygen.KeyGen.dealt_seed
  simp only [lift, bind_tc_ok]
  exact spec_bind (deal_spec C h "seed" (arr_bytes (u16_to_le c))) fun f hf => secret_spec C hf _
theorem own_dealt_spec (h : IsKeyRun φ x u) : keygen.KeyGen.dealt x ⦃ v => nats v.val = u.τ.dealt u.i ⦄ := by
  unfold keygen.KeyGen.dealt
  rw [terms_eq, bind_tc_ok, ← h.i.1]; exact dealt_spec' h.terms x.i
@[simp] theorem deal_length (title y n) : (u.deal φ title y n).length = n := H_length ..
@[simp] theorem draw_length (title y n) : (u.draw φ title y n).length = n := HK_length ..
@[simp] theorem seedOf_length (U) : (u.seedOf φ U).length = 32 := H_length ..
theorem dealTo_length (l) : (u.dealTo φ l).length = 32 * (u.τ.sent u.i l).length := flat_len fun _ _ => seedOf_length _
theorem dealt_seeds_spec (C : Computes φ) (h : IsKeyRun φ x u) {l : Slice U16} {L : List ℕ} (hl : nats l.val = L) (h5 : L.length ≤ 5) :
    keygen.KeyGen.dealt_seeds x l ⦃ v => bytes v.val = L.flatMap (u.seedOf φ) ⦄ := by
  unfold keygen.KeyGen.dealt_seeds keygen.KeyGen.dealt_seeds_loop
  have := usize_big
  have n : l.len.val = L.length := by rw [← hl]; simp
  step as ⟨i, hi⟩
  simp only [wiped_new, bind_tc_ok]
  refine list_loop _ (u.seedOf φ) L _ n _ (x := []) rfl (fun m it it' o hm en ho => ?_) fun it it' o en => by
    unfold nextOf at en; simp only [keygen.KeyGen.dealt_seeds_loop.body, en, bind_tc_ok]; rfl
  unfold nextOf at en
  simp only [keygen.KeyGen.dealt_seeds_loop.body, en, bind_tc_ok, whole]
  refine spec_bind (nats_spec hl m hm) fun c hc => spec_bind (dealt_seed_spec C h c) fun w hw => ?_
  have : ((L.take m.val).flatMap (u.seedOf φ)).length = 32 * (L.take m.val).length := flat_len fun _ _ => seedOf_length _
  refine spec_bind (extend_bytes rfl (arr_bytes hw) (by rw [ho]; simp only [List.nil_append, this, List.length_take, seedOf_length]; omega))
    fun o' ho' => (spec_ok _).2 ⟨_, rfl, hc ▸ ho'⟩
theorem deal_to_spec (C : Computes φ) (h : IsKeyRun φ x u) (j : U16) : keygen.KeyGen.deal_to x j ⦃ v => bytes v.val = u.dealTo φ j.val ⦄ := by
  unfold keygen.KeyGen.deal_to
  rw [terms_eq, bind_tc_ok]
  refine spec_bind (sent_spec h.terms x.i j) fun v hv => ?_
  rw [h.i.1] at hv
  exact dealt_seeds_spec C h (deref_nats hv) (h.t.fit.sent_le _ _)
theorem opening_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : 3 ≤ u.t.round) : keygen.KeyGen.opening x ⦃ v => bytes v.val = u.opening φ ⦄ := by
  unfold keygen.KeyGen.opening
  have := usize_big
  refine spec_bind (own_dealt_spec h) fun v hv => spec_bind (deals_spec (τ := u.τ) (j := u.i) (by rw [← hv]; simp)) fun d hd => ?_
  have : u.τ.deals u.i ≤ 1 := Nat.min_le_right ..
  simp only [lift, bind_tc_ok]
  refine spec_bind (second_view h.t h3) fun a ha => spec_bind (deal_spec C h "opening" (arr_bytes ha)) fun f hf => ?_
  step as ⟨n, hn⟩
  refine spec_mono (stream_spec C hf n) fun v hv => ?_
  rw [hv, hn, hd]; rfl
/-- The parties above i, as the code counts them. -/
theorem above_eq {a b : U16} (ha : a.val = u.i + 1) (hb : b.val = u.τ.N + 1) : List.range' a.val (b.val - a.val) = u.τ.above u.i := by
  rw [ha, hb, Terms.above]; congr 1; omega

/-! ## Round 1 -/
theorem first_entry_spec (C : Computes φ) (h : IsKeyRun φ x u) : keygen.KeyGen.first_entry x ⦃ v => bytes v.val = u.draw φ "nonce" [] 32 ++
    u.t.coinDigest φ u.i (u.coin φ) ++ (u.τ.above u.i).flatMap fun l => u.t.dealDigest φ u.i l (u.dealTo φ l) ⦄ := by
  unfold keygen.KeyGen.first_entry keygen.KeyGen.put_deal_digests keygen.KeyGen.put_deal_digests_loop
  have hT := h.N; have hi := h.i; have := h.terms.N
  simp only [lift, bind_tc_ok, whole, terms_eq]
  refine spec_bind (draw_spec C h "nonce") fun f hf => spec_bind (public_spec C hf _) fun n hn => ?_
  refine spec_bind (coin_spec C h) fun w hw => spec_bind (coin_digest_spec C h.t.d x.i (arr_bytes hw)) fun a ha => ?_
  have l1 := arr_length hn
  have l2 : (u.t.coinDigest φ x.i.val (u.coin φ)).length ≤ 96 := by
    rw [Board.coinDigest, H_length, Terms.coinLen]; split <;> omega
  refine spec_bind (join_bytes (arr_bytes hn) (deref_bytes ha) (by rw [l1]; simp; omega)) fun o ho => ?_
  step as ⟨i, e1⟩
  step as ⟨i2, e3⟩
  refine spec_mono (append_loop _ (fun l => u.t.dealDigest φ u.i l (u.dealTo φ l)) _ _ _ ho (by omega) (fun j it it' o h1 h2 en ho => ?_)
    fun it it' o en => by simp only [keygen.KeyGen.put_deal_digests_loop.body, en, bind_tc_ok]; rfl) fun r hr => ?_
  · simp only [keygen.KeyGen.put_deal_digests_loop.body, keygen.KeyGen.deal_digest, en, bind_tc_ok, lift, bind_assoc_eq]
    refine spec_bind (deal_to_spec C h j) fun w hw => spec_bind (deal_digest_spec C h.t.d x.i j (deref_bytes hw)) fun d hd => ?_
    have : ((List.range' i.val (j.val - i.val)).flatMap fun l => u.t.dealDigest φ u.i l (u.dealTo φ l)).length = 64 * (j.val - i.val) :=
      flat_length fun _ _ _ => H_length ..
    refine spec_bind (extend_bytes rfl (arr_bytes hd) (by
      rw [ho, List.length_append, List.length_append, this, l1, arr_length hd]; simp; omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, hi.1 ▸ ho'⟩
  · rw [hr, above_eq (u := u) (by omega) (by omega), hi.1]; rfl
theorem stale_spec (s fresh : Array U8 32#usize) :
    keygen.stale s fresh ⦃ r => (r = true ↔ ¬ (bytes fresh.val ≠ zeros 32 ∧ bytes fresh.val ≠ bytes s.val)) ⦄ := by
  unfold keygen.stale
  have z : bytes (Array.repeat 32#usize 0#u8).val = zeros 32 := by rw [Array.repeat_val, bytes_zeros]; rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes z)) fun c hc => ?_
  split
  · next e => exact (spec_ok _).2 (iff_of_true rfl fun a => a.1 (hc.1 e))
  · next e => exact spec_mono (same_bytes (arr_bytes rfl) (arr_bytes rfl)) fun r hr => hr.trans ⟨fun a b => b.2 a, fun a => by_contra fun b => a ⟨mt hc.2 e, b⟩⟩
theorem start_spec (C : Computes φ) (s) (b : Slice U8) (fresh) : keygen.KeyGen.start s b fresh
    ⦃ (Gave (Sends (Waits φ)) · (KeyRun.start φ (bytes s.val) (bytes b.val) (bytes fresh.val))) ⦄ := by
  unfold keygen.KeyGen.start KeyRun.start
  refine spec_bind (description_read_spec C b) fun r hr => try_then hr (fun _ => residual_err _ _) fun y d _ hd => ?_
  refine spec_bind (party_of_spec C hd s) fun r hr => try_then hr (fun _ => residual_err _ _) fun i j _ hi => ?_
  have z (n : Usize) : bytes (Array.repeat n 0#u8).val = zeros n.val := by rw [Array.repeat_val, bytes_zeros]
  simp only [lift, bind_tc_ok, wiped_new, vec_clone]
  refine spec_bind (stale_spec s fresh) fun c hc => ?_
  split
  · next e => rw [need_neg (hc.1 e)]; exact (spec_ok _).2 rfl
  next e =>
  rw [need_pos (not_not.1 (mt hc.2 e)), step_ok]
  refine spec_bind (hk_lit C "run") fun f h0 => spec_bind (put C h0 (arr_bytes rfl)) fun f h1 => ?_
  refine spec_bind (put C h1 (arr_bytes hd.did)) fun f h2 => spec_bind (put C h2 (arr_bytes rfl)) fun f h3 => ?_
  refine spec_bind (secret_spec C h3 _) fun w hw => spec_bind (new_spec hd) fun t ht => spec_bind (cut_spec _ _ _ (by simp)) fun w1 h1 => ?_
  have h1 : bytes w1.val = bytes s.val := by rw [h1]; simp [part, List.take_of_length_le]
  have run role {R} (hR : bytes role.val = R) (mine : alloc.vec.Vec U8) : IsKeyRun φ ⟨t, w1, i, w, role, Array.repeat 64#usize 0#u8,
      alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new _, mine⟩ ⟨.start φ d, bytes s.val, j,
      φ.HK "run" [bytes s.val, d.did φ, bytes fresh.val], R, zeros 64, [], [], [], bytes mine.val⟩ :=
    ⟨ht, h1, ⟨hi.1, Terms.mem_parties.1 hi.2⟩, hw, hR, z _, ⟨rfl, fun c => by simp [Board.start] at c⟩, rfl,
      ⟨rfl, fun c => by simp [Board.start] at c⟩, rfl⟩
  refine spec_bind (draw_spec C (run _ (z _) _) "role") fun f hf => spec_bind (secret_spec C hf _) fun w6 h6 => ?_
  refine spec_bind (first_entry_spec C (run _ h6 _)) fun v hv => (spec_ok _).2 ⟨⟨?_, by simp [Board.start], fun c => ?_⟩, hv⟩
  · have := run _ h6 v
    rw [hv] at this; exact this
  · simp [Board.start] at c

/-! ## Round 2 -/
theorem second_spec (C : Computes φ) (h : IsKeyRun φ x u) (h2 : u.t.round = 2) : keygen.KeyGen.second x ⦃ r x' =>
    Gave (fun m z => IsKeying (Waits φ) (.Round x' m) z) r (u.second φ) ⦄ := by
  unfold keygen.KeyGen.second KeyRun.second
  simp only [lift, bind_tc_ok, whole, vec_clone, wiped_new]
  refine spec_bind (draw_spec C h "kem") fun f hf => spec_bind (secret_spec C hf _) fun w hw => ?_
  have hw : bytes w.val = u.draw φ "kem" [] 64 := hw
  have h' (mine : alloc.vec.Vec U8) : IsKeyRun φ { x with dz := w, mine := mine } { u with dz := u.draw φ "kem" [] 64, mine := bytes mine.val } :=
    { h with dz := hw, mine := rfl }
  refine spec_bind (kem_public_spec C w) fun v hv => spec_bind (coin_spec C (h' x.mine)) fun c hc => ?_
  have hv' : bytes v.val = (φ.rime.ek (fix 64 (u.draw φ "kem" [] 64))).bytes := hw ▸ hv
  have lv : (φ.rime.ek (fix 64 (u.draw φ "kem" [] 64))).bytes.length = 1568 := List.length_ofFn
  have hc : bytes c.val = u.coin φ := hc
  have lc : (u.coin φ).length = 32 := arr_length hc
  refine spec_bind (join_bytes (deref_bytes hv') (arr_bytes hc) (by omega)) fun e he => ?_
  refine spec_bind (draw_spec C (h' x.mine) "sig") fun f hf => spec_bind (secret_spec C hf _) fun rnd hr => ?_
  have hr : bytes rnd.val = u.draw φ "sig" [] 32 := hr
  refine spec_bind (signed_spec C h.t x.i (deref_bytes he)) fun a ha => ?_
  refine spec_bind (identity_sign_spec C x.seed "round" _ _ rnd (by decide) (by decide)) fun r ⟨hs, ls⟩ => ?_
  rw [h.seed, arr_bytes ha, hr, h.i.1] at hs
  rcases hs.cases with ⟨sig, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  · refine then_ok (spec_bind (join_bytes (deref_bytes he) (deref_bytes hz) (by
      rw [List.length_append, ← length_of hz, ls _ rfl]; omega)) fun m hm => ?_)
    refine (spec_ok _).2 ⟨⟨?_, h2.trans_le (by omega), fun c => by dsimp only at c; omega⟩, hm⟩
    have := h' m
    rw [hm] at this; exact this
  · exact then_err (then_leave ((spec_ok _).2 rfl))
end Refine.Ogive.Keygen
