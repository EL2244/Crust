import Refine.Ogive.Proof.Keygen.Base
import Refine.Ogive.Proof.Recover.Describe
import Refine.Ogive.Proof.Nonce.Piece
/-! # The public side of a run: its reading, its hashes and its lengths -/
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

omit X in
theorem entryLen_le {τ : Terms} (h : τ.Fit) (k j : ℕ) : τ.entryLen k j ≤ 25000 := by
  have := h.N; have := h.dealt_le j; have := h.idsLen_le j
  unfold Terms.entryLen Terms.hiddenLen Terms.deals Terms.coinLen
  split <;> first | omega | (split <;> omega)
def entriesOf (x : transcript.Transcript) : List (List Bytes) := x.entries.val.map fun l => l.val.map fun e => bytes e.entry.val
def viewsOf (x : transcript.Transcript) : List Bytes := x.views.val.map fun a => bytes a.val
structure IsBoard (φ : Fns) (x : transcript.Transcript) (t : Board) : Prop where
  (d : IsDescription φ x.d t.d) (round : x.round.val = t.round ∧ 1 ≤ t.round ∧ t.round ≤ 5)
  (views : viewsOf x = t.views ∧ t.views.length = t.round) (entries : entriesOf x = t.entries ∧ t.entries.length + 1 = t.round)
  (lens : ∀ k, 1 ≤ k → k < t.round → (t.entries[k - 1]!).length = t.d.τ.N ∧
    ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (t.entry k j).length = t.d.τ.entryLen k j)
  (valid : 3 ≤ t.round → ∀ j, 1 ≤ j → j ≤ t.d.τ.N → φ.rime.valid (fix 1568 (t.entry 2 j)))
  (rho : bytes x.rho.val = t.rho) (sid : bytes x.sid.val = t.sid)
  (pub : Same x.public t.pub ∧ t.pub.length = if t.round = 5 then t.d.τ.publicLen else 0)
variable {x : transcript.Transcript} {t : Board}
theorem IsBoard.terms (h : IsBoard φ x t) : IsTerms x.d.terms t.d.τ := h.d.terms
theorem IsBoard.fit (h : IsBoard φ x t) : t.d.τ.Fit := h.d.terms.fit
theorem IsBoard.N (h : IsBoard φ x t) : 3 ≤ t.d.τ.N ∧ t.d.τ.N ≤ 16 := ⟨h.fit.N.1, h.fit.N.2.1⟩

theorem new_spec {u d} (h : IsDescription φ u d) : transcript.Transcript.new u ⦃ (IsBoard φ · (.start φ d)) ⦄ := by
  unfold transcript.Transcript.new
  have := usize_big
  step as ⟨v, hv⟩
  refine ⟨h, ⟨rfl, le_rfl, by simp [Board.start]⟩, ⟨by simp [viewsOf, hv, Board.start, h.did], rfl⟩, ⟨rfl, rfl⟩,
    fun k h1 h2 => by simp [Board.start] at h2; omega, fun c => by simp [Board.start] at c, by simp [Board.start, bytes, byte, zeros],
    by simp [Board.start, bytes, byte, zeros], rfl, by simp [Board.start]⟩
theorem views_spec {V : List Bytes} (h : viewsOf x = V) (k : Usize) (hk : k.val < V.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) x.views k ⦃ a => bytes a.val = V[k.val]! ⦄ := by
  have : x.views.val.length = V.length := by rw [← h]; simp [viewsOf]
  step as ⟨a, ha⟩
  subst h
  rw [ha, getElem!_pos (viewsOf x) _ hk]; simp [viewsOf]
theorem view_spec' {V : List Bytes} (h : viewsOf x = V) (hV : V ≠ []) :
    transcript.Transcript.view x ⦃ a => bytes a.val = V.getLastD [] ⦄ := by
  unfold transcript.Transcript.view
  have l : x.views.val.length = V.length := by rw [← h]; simp [viewsOf]
  have := List.length_pos_iff.2 hV
  step as ⟨i, hi⟩
  have hi : i.val = V.length - 1 := by rw [hi, ← l]; simp
  refine spec_mono (views_spec h i (by omega)) fun a ha => ?_
  rw [ha, hi, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem!_eq_getElem?_getD]; rfl
theorem view_spec (h : IsBoard φ x t) : transcript.Transcript.view x ⦃ a => bytes a.val = t.view ⦄ :=
  view_spec' h.views.1 (List.length_pos_iff.1 (by have := h.views.2; have := h.round; omega))
theorem second_view (h : IsBoard φ x t) (h3 : 3 ≤ t.round) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) x.views 2#usize ⦃ a => bytes a.val = t.views[2]! ⦄ :=
  views_spec h.views.1 2#usize (by have := h.views.2; simp; omega)
theorem coin_len_spec {y τ} (h : IsTerms y τ) : transcript.coin_len y ⦃ r => r.val = τ.coinLen ∧ τ.coinLen ≤ 96 ⦄ := by
  unfold transcript.coin_len Terms.coinLen
  rw [seeded_eq h, bind_tc_ok]
  by_cases c : τ.form = .three <;> simp [c]
theorem deal_digest_spec (C : Computes φ) (h : IsDescription φ x.d t.d) (i j : U16) {s : Slice U8} {b : Bytes} (hs : bytes s.val = b) :
    transcript.Transcript.deal_digest x i j s ⦃ a => bytes a.val = t.dealDigest φ i.val j.val b ⦄ := by
  unfold transcript.Transcript.deal_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_of C h.terms.form "dkg/deal") fun f h0 => spec_bind (put C h0 (arr_bytes h.did)) fun f h1 => ?_
  refine spec_bind (put_word C h1 i rfl) fun f h2 => spec_bind (put_word C h2 j rfl) fun f h3 => ?_
  exact spec_bind (put C h3 hs) fun f h4 => public_spec C h4 _
theorem coin_digest_spec (C : Computes φ) (h : IsDescription φ x.d t.d) (j : U16) {s : Slice U8} {c : Bytes} (hc : bytes s.val = c) :
    transcript.Transcript.coin_digest x j s ⦃ a => bytes a.val = t.coinDigest φ j.val c ⦄ := by
  unfold transcript.Transcript.coin_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_of C h.terms.form "dkg/coin") fun f h0 => spec_bind (put C h0 (arr_bytes h.did)) fun f h1 => ?_
  refine spec_bind (put_word C h1 j rfl) fun f h2 => spec_bind (put C h2 hc) fun f h3 => ?_
  refine spec_bind (coin_len_spec h.terms) fun n hn => spec_bind (stream_spec C h3 n) fun w hw => vec_bytes (deref_bytes ?_)
  rw [hw, hn.1]; rfl
theorem entry_digest_spec (C : Computes φ) {s : Slice U8} {e : Bytes} (he : bytes s.val = e) :
    transcript.entry_digest s ⦃ a => bytes a.val = φ.HK "entry" [e] ⦄ := by
  unfold transcript.entry_digest
  simp only [lift, bind_tc_ok]
  exact spec_bind (hk_lit C "entry") fun f h0 => spec_bind (put C h0 he) fun f h1 => public_spec C h1 _
theorem signed_spec (C : Computes φ) (h : IsBoard φ x t) (j : U16) {s : Slice U8} {e : Bytes} (he : bytes s.val = e) :
    transcript.Transcript.signed x j s ⦃ a => bytes a.val = t.signed φ j.val e ⦄ := by
  unfold transcript.Transcript.signed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_lit C "round") fun f h0 => spec_bind (view_spec h) fun a ha => spec_bind (put C h0 (arr_bytes ha)) fun f h1 => ?_
  refine spec_bind (put_word C h1 _ h.round.1) fun f h2 => spec_bind (put_word C h2 j rfl) fun f h3 => ?_
  exact spec_bind (entry_digest_spec C he) fun a ha => spec_bind (put C h3 (arr_bytes ha)) fun f h4 => public_spec C h4 _
theorem entry_spec' {E : List (List Bytes)} (h : entriesOf x = E) (k : Usize) (j : U16) (hk : 1 ≤ k.val ∧ k.val ≤ E.length)
    (hj : 1 ≤ j.val ∧ j.val ≤ (E[k.val - 1]!).length) :
    transcript.Transcript.entry x k j ⦃ s => bytes s.val = (E[k.val - 1]!)[j.val - 1]! ⦄ := by
  unfold transcript.Transcript.entry
  subst h
  have l : (entriesOf x).length = x.entries.val.length := by simp [entriesOf]
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have e : (entriesOf x)[k.val - 1]! = v.val.map fun e => bytes e.entry.val := by
    rw [hv, ← hi, getElem!_pos (entriesOf x) _ (by omega)]; simp [entriesOf]
  rw [e] at hj ⊢
  simp only [List.length_map] at hj
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨y, hy⟩
  rw [deref_val, hy, ← ha, ← hb, getElem!_pos (List.map _ _) _ (by simp; omega)]; simp
theorem entry_spec (h : IsBoard φ x t) (k : Usize) (j : U16) (hk : 1 ≤ k.val ∧ k.val < t.round) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) :
    transcript.Transcript.entry x k j ⦃ s => bytes s.val = t.entry k.val j.val ⦄ :=
  entry_spec' h.entries.1 k j ⟨hk.1, by have := h.entries.2; omega⟩ ⟨hj.1, by rw [(h.lens _ hk.1 hk.2).1]; exact hj.2⟩
theorem image_pad_spec (C : Computes φ) (h : IsBoard φ x t) (h3 : 3 ≤ t.round) (j : U16) {s : Slice U8} {o : Bytes} (ho : bytes s.val = o)
    (n : Usize) : transcript.Transcript.image_pad x j s n ⦃ v => bytes v.val = t.imagePad φ j.val o n.val ⦄ := by
  unfold transcript.Transcript.image_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_of C h.terms.form "dkg/image") fun f h0 => spec_bind (second_view h h3) fun a ha => ?_
  refine spec_bind (put C h0 (arr_bytes ha)) fun f h1 => spec_bind (put_word C h1 j rfl) fun f h2 => ?_
  exact spec_bind (put C h2 ho) fun f h3 => stream_spec C h3 n
theorem listed_deal_spec {y τ} (h : IsTerms y τ) {s : Slice U8} {b : Bytes} (hs : bytes s.val = b) (i j : U16)
    (hij : i.val < j.val ∧ j.val ≤ τ.N) (hb : b.length = τ.entryLen 1 i.val) :
    transcript.listed_deal y s i j ⦃ r => bytes r.val = τ.listedDeal b i.val j.val ⦄ := by
  unfold transcript.listed_deal
  have := usize_big; have := h.fit.N
  refine spec_bind (coin_len_spec h) fun c hc => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨a, ea⟩
  step as ⟨i7, e7⟩
  refine spec_mono (slice_range hs a i7 e7 (by rw [hb]; show _ ≤ 32 + τ.coinLen + 64 * (τ.N - i.val); omega)) fun r hr => ?_
  rw [hr, Terms.listedDeal, show a.val = 32 + τ.coinLen + 64 * (j.val - i.val - 1) by omega]
theorem opens_deal_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : 2 ≤ t.round) (i j : U16) (hij : 1 ≤ i.val ∧ i.val < j.val ∧ j.val ≤ t.d.τ.N)
    {s : Slice U8} {b : Bytes} (hs : bytes s.val = b) : transcript.Transcript.opens_deal x i j s
      ⦃ r => (r = true ↔ t.d.τ.listedDeal (t.entry 1 i.val) i.val j.val = t.dealDigest φ i.val j.val b) ⦄ := by
  unfold transcript.Transcript.opens_deal
  simp only [lift, bind_tc_ok]
  refine spec_bind (entry_spec h 1#usize i (by simp; omega) (by omega)) fun e he => ?_
  refine spec_bind (listed_deal_spec h.terms he i j hij.2 ((h.lens 1 le_rfl (by omega)).2 _ hij.1 (by omega))) fun u hu => ?_
  exact spec_bind (deal_digest_spec C h.d i j hs) fun a ha => same_bytes hu (arr_bytes ha)

/-! ## Lengths -/
theorem deals_spec {n : Usize} {τ : Terms} {j : ℕ} (h : n.val = (τ.dealt j).length) :
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize n 1#usize ⦃ r => r.val = τ.deals j ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Terms.deals, ← h]; simp
theorem entry_len_spec {y τ} (h : IsTerms y τ) (k j : U16) (hj : j.val ≤ τ.N) :
    transcript.entry_len y k j ⦃ r => r.val = τ.entryLen k.val j.val ⦄ := by
  unfold transcript.entry_len Terms.entryLen
  have := usize_big; have := kem_val; have := h.fit.N; have := h.N; have := h.fit.dealt_le j.val; have := h.fit.idsLen_le j.val
  refine spec_bind (dealt_spec' h j) fun v hv => ?_
  have lv : v.len.val = (τ.dealt j.val).length := by rw [← hv]; simp
  have : τ.deals j.val ≤ 1 := Nat.min_le_right ..
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  split
  · refine spec_bind (coin_len_spec h) fun c hc => ?_
    step*
    show _ = 32 + τ.coinLen + 64 * (τ.N - j.val); omega
  · step*
    show _ = 1568 + 32; omega
  · step as ⟨b, hb⟩
    refine spec_bind (ids_len_spec h j hj) fun c hc => ?_
    step as ⟨i3, e3⟩
    refine spec_bind (deals_spec lv) fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [e7, lv] at e8
    step as ⟨r, hr⟩
    show _ = 64 * (τ.N - j.val) + τ.idsLen j.val + (64 * τ.deals j.val + 4416 * (τ.dealt j.val).length); omega
  · next h1 h2 h3 =>
    refine spec_bind (deals_spec lv) fun i4 e4 => ?_
    step as ⟨r, hr⟩
    split
    · next c => exact (h1 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h2 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h3 (UScalar.eq_of_val_eq c)).elim
    · rw [hr, e4]
theorem private_len_spec {y τ} (h : IsTerms y τ) (i j : U16) : transcript.private_len y i j ⦃ r => r.val = τ.privateLen i.val j.val ⦄ := by
  unfold transcript.private_len Terms.privateLen
  have := usize_big; have := kem_val; have := h.fit.sent_le i.val j.val
  refine spec_bind (sent_spec h i j) fun v hv => ?_
  have lv : v.len.val = (τ.sent i.val j.val).length := by rw [← hv]; simp
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  omega
omit X in
theorem privateLen_le {τ : Terms} (h : τ.Fit) (i j : ℕ) : 1568 ≤ τ.privateLen i j ∧ τ.privateLen i j ≤ 1728 := by
  have := h.sent_le i j; unfold Terms.privateLen; omega
theorem sig_len_spec (h : x.round.val = t.round) : transcript.Transcript.sig_len x ⦃ r => r.val = if t.round = 2 then 4627 else 0 ⦄ := by
  unfold transcript.Transcript.sig_len
  split
  · next c => rw [← h, c]; exact (spec_ok _).2 signature_val
  · next c => rw [if_neg fun e : t.round = 2 => c (UScalar.eq_of_val_eq (h.trans e))]; exact (spec_ok _).2 rfl
omit X in
theorem listedLen_le (h : t.d.τ.Fit) (j : ℕ) : t.listedLen j ≤ 30000 := by
  have := entryLen_le h t.round j
  unfold Board.listedLen; split <;> omega
theorem listed_len_spec (h : IsBoard φ x t) (j : U16) (hj : j.val ≤ t.d.τ.N) :
    transcript.Transcript.listed_len x j ⦃ r => r.val = t.listedLen j.val ⦄ := by
  unfold transcript.Transcript.listed_len
  have := usize_big; have := listedLen_le h.fit j.val
  refine spec_bind (entry_len_spec h.terms x.round j hj) fun a ha => spec_bind (sig_len_spec h.round.1) fun b hb => ?_
  rw [h.round.1] at ha
  have : a.val + b.val = t.listedLen j.val := by rw [ha, hb]; rfl
  step; omega
theorem listed_lens_spec (h : IsBoard φ x t) (e : U16) (he : e.val = t.d.τ.N + 1) :
    transcript.Transcript.listed_lens x e ⦃ r => nats r.val = t.d.τ.parties.map t.listedLen ⦄ := by
  unfold transcript.Transcript.listed_lens transcript.Transcript.listed_lens_loop
  have := usize_big; have := h.N
  refine span_loop steps16 _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range' 1 (k - 1)).map t.listedLen) _ _ _ _ (by simp [nats]) ?_ ?_
  · intro j it it' o h1 h2 e ho
    simp only [transcript.Transcript.listed_lens_loop.body, e, bind_tc_ok]
    have l : o.val.length = j.val - 1 := by simpa using congrArg List.length ho
    refine spec_bind (listed_len_spec h j (by omega)) fun i hi => ?_
    step as ⟨o', ho'⟩
    exact .inl ⟨_, rfl, by rw [map_succ (a := 1) _ h1, ← ho, ho', ← hi]; simp [nats]⟩
  · intro it it' o e ho
    simp only [transcript.Transcript.listed_lens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, max_eq_right (by simp; omega), he]; rfl⟩

/-! ## Parts -/
theorem total_spec (lens : Slice Usize) (h : (nats lens.val).sum ≤ Usize.max) : transcript.total lens ⦃ r => r.val = (nats lens.val).sum ⦄ := by
  unfold transcript.total transcript.total_loop
  refine index_loop _ (fun k (x : Usize) => x.val = ((nats lens.val).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hk e hx
    have hk : i.val < lens.val.length := by simpa using hk
    unfold nextOf at e
    simp only [transcript.total_loop.body, e, bind_tc_ok]
    have h1 := List.sum_take_succ (nats lens.val) i.val (by simpa using hk)
    have h2 := List.sum_take_add_sum_drop (nats lens.val) (i.val + 1)
    have h3 : (nats lens.val)[i.val]'(by simpa using hk) = (lens.val[i.val]).val := by simp [nats]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, h1, h3, hx, hy]⟩
  · intro it it' x e hx
    unfold nextOf at e
    simp only [transcript.total_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx, List.take_of_length_le (by simp)]⟩
theorem parts_spec (b : Slice U8) (lens : Slice Usize) (h : (nats lens.val).sum = b.val.length) :
    transcript.parts b lens ⦃ r => (owned r.val).map List.length = nats lens.val ∧ (owned r.val).flatten = bytes b.val ⦄ := by
  unfold transcript.parts transcript.parts_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) => x.2.val = ((nats lens.val).take k).sum ∧
    (owned x.1.val).map List.length = (nats lens.val).take k ∧ (owned x.1.val).flatten = (bytes b.val).take x.2.val)
    _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro i it it' ⟨out, at'⟩ hk e ⟨h1, h2, h3⟩
    have hk : i.val < lens.val.length := by simpa using hk
    unfold nextOf at e
    simp only [transcript.parts_loop.body, e, bind_tc_ok]
    have hk' : i.val < (nats lens.val).length := by simpa using hk
    have h4 := List.sum_take_succ (nats lens.val) i.val hk'
    have h5 := List.sum_take_add_sum_drop (nats lens.val) (i.val + 1)
    have h6 : (nats lens.val)[i.val] = (lens.val[i.val]).val := by simp [nats]
    have := b.property
    have := lens.property
    dsimp only at h1 h2 h3
    have l : out.val.length = i.val := by have := congrArg List.length h2; simp [owned] at this; omega
    step as ⟨y, hy⟩
    have hy : y.val = (nats lens.val)[i.val] := by rw [h6, hy]
    step as ⟨z, hz⟩
    refine spec_bind (slice_range rfl at' z hz (by simp; omega)) fun s hs => ?_
    refine spec_bind (vec_bytes hs) fun v hv => ?_
    step as ⟨o, ho⟩
    have e : owned o.val = owned out.val ++ [part (bytes b.val) at'.val y.val] := by rw [ho, ← hv]; simp [owned]
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
    · rw [e, List.map_append, h2, List.take_succ_eq_append_getElem hk', ← hy]; simp [part]; omega
    · rw [e, List.flatten_append, h3, hz, List.take_add]; simp [part]
  · rintro it it' ⟨out, at'⟩ e ⟨h1, h2, h3⟩
    unfold nextOf at e
    simp only [transcript.parts_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h2, by rw [h3, List.take_of_length_le (by simp at h1 ⊢; omega)]⟩
omit X in
theorem split_lengths {lens b v} (h : split lens b = some v) : v.map List.length = lens := by
  unfold split at h; split at h
  · next e => cases h; exact e.choose_spec.1
  · cases h
theorem split_spec (b : Slice U8) (lens : Slice Usize) (e : Abort) (h : (nats lens.val).sum ≤ 2 ^ 31) :
    transcript.split b lens e ⦃ (Gave (owned ·.val = ·) · (must (why e) (split (nats lens.val) (bytes b.val)))) ⦄ := by
  unfold transcript.split
  have := usize_big
  refine spec_bind (total_spec lens (by omega)) fun i hi => ?_
  dsimp only
  split
  · next c =>
    refine spec_bind (parts_spec b lens (by rw [← hi, c]; simp)) fun v hv => ?_
    have ex : ∃ u : List Bytes, u.map List.length = nats lens.val ∧ u.flatten = bytes b.val := ⟨_, hv⟩
    rw [split, dif_pos ex, List.eq_iff_flatten_eq.2 ⟨ex.choose_spec.2.trans hv.2.symm, ex.choose_spec.1.trans hv.1.symm⟩]
    exact (spec_ok _).2 rfl
  · next c =>
    rw [split, dif_neg fun ⟨v, h1, h2⟩ => c (UScalar.eq_of_val_eq (by rw [hi, ← h1, ← List.length_flatten, h2]; simp))]
    exact (spec_ok _).2 rfl
theorem concat_spec (l : Slice (alloc.vec.Vec U8)) (h : (owned l.val).flatten.length ≤ 2 ^ 31) :
    transcript.concat l ⦃ r => bytes r.val = (owned l.val).flatten ⦄ := by
  unfold transcript.concat transcript.concat_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = ((owned l.val).take k).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hk e ho
    have hk : i.val < l.val.length := by simpa using hk
    unfold nextOf at e
    simp only [transcript.concat_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hk' : i.val < (owned l.val).length := by simpa [owned]
    have hv : bytes v.val = (owned l.val)[i.val] := by rw [hv]; simp [owned]
    have e1 : ((owned l.val).take (i.val + 1)).flatten = ((owned l.val).take i.val).flatten ++ (owned l.val)[i.val] := by
      rw [List.take_succ_eq_append_getElem hk', List.flatten_append, List.flatten_singleton]
    have e2 := congrArg (List.length ·.flatten) (List.take_append_drop (i.val + 1) (owned l.val))
    simp only [List.flatten_append, List.length_append, e1] at e2
    refine spec_bind (extend_bytes ho (deref_bytes hv) (by omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho', e1]⟩
  · intro it it' o e ho
    unfold nextOf at e
    simp only [transcript.concat_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [owned])]⟩
end Refine.Ogive.Keygen
