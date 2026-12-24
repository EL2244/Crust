import Refine.RimeEarned.Proof.FixedSet.Keygen.Base
/-! # The public side of a run: its reading, its hashes and its lengths -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}

/-- The bytes of an entry in round k. -/
def lenAt (ρ : Row) (k j : ℕ) : ℕ := let above := ρ.T - j
  match k with | 1 => 96 + 64 * above | 2 => 1568 + 32 | 3 => 64 * above + 64 * (above + 1) + 64 + imageLen ρ | _ => 48
theorem entryLen_eq (t : Board) (j : ℕ) : t.entryLen j = lenAt t.d.ρ t.round j := rfl
theorem lenAt_le {ρ : Row} (h : ρ.Sizes) (k j : ℕ) : lenAt ρ k j ≤ 8200 := by
  have := h.T; have := imageLen_range h
  unfold lenAt; dsimp only; split <;> omega
def entriesOf (x : transcript.Transcript) : List (List Bytes) := x.entries.val.map fun l => l.val.map fun e => bytes e.entry.val
def viewsOf (x : transcript.Transcript) : List Bytes := x.views.val.map fun a => bytes a.val
structure IsBoard (φ : Fns) (x : transcript.Transcript) (t : Board) : Prop where
  (d : IsDescription φ x.d t.d) (round : x.round.val = t.round ∧ 1 ≤ t.round ∧ t.round ≤ 5)
  (views : viewsOf x = t.views ∧ t.views.length = t.round) (entries : entriesOf x = t.entries ∧ t.entries.length + 1 = t.round)
  (lens : ∀ k, 1 ≤ k → k < t.round → (t.entries[k - 1]!).length = t.d.ρ.T ∧
    ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (t.entry k j).length = lenAt t.d.ρ k j)
  (valid : 3 ≤ t.round → ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → φ.valid ((t.entry 2 j).take 1568))
  (rho : bytes x.rho.val = t.rho) (sid : bytes x.sid.val = t.sid)
  (pub : Same x.public t.pub ∧ t.pub.length = if t.round = 5 then publicLen t.d.ρ else 0)
variable {x : transcript.Transcript} {t : Board}
theorem IsBoard.T (h : IsBoard φ x t) : 7 ≤ t.d.ρ.T ∧ t.d.ρ.T ≤ 17 := by have := h.d.row.sizes.T; omega
theorem pid_length (d : Description) : (d.pid φ).length = 64 := HK_length ..

theorem new_spec {u d} (h : IsDescription φ u d) : transcript.Transcript.new u ⦃ (IsBoard φ · (.start φ d)) ⦄ := by
  unfold transcript.Transcript.new
  have := usize_big
  step as ⟨v, hv⟩
  refine ⟨h, ⟨rfl, le_rfl, by simp [Board.start]⟩, ⟨by simp [viewsOf, hv, Board.start, h.pid], rfl⟩, ⟨rfl, rfl⟩,
    fun k h1 h2 => by simp [Board.start] at h2; omega, fun c => by simp [Board.start] at c, by simp [Board.start, bytes, byte],
    by simp [Board.start, bytes, byte], rfl, by simp [Board.start]⟩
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
theorem empty_bytes : bytes (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
theorem deal_digest_spec (C : Computes φ) (h : IsDescription φ x.d t.d) (i j : U16) :
    transcript.Transcript.deal_digest x i j ⦃ a => bytes a.val = t.dealDigest φ i.val j.val ⦄ := by
  unfold transcript.Transcript.deal_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_short h.row.set "dkg/deal" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes h.pid) (by simp [pid_length])) fun f h1 => ?_
  refine spec_bind (word_short h1 i rfl) fun f h2 => ?_
  refine spec_bind (word_short h2 j rfl) fun f h3 => ?_
  refine spec_bind (part_short h3 empty_bytes (by simp)) fun f h4 => ?_
  exact public_spec C h4.1 _
theorem coin_digest_spec (C : Computes φ) (h : IsDescription φ x.d t.d) (j : U16) {s : Slice U8} {c : Bytes} (hc : bytes s.val = c)
    (hl : c.length ≤ 2 ^ 20) : transcript.Transcript.coin_digest x j s ⦃ a => bytes a.val = t.coinDigest φ j.val c ⦄ := by
  unfold transcript.Transcript.coin_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_short h.row.set "dkg/coin" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes h.pid) (by simp [pid_length])) fun f h1 => ?_
  refine spec_bind (word_short h1 j rfl) fun f h2 => ?_
  refine spec_bind (part_short h2 hc hl) fun f h3 => ?_
  exact public_spec C h3.1 _
theorem entry_digest_spec (C : Computes φ) {s : Slice U8} {e : Bytes} (he : bytes s.val = e) (hl : e.length ≤ 2 ^ 20) :
    transcript.entry_digest s ⦃ a => bytes a.val = φ.HK "entry" [e] ⦄ := by
  unfold transcript.entry_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "entry" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 he hl) fun f h1 => ?_
  exact public_spec C h1.1 _
theorem signed_spec (C : Computes φ) (h : IsBoard φ x t) (j : U16) {s : Slice U8} {e : Bytes} (he : bytes s.val = e)
    (hl : e.length ≤ 2 ^ 20) : transcript.Transcript.signed x j s ⦃ a => bytes a.val = t.signed φ j.val e ⦄ := by
  unfold transcript.Transcript.signed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "round" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (view_spec h) fun a ha => ?_
  refine spec_bind (part_short h0 (arr_bytes ha) (by simp [arr_length ha])) fun f h1 => ?_
  refine spec_bind (word_short h1 _ h.round.1) fun f h2 => ?_
  refine spec_bind (word_short h2 j rfl) fun f h3 => ?_
  refine spec_bind (entry_digest_spec C he hl) fun a ha => ?_
  refine spec_bind (part_short h3 (arr_bytes ha) (by simp)) fun f h4 => ?_
  exact public_spec C h4.1 _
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
theorem entry_spec (h : IsBoard φ x t) (k : Usize) (j : U16) (hk : 1 ≤ k.val ∧ k.val < t.round) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) :
    transcript.Transcript.entry x k j ⦃ s => bytes s.val = t.entry k.val j.val ⦄ :=
  entry_spec' h.entries.1 k j ⟨hk.1, by have := h.entries.2; omega⟩ ⟨hj.1, by rw [(h.lens _ hk.1 hk.2).1]; exact hj.2⟩
theorem views_length (h : IsBoard φ x t) {k : ℕ} (hk : k < t.round) : (t.views[k]!).length = 64 := by
  have l : k < x.views.val.length := by have := congrArg List.length h.views.1; simp only [viewsOf, List.length_map] at this; have := h.views.2; omega
  rw [← h.views.1, getElem!_pos _ _ (by simpa [viewsOf])]; simp [viewsOf]
theorem image_pad_spec (C : Computes φ) (h : IsBoard φ x t) (h3 : 3 ≤ t.round) (j : U16) {s : Slice U8} {o : Bytes} (ho : bytes s.val = o)
    (hl : o.length ≤ 2 ^ 20) : transcript.Transcript.image_pad x j s ⦃ v => bytes v.val = t.imagePad φ j.val o ⦄ := by
  unfold transcript.Transcript.image_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_short h.d.row.set "dkg/image" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (views_spec h.views.1 2#usize (by have := h.views.2; simp; omega)) fun a ha => ?_
  refine spec_bind (part_short h0 (arr_bytes ha) (by rw [arr_length ha]; simp)) fun f h1 => ?_
  refine spec_bind (word_short h1 j rfl) fun f h2 => ?_
  refine spec_bind (part_short h2 ho hl) fun f h3 => ?_
  have := usize_big; have := imageLen_range h.d.row.sizes
  refine spec_bind (image_len_spec h.d.row) fun i hi => ?_
  step as ⟨n, hn⟩
  refine spec_mono (stream_spec C h3.1 n) fun v hv => ?_
  rw [hv.1, hn, hi]; rfl

/-! ## Lengths -/
theorem ids_len_spec (T j : U16) (h : j.val ≤ T.val ∧ T.val ≤ 17) : transcript.ids_len T j ⦃ r => r.val = 64 * (T.val - j.val + 1) ⦄ := by
  unfold transcript.ids_len
  have := usize_big
  step*
theorem entry_len_spec {y ρ} (hy : IsRow y ρ) (k j : U16) (h : j.val ≤ ρ.T) : transcript.entry_len y k j ⦃ r => r.val = lenAt ρ k.val j.val ⦄ := by
  unfold transcript.entry_len lenAt
  have := usize_big; have := kem_val; have := hy.sizes.T; have := imageLen_range hy.sizes; have := hy.t
  have eT := cast16 y.t (by omega)
  rw [show lift (UScalar.cast .U16 y.t) = ok (UScalar.cast .U16 y.t) from rfl, bind_tc_ok]
  generalize UScalar.cast .U16 y.t = T at eT
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  split
  · step*
    show _ = 96 + 64 * (ρ.T - j.val); omega
  · step*
    show _ = 1568 + 32; omega
  · step as ⟨b, hb⟩
    refine spec_bind (ids_len_spec T j (by omega)) fun c hc => ?_
    step as ⟨d, hd⟩
    step as ⟨d1, hd1⟩
    refine spec_bind (image_len_spec hy) fun n hn => ?_
    step as ⟨d2, hd2⟩
    show _ = 64 * (ρ.T - j.val) + 64 * (ρ.T - j.val + 1) + 64 + imageLen ρ; omega
  · next h1 h2 h3 =>
    split
    · next c => exact (h1 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h2 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h3 (UScalar.eq_of_val_eq c)).elim
    · exact (spec_ok _).2 rfl
theorem sig_len_spec (h : x.round.val = t.round) : transcript.Transcript.sig_len x ⦃ r => r.val = if t.round = 2 then 4627 else 0 ⦄ := by
  unfold transcript.Transcript.sig_len
  split
  · next c => rw [← h, c]; exact (spec_ok _).2 signature_val
  · next c => rw [if_neg fun e : t.round = 2 => c (UScalar.eq_of_val_eq (h.trans e))]; exact (spec_ok _).2 rfl
theorem listedLen_le (h : t.d.ρ.Sizes) (j : ℕ) : t.listedLen j ≤ 13000 := by
  have := lenAt_le h t.round j
  unfold Board.listedLen; rw [entryLen_eq]; split <;> omega
theorem listed_len_spec (h : IsBoard φ x t) (j : U16) (hj : j.val ≤ t.d.ρ.T) :
    transcript.Transcript.listed_len x j ⦃ r => r.val = t.listedLen j.val ⦄ := by
  unfold transcript.Transcript.listed_len
  have := usize_big; have := h.T; have := listedLen_le h.d.row.sizes j.val
  refine spec_bind (entry_len_spec h.d.row x.round j hj) fun a ha => ?_
  refine spec_bind (sig_len_spec h.round.1) fun b hb => ?_
  rw [h.round.1, ← entryLen_eq] at ha
  have : a.val + b.val = t.listedLen j.val := by rw [ha, hb]; rfl
  step; omega
theorem listed_lens_spec (h : IsBoard φ x t) (e : U16) (he : e.val = t.d.ρ.T + 1) :
    transcript.Transcript.listed_lens x e ⦃ r => nats r.val = (List.range' 1 t.d.ρ.T).map t.listedLen ⦄ := by
  unfold transcript.Transcript.listed_lens transcript.Transcript.listed_lens_loop
  have := usize_big; have := h.T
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
    refine spec_bind (slice_part rfl at' z hz (by simp; omega)) fun s hs => ?_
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
theorem split_spec (b : Slice U8) (lens : Slice Usize) (h : (nats lens.val).sum ≤ 2 ^ 31) :
    transcript.split b lens ⦃ (Gives (owned ·.val = ·) · (must .malformed (split (nats lens.val) (bytes b.val)))) ⦄ := by
  unfold transcript.split
  have := usize_big
  refine spec_bind (total_spec lens (by omega)) fun i hi => ?_
  dsimp only
  split
  · next c =>
    refine spec_bind (parts_spec b lens (by rw [← hi, c]; simp)) fun v hv => ?_
    rw [split, decode_some (ok := (·.map List.length = nats lens.val)) (enc := List.flatten) (v := owned v.val) hv.1 hv.2
      fun u h1 h2 => List.eq_iff_flatten_eq.2 ⟨h2.trans hv.2.symm, h1.trans hv.1.symm⟩]
    exact (spec_ok _).2 rfl
  · next c =>
    rw [split, decode_none fun v h1 h2 => c (UScalar.eq_of_val_eq (by
      rw [hi, ← h1, ← List.length_flatten, h2]; simp))]
    exact (spec_ok _).2 rfl
theorem split_lengths {lens b v} (h : split lens b = some v) : v.map List.length = lens := (of_decode h).1
theorem split_flat {lens b v} (h : split lens b = some v) : v.flatten = b := (of_decode h).2
theorem split_some (lens : List ℕ) (b : Bytes) (h : lens.sum = b.length) : (split lens b).isSome := by
  have : ∀ (lens : List ℕ) (b : Bytes), lens.sum = b.length → ∃ v : List Bytes, v.map List.length = lens ∧ v.flatten = b := by
    intro lens
    induction lens with
    | nil => exact fun b h => ⟨[], rfl, (List.length_eq_zero_iff.1 h.symm).symm⟩
    | cons n l ih =>
      intro b h
      rw [List.sum_cons] at h
      obtain ⟨v, h1, h2⟩ := ih (b.drop n) (by rw [List.length_drop]; omega)
      exact ⟨b.take n :: v, by simp [h1]; omega, by simp [h2]⟩
  rw [split, decode, dif_pos (this lens b h)]; rfl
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
end Refine.RimeEarned.FixedSet.Keygen
