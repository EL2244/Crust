import Refine.Rime87.Proof.TranscriptTests
/-! # transcript.rs: the opened images and the public values -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Mldsa87.Encoding
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

/-! ## In the model -/
theorem xor_zero {n : ℕ} (a b : B n) : xorBytes a.bytes b.bytes = List.replicate n 0 ↔ a = b := by
  rw [← bytes_xor, show List.replicate n (0 : Fin 256) = B.bytes (0 : B n) by simp [B.bytes, List.ofFn_const, Pi.zero_def], inj_B]
  refine ⟨fun h => funext fun i => Fin.ext ?_, fun h => funext fun i => Fin.ext (by simp [h, Rime.xor])⟩
  have := congrArg (fun v : B n => (v i).val) h
  have hl : (a i).val ^^^ (b i).val < 256 := Nat.xor_lt_two_pow (n := 8) (a i).isLt (b i).isLt
  simpa [Rime.xor, Nat.mod_eq_of_lt hl] using this
theorem field_place (o : Stream) (k r : ℕ) : o.field 0 23 (2048 * k + r) = o.field (5888 * k) 23 r := by
  unfold Stream.field
  rw [show 0 + 23 * (2048 * k + r) / 8 = 5888 * k + 23 * r / 8 by omega, show 23 * (2048 * k + r) % 8 = 23 * r % 8 by omega]
theorem wide_at (L : List Wide) {k : ℕ} (hk : k < L.length) : (streamOf (L.flatMap wide)).wide (5888 * k) = L[k] := by
  have := wide_drop (L.flatMap wide) (5888 * k) 0
  rw [add_zero] at this
  rw [← this, drop_flatMap_wide, List.drop_eq_getElem_cons hk, List.flatMap_cons, wide_front]
theorem fields_below (L : List Wide) : (∀ i < 256 * (8 * L.length), (streamOf (L.flatMap wide)).field 0 23 i < q) ↔
    ∀ x ∈ L, (Wide.read x).isSome := by
  have key : ∀ k (hk : k < L.length) (r : Fin (8 * 256)), (streamOf (L.flatMap wide)).field 0 23 (2048 * k + r) = (L[k] r).val :=
    fun k hk r => by rw [field_place, ← wide_val, wide_at L hk]
  have rd : ∀ x : Wide, (Wide.read x).isSome ↔ ∀ r, (x r).val < q := fun x => by unfold Wide.read; split <;> simp_all
  refine ⟨fun h x hx => (rd x).2 fun r => ?_, fun h i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [← key k hk r]; exact h _ (by have := r.2; omega)
  · have := key (i / 2048) (by omega) ⟨i % 2048, by omega⟩
    rw [Nat.div_add_mod] at this
    rw [this]; exact (rd _).1 (h _ (List.getElem_mem _)) _
section
variable (O) (vw₂ : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (e : Party (G φ κ) → Option Seed) (j : Party (G φ κ))
/-- The head and the images of party j, less the pad. -/
def headOf : Bytes := (e j).elim [] fun op => (e₃ j).images.elim [] fun x => xorBytes (hk O (.image vw₂ j op)).1.bytes x.1.bytes
def shownOf : List Wide := (e j).elim [] fun op => (e₃ j).images.elim [] fun x =>
  List.zipWith Wide.xor x.2 (List.ofFn (hk O (.image vw₂ j op)).2)
def openedOf : Bytes := headOf O vw₂ e₃ e j ++ (shownOf O vw₂ e₃ e j).flatMap wide
variable {e₃ e j} (h3 : Shaped j (.three (e₃ j))) (h4 : Shaped j (.four (e j)))
include h3 h4
theorem dealer_cases : (dealtBy j = [] ∧ e j = none ∧ (e₃ j).images = none) ∨
    dealtBy j ≠ [] ∧ ∃ op x, e j = some op ∧ (e₃ j).images = some x ∧ x.2.length = (dealtBy j).length := by
  have a := h3.2.2
  simp only [Shaped] at h4
  by_cases c : dealtBy j = []
  · exact .inl ⟨c, by simpa [c] using h4, by simpa [c] using a⟩
  · obtain ⟨op, ho⟩ := Option.isSome_iff_exists.1 (h4.2 c)
    rw [if_neg c] at a
    obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.1 a
    exact .inr ⟨c, op, x, ho, hx, hl⟩
theorem shown_length : (shownOf O vw₂ e₃ e j).length = (dealtBy j).length ∧
    (headOf O vw₂ e₃ e j).length = 64 * min (dealtBy j).length 1 := by
  rcases dealer_cases h3 h4 with ⟨a, b, c⟩ | ⟨a, op, x, b, c, d⟩ <;> simp [shownOf, headOf, *, min_one, xorBytes_length]
theorem head_zero : headOf O vw₂ e₃ e j = List.replicate (headOf O vw₂ e₃ e j).length 0 ↔
    ¬ ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1 := by
  rcases dealer_cases h3 h4 with ⟨a, b, c⟩ | ⟨a, op, x, b, c, d⟩
  · simp [headOf, b]
  · simp only [headOf, b, c, Option.elim_some, xorBytes_length, length_B, min_self, xor_zero]
    simp [eq_comm]
theorem image_shown {C : PieceSet (G φ κ)} (hC : C ∈ dealtBy j) : ∃ hk : (dealtBy j).idxOf C < (shownOf O vw₂ e₃ e j).length,
    imageOf O vw₂ e₃ e C = Wide.read (shownOf O vw₂ e₃ e j)[(dealtBy j).idxOf C] := by
  have hk := List.idxOf_lt_length_of_mem hC
  refine ⟨(shown_length O vw₂ h3 h4).1 ▸ hk, ?_⟩
  rcases dealer_cases h3 h4 with ⟨a, b, c⟩ | ⟨a, op, x, b, c, d⟩
  · simp [a] at hC
  · simp only [imageOf, (mem_dealtBy j C).1 hC, b, c, shownOf, Option.bind_eq_bind, Option.bind_some, Option.elim_some, List.getElem_zipWith]
    rw [List.getElem?_eq_getElem (d ▸ hk), List.getElem?_eq_getElem (by simpa using hk), Option.bind_some, Option.bind_some]
theorem shown_read : (∀ x ∈ shownOf O vw₂ e₃ e j, (Wide.read x).isSome) ↔ ¬ ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none := by
  refine ⟨fun h ⟨C, hC, hn⟩ => ?_, fun h x hx => ?_⟩
  · obtain ⟨hk, e'⟩ := image_shown O vw₂ h3 h4 hC
    have := h _ (List.getElem_mem hk)
    rw [← e', hn] at this; cases this
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < (dealtBy j).length := (shown_length O vw₂ h3 h4).1 ▸ hk
    obtain ⟨_, e'⟩ := image_shown O vw₂ h3 h4 (List.getElem_mem hk')
    simp only [(dealtBy_nodup j).idxOf_getElem k hk'] at e'
    exact Option.isSome_iff_ne_none.2 fun c => h ⟨_, List.getElem_mem hk', e'.trans c⟩
end
theorem three_parts {j : Party (G φ κ)} {m : ThirdEntry (G φ κ)} (h : Shaped j (.three m)) :
    (digs m.tags).length = 64 * (above j).length ∧ (idsBytes (wire φ κ) m.rootId m.pairIds m.sessionKey).length = idsLen j := by
  obtain ⟨a, b⟩ := listed_iff.1 h.2.1
  refine ⟨by rw [digs_length, h.1], ?_⟩
  simp only [idsBytes, b, Option.elim, List.append_nil, List.length_append, length_B, digs_length, a, idsLen]; ring

/-! ## In the code -/
theorem has_zeros_spec (x : Slice U8) {h y : Bytes} (hx : bytes x.val = h ++ y) (hl : h.length = 64 ∨ h = [] ∧ y = []) :
    transcript.has_zeros x ⦃ r => r = true ↔ h = List.replicate h.length 0 ⦄ := by
  unfold transcript.has_zeros
  have hl' := length_of hx
  rw [List.length_append] at hl'
  step as ⟨n, hn⟩
  have hn' : n.val = h.length := by
    rw [hn]; rcases hl with a | ⟨rfl, rfl⟩ <;> simp at hl' ⊢ <;> omega
  have : n.val ≤ 64 := by rcases hl with a | ⟨rfl, rfl⟩ <;> simp_all
  step as ⟨s, hs, _⟩
  step as ⟨s1, hs1, _⟩
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, hs, hs1]
  simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes_take, hx, hn', List.take_left']
  rw [Array.val_to_slice, Array.repeat_val, bytes, List.map_replicate, List.take_replicate, min_eq_left (hn' ▸ this)]; rfl
theorem has_images_spec (x : Slice U8) {h : Bytes} {L : List Wide} (hx : bytes x.val = h ++ L.flatMap wide)
    (hl : h.length = 64 ∨ h = [] ∧ L = []) : transcript.has_images x ⦃ r => r = true ↔ ∀ y ∈ L, (Wide.read y).isSome ⦄ := by
  unfold transcript.has_images
  have hl' := length_of hx
  rw [List.length_append, flatMap_wide_length] at hl'
  step as ⟨n, hn⟩
  have hn' : n.val = h.length := by
    rw [hn]; rcases hl with a | ⟨rfl, rfl⟩ <;> simp at hl' ⊢ <;> omega
  step as ⟨s, hs, _⟩
  have hs' : bytes s.val = L.flatMap wide := by rw [hs, bytes_drop, hx, hn', List.drop_left]
  have h1 := length_of hs'
  rw [flatMap_wide_length] at h1
  step as ⟨c, hc⟩
  have hc' : c.val = 8 * L.length := by rw [hc]; simp [h1]; omega
  refine spec_bind (pack_take_spec s _ c (by simp) (by simp [hc', h1]; omega)) fun v ⟨v1, v2, _⟩ => ?_
  refine spec_mono (pack_below_spec _ _) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← fields_below, ← hs', Slice.length, deref_val, v1, hc']
  refine forall₂_congr fun i hi => ?_
  rw [v2 i (hc' ▸ hi), show fips.Q.val = q by unfold fips.Q; rfl]
  exact Int.ofNat_lt

variable (hX : Computes φ O) {t : transcript.Transcript} (hd : IsDesc O t.d p) {vw₂ : Dig} (hv : (t.views.val.map dig)[2]? = some vw₂)
include hX hd hv
theorem image_pad_spec {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) (x : Slice U8) (hx : x.val.length ≤ 48) (n : Usize) :
    transcript.Transcript.image_pad t a x n ⦃ r => bytes r.val =
      first (O.shake256 (frame (pre ++ "dkg/image") [vw₂.bytes, le16 (number j), bytes x.val])) n.val ⦄ := by
  unfold transcript.Transcript.image_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "dkg/image" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (views_spec 2#usize hv) fun w hw => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ ha.num (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ rfl (by simp) (by simp; omega)) fun f hf => ?_
  rw [hw] at hf
  exact stream_frame hX hf.1 _
omit hX hd hv in
theorem pad_bytes (j : Party (G φ κ)) (op : Seed) :
    first (O.shake256 (frame (pre ++ "dkg/image") [vw₂.bytes, le16 (number j), op.bytes])) (64 + 5888 * (dealtBy j).length) =
      (hk O (.image vw₂ j op)).1.bytes ++ (List.ofFn (hk O (.image vw₂ j op)).2).flatMap wide := by
  rw [first, cut_add, ← cut_images]; rfl
variable {e₃ : Party (G φ κ) → ThirdEntry (G φ κ)} (h3 : Holds t 3 fun j => .three (e₃ j)) {e : Party (G φ κ) → Option Seed}
include h3
theorem opened_spec {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) (x : Slice U8) (h4 : Shaped j (.four (e j)))
    (hx : bytes x.val = eb (φ := φ) (κ := κ) (.four (e j))) :
    transcript.Transcript.opened t a x ⦃ r => bytes r.val = openedOf O vw₂ e₃ e j ⦄ := by
  unfold transcript.Transcript.opened
  obtain ⟨_, -, -, hs⟩ := id h3
  have := small hd.row j j; have := usize_big; have hn := hd.row.n; have ha' : a.val = j.val + 1 := ha
  obtain ⟨p1, p2⟩ := three_parts (hs j)
  refine spec_bind (entry_spec (k := 3#usize) h3 (by simp) ha) fun s hs' => ?_
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3'⟩
  refine spec_bind (ids_len_row hd.row ha) fun c hc => ?_
  have hc' := hc
  unfold idsLen at hc'
  step as ⟨x4, h4'⟩
  have e4 : x4.val = (digs (e₃ j).tags ++ idsBytes (wire φ κ) (e₃ j).rootId (e₃ j).pairIds (e₃ j).sessionKey).length := by
    rw [List.length_append, p1, p2]; omega
  have : x4.val ≤ s.length := by rw [e4, Slice.length, length_of hs', eb, entryBytes, List.length_append (bs := Option.elim ..)]; omega
  step as ⟨y, hy, _⟩
  have hy' : bytes y.val = (e₃ j).images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide := by
    rw [hy, bytes_drop, hs', e4]; exact List.drop_left
  have hxl : x.val.length ≤ 48 := by rw [length_of hx, entry_length h4]; simp only [entryLen, roundNo]; simp
  refine spec_bind (image_pad_spec hX hd hv ha x hxl _) fun w hw => ?_
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have ho' : bytes o.slice.val = _ := (congrArg bytes ho).trans (by rw [deref_val, hw])
  refine spec_bind (xor_spec _ _ (by rw [length_of ho']; simp [first])) fun z hz => (spec_ok _).2 ?_
  rw [vec_mk_val, hz, ho', hy', hx, Slice.len_val, Slice.length, length_of hy']
  rcases dealer_cases (hs j) h4 with ⟨b1, b2, b3⟩ | ⟨b1, op, m, b2, b3, b4⟩
  · simp [openedOf, headOf, shownOf, b2, b3, xorBytes]
  · simp only [openedOf, headOf, shownOf, b2, b3, Option.elim_some, List.length_append, length_B, flatMap_wide_length, b4, eb, entryBytes]
    rw [pad_bytes, xorBytes_append (by simp), flatMap_wide_xor, xorBytes_comm (List.flatMap ..)]
theorem all_opened_spec (l : Slice transcript.Listed) (hl : AreListed l.val fun j => .four (e j)) :
    transcript.Transcript.all_opened t l ⦃ r => owned r.val = (parties _).map (openedOf O vw₂ e₃ e) ⦄ := by
  unfold transcript.Transcript.all_opened transcript.Transcript.all_opened_loop
  have := hd.row.sizes; have h0 := hl.length; have := usize_big
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => owned x.val) (parties (G φ κ)) (openedOf O vw₂ e₃ e)
    _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => by simpa [owned] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.Transcript.all_opened_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    refine spec_bind (opened_spec hX hd hv h3 (party_at a b hk (by omega)) _ (hl.2 _) (by rw [deref_val, hy]; exact hl.get _ hk)) fun z hz => ?_
    simp [owned] at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, owned, hz]⟩
  · intro it it' x e'
    unfold transcript.Transcript.all_opened_loop.body
    simp [e']
variable (h4 : ∀ j, Shaped j (.four (e j))) (s : Slice (alloc.vec.Vec U8)) (hs : owned s.val = (parties _).map (openedOf O vw₂ e₃ e))
include h4 hs
omit hX hv in
theorem strings_cases (j : Party (G φ κ)) : (headOf O vw₂ e₃ e j).length = 64 ∨ headOf O vw₂ e₃ e j = [] ∧ shownOf O vw₂ e₃ e j = [] := by
  obtain ⟨_, -, -, h⟩ := h3
  obtain ⟨a, b⟩ := shown_length O vw₂ (h j) (h4 j)
  rcases Nat.eq_zero_or_pos (dealtBy j).length with c | c
  · exact .inr ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  · exact .inl (by omega)
theorem unopened_spec : transcript.unopened s ⦃ r => r.val = leastIn (parties _) fun j =>
    ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1 ⦄ := by
  unfold transcript.unopened transcript.unopened_loop
  have := hd.row.sizes
  have h0 : s.val.length = (parties (G φ κ)).length := by simpa [owned] using congrArg List.length hs
  obtain ⟨_, -, -, h⟩ := id h3
  refine first_loop _ _ _ _ ((Slice.len_val _).trans h0) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.unopened_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    refine spec_bind (slice_index s a (by omega)) fun y hy => ?_
    refine spec_bind (has_zeros_spec _ (by rw [deref_val, hy]; exact owned_get hs hk)
      ((strings_cases hd h3 h4 s hs _).imp_right fun c => ⟨c.1, by rw [c.2]; rfl⟩)) fun z hz => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (hz.trans (head_zero O vw₂ (h _) (h4 _))) (by omega)
  · intro it it' x e'
    unfold transcript.unopened_loop.body
    simp [e']
theorem too_wide_spec : transcript.too_wide s ⦃ r => r.val = leastIn (parties _) fun j => ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none ⦄ := by
  unfold transcript.too_wide transcript.too_wide_loop
  have := hd.row.sizes
  have h0 : s.val.length = (parties (G φ κ)).length := by simpa [owned] using congrArg List.length hs
  obtain ⟨_, -, -, h⟩ := id h3
  refine first_loop _ _ _ _ ((Slice.len_val _).trans h0) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.too_wide_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    refine spec_bind (slice_index s a (by omega)) fun y hy => ?_
    refine spec_bind (has_images_spec _ (by rw [deref_val, hy]; exact owned_get hs hk) (strings_cases hd h3 h4 s hs _)) fun z hz => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (hz.trans (shown_read O vw₂ (h _) (h4 _))) (by omega)
  · intro it it' x e'
    unfold transcript.too_wide_loop.body
    simp [e']
theorem put_image_spec (hr : ∀ j, ¬ ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1)
    (out : alloc.vec.Vec U8) (ho : out.val.length + 5888 ≤ Usize.max) : transcript.Transcript.put_image t s c out
      ⦃ r => bytes r.val = bytes out.val ++ wide (Wide.of ((imageOf O vw₂ e₃ e C).getD 0)) ⦄ := by
  unfold transcript.Transcript.put_image
  obtain ⟨t1, t2, t3⟩ := hd.row.sizes
  obtain ⟨j, hj⟩ := dealer_some (G := G φ κ) (by show 1 ≤ ρ.t; omega) t2 C
  have hC := (mem_dealtBy j C).2 hj
  obtain ⟨_, -, -, h⟩ := id h3
  obtain ⟨hk, hi⟩ := image_shown O vw₂ (h j) (h4 j) hC
  obtain ⟨l1, l2⟩ := shown_length O vw₂ (h j) (h4 j)
  have := small hd.row j j; have := usize_big
  have h0 : s.val.length = ρ.n := by simpa [owned] using congrArg List.length hs
  refine spec_bind (dealer_model hc hj) fun a ha => spec_bind (image_len_row hd.row) fun n hn => ?_
  have ha' : a.val = j.val + 1 := ha
  refine spec_bind (dealt_row hd.row ha) fun v hv' => spec_bind (index_spec _ _) fun k hk' => ?_
  rw [deref_val, hv'.idxOf hc] at hk'
  have : n.val * k.val ≤ 5888 * 35 := by rw [hn]; omega
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3'⟩
  step as ⟨x4, h4'⟩
  refine spec_bind (slice_index s x4 (by omega)) fun y hy => spec_bind (image_len_row hd.row) fun m hm => ?_
  have hy' : bytes y.val = openedOf O vw₂ e₃ e j := by
    have := owned_get hs (k := j.val) (by simp)
    rw [party_get] at this
    rw [hy, show x4.val = j.val by omega, this]
  have hl := length_of hy'
  rw [openedOf, List.length_append, flatMap_wide_length] at hl
  rw [hn] at h1
  step as ⟨x5, h5⟩
  step as ⟨z, hz, hz'⟩
  have hz1 : bytes z.val = wide (shownOf O vw₂ e₃ e j)[(dealtBy j).idxOf C] := by
    rw [hz, List.slice, bytes_take, bytes_drop]
    erw [hy']
    rw [h5, hm, Nat.add_sub_cancel_left, h2, h1, hk', ← List.drop_drop, openedOf, List.drop_left' (by omega), drop_flatMap_wide,
      List.drop_eq_getElem_cons hk, List.flatMap_cons, List.take_left' (by simp)]
  have := length_of hz1
  rw [wide_length] at this
  step as ⟨r, hr'⟩
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun c => hr j ⟨C, hC, c⟩
  rw [hr', bytes_append, hz1, hu, Option.getD_some, of_read (hi ▸ hu)]
omit h4 hs hv in
theorem ids_spec {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) : transcript.Transcript.ids t a
    ⦃ r => bytes r.val = idsBytes (wire φ κ) (e₃ j).rootId (e₃ j).pairIds (e₃ j).sessionKey ⦄ := by
  unfold transcript.Transcript.ids
  obtain ⟨_, -, -, hs⟩ := id h3
  have := small hd.row j j; have := usize_big; have hn := hd.row.n; have ha' : a.val = j.val + 1 := ha
  obtain ⟨p1, p2⟩ := three_parts (hs j)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3'⟩
  refine spec_bind (entry_spec (k := 3#usize) h3 (by simp) ha) fun s hs' => spec_bind (ids_len_row hd.row ha) fun c hc => ?_
  have hc' := hc
  unfold idsLen at hc'
  step as ⟨x4, h4'⟩
  have : x4.val ≤ s.length := by
    rw [Slice.length, length_of hs', eb, entryBytes, List.length_append, List.length_append, p1, p2]; omega
  step as ⟨y, hy, _⟩
  rw [hy, List.slice, bytes_take, bytes_drop, hs', h4', Nat.add_sub_cancel_left, eb, entryBytes, List.append_assoc,
    List.drop_left' (by omega), List.take_left' (by omega)]
theorem publish_spec (hr : ∀ j, ¬ ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none) : transcript.Transcript.publish t s
    ⦃ r => bytes r.val = publicBytes (wire φ κ) (published O vw₂ e₃ e (key t.rho) (dig t.sid)) ⦄ := by
  unfold transcript.Transcript.publish transcript.Transcript.put_ids transcript.Transcript.put_ids_loop
    transcript.Transcript.put_images transcript.Transcript.put_images_loop
  obtain ⟨t1, t2, t3⟩ := hd.row.sizes
  obtain ⟨_, -, -, h⟩ := id h3
  have := usize_big; have hn := hd.row.n
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  step as ⟨n, hn'⟩
  have hI : ((parties (G φ κ)).flatMap fun j => idsBytes (wire φ κ) (e₃ j).rootId (e₃ j).pairIds (e₃ j).sessionKey).length ≤ 8 * 576 := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 576 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have := small hd.row j j
    rw [(three_parts (h j)).2, idsLen]; omega
  refine spec_bind (grow_loop steps16 (fun x : alloc.vec.Vec U8 => bytes x.val) (parties (G φ κ))
    (fun j => idsBytes (wire φ κ) (e₃ j).rootId (e₃ j).pairIds (e₃ j).sessionKey) _ _ _ _ (by simp; omega) ?_ ?_) fun o1 h1 => ?_
  · intro a it it' x k hk e1 e' hx
    unfold transcript.Transcript.put_ids_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (ids_spec hX hd h3 (j := (parties _)[k]) (by rw [IsParty, rising_parties k hk, e1]; simp; omega)) fun y hy => ?_
    have := length_of hy
    simp only [Rust.bytes_length, ho, List.length_append, Array.val_to_slice, List.Vector.length_val] at hx
    step as ⟨r, hr'⟩
    exact ⟨_, rfl, by rw [hr', bytes_append, hy]⟩
  · intro it it' x e'
    unfold transcript.Transcript.put_ids_loop.body
    simp [e']
  refine spec_bind (pieces_model (G φ κ) hd.row.t hn (by show 1 ≤ ρ.t; omega) (by show ρ.n ≤ 16; omega)) fun v hv' => ?_
  have hl := hv'.length
  have hP := pieceSets_le (G := G φ κ) t3
  have l1 := length_of h1
  simp only [Rust.bytes_length, ho, List.length_append, Array.val_to_slice, List.Vector.length_val] at l1
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (pieceSets (G φ κ))
    (fun C => wide (Wide.of ((imageOf O vw₂ e₃ e C).getD 0))) _ _ _ _ (by simp [hl]) ?_ ?_) fun r hr' => ?_
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.Transcript.put_images_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (slice_index _ a (by simpa [hl] using hk)) fun c hc => ?_
    rw [← List.flatMap_map, flatMap_wide_length, List.length_map, wide_length, Rust.bytes_length, Rust.bytes_length] at hx
    exact spec_bind (put_image_spec hX hd hv h3 h4 s hs hr (by rw [hc, deref_val]; exact hv'.get hk) x (by scalar_tac))
      fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
  · intro it it' x e'
    unfold transcript.Transcript.put_images_loop.body
    simp [e']
  · rw [hr', h1, ho, bytes_append, key_slice, dig_slice]; rfl
end Rime.Mldsa87.MaskedForm.Tie.Keygen
