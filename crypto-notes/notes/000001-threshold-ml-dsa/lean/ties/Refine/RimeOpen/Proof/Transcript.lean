import Refine.Rime.Proof.Transcript
-- Copied from Refine/Rime for the open form; see Refine/RimeOpen/Statement.
import Refine.RimeOpen.Proof.KeygenForms
import Refine.RimeOpen.Proof.Entries
import Refine.RimeOpen.Proof.Params
import Refine.RimeOpen.Proof.Frame
import Refine.RimeOpen.Proof.GroupAbs
import Refine.Rime.Proof.KeygenLoops
import Rust.Rime.Funs.Transcript
/-! # transcript.rs: parts of strings, lengths and hash calls -/
noncomputable section
namespace Rime.Tie.OpenTie.Keygen
open Rime.Tie.Keygen hiding join_bytes extend_bytes owned_get parties_len require_spec convict_spec total_spec parts_spec concat_spec succ_n dealt_row sent_row held_row small private_len_spec entry_len_spec listedLen_le parcelLen_le listed_len_spec listed_lens_spec hk_short h_short part_short word_short entry_digest_spec deal_digest_spec coin_digest_spec
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
theorem isParty_num {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : j.val = number i := h
set_option linter.unusedSectionVars false

theorem join_bytes {a b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y) (h : x.length + y.length ≤ 2 ^ 31) :
    pack.join a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  exact spec_mono (pack_join_spec a b (by simp only [Slice.length]; omega)) fun r hr => by rw [hr, bytes_append, ha, hb]
theorem extend_bytes {a : alloc.vec.Vec U8} {b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y)
    (h : x.length + y.length ≤ 2 ^ 31) : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  step as ⟨r, hr⟩
  rw [hr, bytes_append, ha, hb]
theorem owned_get {v : List (alloc.vec.Vec U8)} {ι : Type} {L : List ι} {f : ι → Bytes} (h : owned v = L.map f) {k : ℕ} (hk : k < L.length) :
    bytes (v[k]!).val = f L[k] := by
  have hl : v.length = L.length := by simpa [owned] using congrArg List.length h
  have := congrArg (·[k]?) h
  simp only [owned, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hl ▸ hk), Option.map_some] at this
  rw [getElem!_pos v k (hl ▸ hk)]; exact Option.some.inj this

@[simp] theorem parties_len : (parties (G φ κ)).length = ℓ.n := parties_length
theorem require_spec (r : U16) (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) (h : r.val = leastIn l fails) :
    transcript.require r ⦃ x => (unnamed l fails).elim (x = .Ok ()) (Refuses x) ⦄ := by
  unfold transcript.require unnamed leastIn at *
  cases e : l.find? fun j => decide (fails j) with
  | none => rw [e] at h; rw [if_pos (UScalar.eq_of_val_eq h)]; exact (spec_ok _).2 rfl
  | some j =>
    rw [e] at h
    rw [if_neg fun c => by rw [c] at h; simp at h]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem convict_spec (r : U16) (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) (h : r.val = leastIn l fails) :
    transcript.convict r ⦃ x => (naming l fails).elim (x = .Ok ()) (Refuses x) ⦄ := by
  unfold transcript.convict naming leastIn at *
  cases e : l.find? fun j => decide (fails j) with
  | none => rw [e] at h; rw [if_pos (UScalar.eq_of_val_eq h)]; exact (spec_ok _).2 rfl
  | some j =>
    rw [e] at h
    rw [if_neg fun c => by rw [c] at h; simp at h]
    exact (spec_ok _).2 ⟨_, rfl, congrArg Why.party h⟩

/-! ## Parts -/
theorem total_spec (lens : Slice Usize) (h : (nats lens.val).sum ≤ Usize.max) : transcript.total lens ⦃ r => r.val = (nats lens.val).sum ⦄ := by
  unfold transcript.total transcript.total_loop
  refine list_loop stepsSize lens.val.length _ (fun k (x : Usize) => x.val = ((nats lens.val).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x k hk e1 e hx
    obtain rfl : k = i.val := by simpa using e1.symm
    unfold transcript.total_loop.body
    simp only [e, bind_tc_ok]
    have h1 := List.sum_take_succ (nats lens.val) i.val (by simpa using hk)
    have h2 := List.sum_take_add_sum_drop (nats lens.val) (i.val + 1)
    have h3 : (nats lens.val)[i.val]'(by simpa using hk) = (lens.val[i.val]).val := by simp [nats]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, h1, h3, hx, hy]⟩
  · intro it it' x e hx
    unfold transcript.total_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx, List.take_of_length_le (by simp)]⟩
theorem parts_spec (b : Slice U8) (lens : Slice Usize) (h : (nats lens.val).sum = b.val.length) :
    transcript.parts b lens ⦃ r => owned r.val = cuts (nats lens.val) (bytes b.val) ⦄ := by
  unfold transcript.parts transcript.parts_loop
  refine list_loop stepsSize lens.val.length _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
    x.2.val = ((nats lens.val).take k).sum ∧ owned x.1.val = cuts ((nats lens.val).take k) (bytes b.val) ∧ x.1.val.length = k)
    _ _ _ _ (by simp) (by simp [owned, cuts]) ?_ ?_
  · rintro i it it' ⟨out, at'⟩ k hk e1 e ⟨h1, h2, h3⟩
    obtain rfl : k = i.val := by simpa using e1.symm
    unfold transcript.parts_loop.body
    simp only [e, bind_tc_ok]
    have hk' : i.val < (nats lens.val).length := by simpa using hk
    have h4 := List.sum_take_succ (nats lens.val) i.val hk'
    have h5 := List.sum_take_add_sum_drop (nats lens.val) (i.val + 1)
    have h6 : (nats lens.val)[i.val] = (lens.val[i.val]).val := by simp [nats]
    have := b.property
    have := lens.property
    dsimp only at h1 h2 h3
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨v, hv⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by rw [hz, h4, h6, h1, hy], ?_, by simp [ho, h3]⟩
    rw [List.take_succ_eq_append_getElem hk', cuts_concat, ho, ← h2, ← h1, h6]
    simp [owned, hv, hs, List.slice, hz, hy, bytes_take, bytes_drop]
  · rintro it it' ⟨out, at'⟩ e ⟨-, h2, -⟩
    unfold transcript.parts_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp)]⟩
theorem concat_spec (l : Slice (alloc.vec.Vec U8)) (h : (owned l.val).flatten.length ≤ Usize.max) :
    transcript.concat l ⦃ r => bytes r.val = (owned l.val).flatten ⦄ := by
  unfold transcript.concat transcript.concat_loop
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) l.val (fun x => bytes x.val) _ _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x k hk e1 e hx
    obtain rfl : k = i.val := by simpa using e1.symm
    unfold transcript.concat_loop.body
    simp only [e, bind_tc_ok]
    rw [List.flatMap_def] at hx
    step as ⟨v, hv⟩
    step as ⟨o, ho⟩
    · simp [hv] at hx ⊢; simp [owned] at h; omega
    exact ⟨_, rfl, by simp [ho, hv]⟩
  · intro it it' x e
    unfold transcript.concat_loop.body
    simp [e]
  · intro r hr; simpa [owned, List.flatMap_def] using hr

/-! ## Lengths -/
section
variable {row : params.Row} (hr : IsLine row ℓ) {a b : U16} {i j : Party (G φ κ)}
include hr
theorem succ_n : row.n + 1#u16 ⦃ (m : U16) => m.val = ℓ.n + 1 ⦄ := by
  have := hr.sizes; have := hr.n
  step*
theorem dealt_row (ha : IsParty a i) : sets.dealt row.t row.n a ⦃ r => ArePieces r.val (dealtBy i) ⦄ :=
  have := hr.sizes
  dealt_model (G φ κ) hr.t hr.n (by show 1 ≤ ℓ.t; omega) this.2.1 (by show ℓ.n ≤ 16; omega) ha
theorem sent_row (ha : IsParty a i) (hb : IsParty b j) : sets.sent row.t row.n a b ⦃ r => ArePieces r.val (sent i j) ⦄ :=
  have := hr.sizes
  sent_model (G φ κ) hr.t hr.n (by show 1 ≤ ℓ.t; omega) this.2.1 (by show ℓ.n ≤ 16; omega) ha hb
theorem held_row (ha : IsParty a i) : sets.held row.t row.n a ⦃ r => ArePieces r.val (held i) ⦄ :=
  have := hr.sizes
  held_model (G φ κ) hr.t hr.n (by show 1 ≤ ℓ.t; omega) (by show ℓ.n ≤ 16; omega) ha
theorem small (i j : Party (G φ κ)) : (above i).length + i.val + 1 = ℓ.n ∧ ℓ.n ≤ 5 ∧ (sent i j).length ≤ (dealtBy i).length ∧
    (dealtBy i).length ≤ (held i).length ∧ (held i).length ≤ 6 ∧ (pieceSets (G φ κ)).length ≤ 10 := by
  have h := hr.sizes.2.2
  have : i.val < ℓ.n := i.2
  exact ⟨by rw [above_length]; show ℓ.n - 1 - i.val + i.val + 1 = ℓ.n; omega, h, sent_le i j, dealtBy_le i, held_le_six h i, pieceSets_le h⟩
theorem private_len_spec (ha : IsParty a i) (hb : IsParty b j) : transcript.private_len row a b ⦃ r => r.val = parcelLen i j ⦄ := by
  unfold transcript.private_len
  have := small hr i j; have := kem_val; have := usize_big
  refine spec_bind (sent_row hr ha hb) fun v hv => ?_
  have := hv.length
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, parcelLen]; simp [*]
theorem entry_len_spec (k : U16) (ha : IsParty a i) : transcript.entry_len row k a ⦃ r => r.val = entryLen k.val i ⦄ := by
  unfold transcript.entry_len
  have := small hr i i; have := kem_val; have := usize_big
  have hn := hr.n; have ha' : a.val = i.val + 1 := ha
  refine spec_bind (dealt_row hr ha) fun v hv => ?_
  have hl := hv.length
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hy' : y.val = (above i).length := by omega
  split
  · refine spec_bind (coin_len_row hr) fun c hc => ?_
    step*
    show _ = 96 + 64 * _; omega
  · step*
    show _ = 1600; omega
  · step as ⟨z, hz⟩
    refine spec_bind (ids_len_row hr ha) fun c hc => ?_
    unfold idsLen at hc
    step as ⟨z1, h1⟩
    step as ⟨z2, h2⟩
    step as ⟨z3, h3⟩
    step as ⟨z4, h4⟩
    refine spec_bind (image_len_row hr) fun c' hc' => ?_
    step as ⟨z5, h5⟩
    step as ⟨z6, h6⟩
    show _ = 64 * _ + idsLen i + 64 * _ + 4416 * _
    simp [idsLen, h6, h5, h4, h3, h2, h1, hz, hy', hc, hc', hl]
  · rename_i n1 n2 n3
    have m1 : k.val ≠ 1 := fun c => n1 (UScalar.eq_of_val_eq c)
    have m2 : k.val ≠ 2 := fun c => n2 (UScalar.eq_of_val_eq c)
    have m3 : k.val ≠ 3 := fun c => n3 (UScalar.eq_of_val_eq c)
    simp only [gate.dealers_below, hr.bound, Bool.false_eq_true, if_false, bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨z0, h0⟩
    step as ⟨z1, h1⟩
    rw [entryLen, if_neg m1, if_neg m2, if_neg m3, h1, h0, hz]; simp [hl]
theorem listedLen_le (k : ℕ) (i : Party (G φ κ)) : listedLen k i ≤ 2 ^ 15 := by
  have := small hr i i
  unfold listedLen entryLen sigLen idsLen; split_ifs <;> omega
theorem parcelLen_le (i j : Party (G φ κ)) : parcelLen i j ≤ 2 ^ 11 := by
  have := small hr i j
  unfold parcelLen; omega
end
section
variable {t : transcript.Transcript} (hr : IsLine t.d.row ℓ)
include hr
theorem listed_len_spec {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) :
    transcript.Transcript.listed_len t a ⦃ r => r.val = listedLen t.round.val i ⦄ := by
  unfold transcript.Transcript.listed_len
  have := listedLen_le hr t.round.val i; have := usize_big
  refine spec_bind (entry_len_spec hr t.round ha) fun x hx => spec_bind (sig_len_spec t) fun y hy => ?_
  unfold listedLen at *
  step*
  all_goals (rw [hx, hy] at *; simp only [Tie.sigLen, sigLen] at *; first | omega | rfl)
theorem listed_lens_spec (e : U16) (he : e.val = ℓ.n + 1) :
    transcript.Transcript.listed_lens t e ⦃ r => nats r.val = (parties (G φ κ)).map (listedLen t.round.val) ⦄ := by
  unfold transcript.Transcript.listed_lens transcript.Transcript.listed_lens_loop
  have := hr.sizes; have := usize_big
  refine spec_mono (push_loop steps16 (fun x : alloc.vec.Vec Usize => nats x.val) (parties (G φ κ)) (listedLen t.round.val) _ _ _ _
    (by simp [he]; omega) ?_ ?_) fun r h => by simpa [nats] using h
  · intro a it it' x k hk e1 e hx
    unfold transcript.Transcript.listed_lens_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (listed_len_spec hr (i := (parties _)[k]) (by rw [IsParty, rising_parties k hk, e1]; simp; omega)) fun y hy => ?_
    step as ⟨o, ho⟩
    · simp at hx hk; scalar_tac
    exact ⟨_, rfl, by simp [ho, nats, hy]⟩
  · intro it it' x e
    unfold transcript.Transcript.listed_lens_loop.body
    simp [e]
end

/-! ## Framed inputs whose parts are short -/
theorem hk_short (nm head : String) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) (e : "rime/keygen/" ++ nm = head) :
    frame.hk tag ⦃ f => Short f head [] ⦄ := spec_mono (hk_frame nm tag h hl) fun _ h => ⟨e ▸ h.1, h.2.le⟩
theorem h_short (nm : String) {row : params.Row} (hr : IsLine row ℓ) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) :
    frame.h row tag ⦃ f => Short f (pre ++ nm) [] ⦄ := spec_mono (h_frame nm hr tag h hl) fun _ h => ⟨h.1, h.2.le⟩
theorem part_short {f : frame.Framed} {head parts} (hf : Short f head parts) (x : Slice U8) {y : Bytes} (hy : bytes x.val = y)
    (hp : parts.length ≤ 10) (hx : y.length ≤ 2 ^ 20) : frame.Framed.part f x ⦃ g => Short g head (parts ++ [y]) ⦄ := by
  have := usize_big; have := hf.2; have := length_of hy
  refine spec_mono (part_frame hf.1 x (by omega)) fun g h => ⟨hy ▸ h.1, ?_⟩
  rw [h.2, List.length_append, List.length_singleton, add_mul]; omega
theorem word_short {f : frame.Framed} {head parts} (hf : Short f head parts) (x : U16) {n : ℕ} (hn : x.val = n)
    (hp : parts.length ≤ 10) : frame.Framed.word f x ⦃ g => Short g head (parts ++ [le16 n]) ⦄ := by
  have := usize_big; have := hf.2
  refine spec_mono (word_frame hf.1 x (by omega)) fun g h => ⟨hn ▸ h.1, ?_⟩
  rw [h.2, List.length_append, List.length_singleton, add_mul]; omega

variable (hX : Computes φ O)
include hX
theorem entry_digest_spec (x : Slice U8) {e : Entry (G φ κ)} (h : bytes x.val = eb e) (hl : (eb e).length ≤ 2 ^ 20) :
    transcript.entry_digest x ⦃ r => dig r = hk O (.entry e) ⦄ := by
  unfold transcript.entry_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "entry" "rime/keygen/entry" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) hl) fun f hf => ?_
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
variable {t : transcript.Transcript} (hd : IsDesc O t.d p) {a b : U16} {i j : Party (G φ κ)}
include hd
theorem deal_digest_spec (ha : IsParty a i) (hb : IsParty b j) (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (hl : l.length ≤ 100) :
    transcript.Transcript.deal_digest t a b x ⦃ r => dig r = hk O (.dealDigest (pid O p) i j l) ⦄ := by
  unfold transcript.Transcript.deal_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "dkg/deal" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (isParty_num ha) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (isParty_num hb) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by rw [flat_length]; omega)) fun f hf => ?_
  rw [hd.pid] at hf
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
theorem coin_digest_spec (ha : IsParty a i) (x : Slice U8) {c : Key} (h : bytes x.val = c.bytes) :
    transcript.Transcript.coin_digest t a x ⦃ r => bytes r.val = B.bytes (n := 64) (hk O (.coin (pid O p) i c)) ⦄ := by
  unfold transcript.Transcript.coin_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "dkg/coin" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (isParty_num ha) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by simp)) fun f hf => ?_
  rw [hd.pid] at hf
  refine spec_bind (coin_len_row hd.row) fun n hn => spec_bind (stream_frame hX hf.1 _) fun w hw => ?_
  step as ⟨r, hr⟩
  rw [hr, deref_val, hw, hn]; rfl
end Rime.Tie.OpenTie.Keygen
