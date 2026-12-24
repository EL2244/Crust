import Refine.Rime.Proof.GroupNew
import Refine.Rime.Proof.Describe
import Refine.Rime.Proof.Share
import Refine.Rime.Proof.KeygenLoops
import Rust.Rime.Funs.Transcript
/-! # transcript.rs: parts of strings, lengths and hash calls -/
noncomputable section
namespace Rime.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

theorem kem_val : params.KEM.val = 1568 := by unfold params.KEM; rfl
theorem signature_val : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
theorem branch_ok {α ε : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem dig_bytes (a : Array U8 64#usize) : (dig a).bytes = bytes a.val := bytes_fixed _ (by simp)
theorem key_bytes (a : Array U8 32#usize) : (key a).bytes = bytes a.val := bytes_fixed _ (by simp)
theorem dig_of {a : Array U8 64#usize} {x : Dig} (h : bytes a.val = x.bytes) : dig a = x := inj_B.1 (by rw [dig_bytes, h])
theorem key_of {a : Array U8 32#usize} {x : Key} (h : bytes a.val = x.bytes) : key a = x := inj_B.1 (by rw [key_bytes, h])
theorem fixed_of {n : ℕ} {l : List U8} {x : B n} (h : bytes l = x.bytes) : fixed n l = x := by rw [fixed, h, fix_B]
theorem length_of {l : List U8} {x : Bytes} (h : bytes l = x) : l.length = x.length := by rw [← h, Rust.bytes_length]
theorem slice_length {n : ℕ} {s : Slice U8} {x : B n} (h : bytes s.val = x.bytes) : s.length = n := (length_of h).trans (length_B x)
theorem deref_bytes {w : alloc.vec.Vec U8} {x : Bytes} (h : bytes w.val = x) : bytes (alloc.vec.Vec.deref w).val = x := by rw [deref_val, h]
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
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem _root_.Rime.Tie.IsParty.num {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : j.val = number i := h
theorem whole {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
@[step] theorem from16_spec (x : U16) : lift (core.convert.num.FromUsizeU16.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
theorem cast16 (a : Usize) (h : a.val < 2 ^ 16) : (UScalar.cast .U16 a).val = a.val := by scalar_tac

@[step] theorem first_spec (failed j : U16) (passes : Bool) :
    transcript.first failed j passes ⦃ r => r.val = if failed.val = 0 ∧ passes = false then j.val else failed.val ⦄ := by
  unfold transcript.first
  split_ifs with h1 h2 <;> simp_all [UScalar.eq_equiv]
theorem first_turn {x b w : U16} {z : Bool} {P : Prop} {_ : Decidable P} {k : ℕ} (hw : w.val = if x.val = 0 ∧ z = false then b.val else x.val)
    (hz : z = true ↔ ¬ P) (hb : b.val = k + 1) : w.val = if x.val = 0 ∧ P then k + 1 else x.val := by
  rw [hw, hb]; exact if_congr (and_congr_right fun _ => by cases z <;> simp_all) rfl rfl
@[simp] theorem parties_len : (parties (G φ κ)).length = ρ.n := parties_length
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
theorem split_spec (b : Slice U8) (lens : Slice Usize) (w : Abort) (h : (nats lens.val).sum ≤ Usize.max) :
    transcript.split b lens w ⦃ r => if (nats lens.val).sum = b.val.length then
      Gives r fun x => owned x.val = cuts (nats lens.val) (bytes b.val) else r = .Err w ⦄ := by
  unfold transcript.split
  refine spec_bind (total_spec lens h) fun i hi => ?_
  dsimp only
  split_ifs with c1 c2 c2
  · exact spec_bind (parts_spec b lens c2) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
  · exact absurd (by rw [← hi, c1]; simp) c2
  · exact absurd (UScalar.eq_of_val_eq (by rw [hi, c2]; simp)) c1
  · exact (spec_ok _).2 rfl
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
variable {row : params.Row} (hr : IsRow row ρ) {a b : U16} {i j : Party (G φ κ)}
include hr
theorem succ_n : row.n + 1#u16 ⦃ (m : U16) => m.val = ρ.n + 1 ⦄ := by
  have := hr.sizes; have := hr.n
  step*
theorem dealt_row (ha : IsParty a i) : sets.dealt row.t row.n a ⦃ r => ArePieces r.val (dealtBy i) ⦄ :=
  have := hr.sizes
  dealt_model (G φ κ) hr.t hr.n (by show 1 ≤ ρ.t; omega) this.2.1 (by show ρ.n ≤ 16; omega) ha
theorem sent_row (ha : IsParty a i) (hb : IsParty b j) : sets.sent row.t row.n a b ⦃ r => ArePieces r.val (sent i j) ⦄ :=
  have := hr.sizes
  sent_model (G φ κ) hr.t hr.n (by show 1 ≤ ρ.t; omega) this.2.1 (by show ρ.n ≤ 16; omega) ha hb
theorem held_row (ha : IsParty a i) : sets.held row.t row.n a ⦃ r => ArePieces r.val (held i) ⦄ :=
  have := hr.sizes
  held_model (G φ κ) hr.t hr.n (by show 1 ≤ ρ.t; omega) (by show ρ.n ≤ 16; omega) ha
theorem small (i j : Party (G φ κ)) : (above i).length + i.val + 1 = ρ.n ∧ ρ.n ≤ 5 ∧ (sent i j).length ≤ (dealtBy i).length ∧
    (dealtBy i).length ≤ (held i).length ∧ (held i).length ≤ 6 ∧ (pieceSets (G φ κ)).length ≤ 10 := by
  have h := hr.sizes.2.2
  have : i.val < ρ.n := i.2
  exact ⟨by rw [above_length]; show ρ.n - 1 - i.val + i.val + 1 = ρ.n; omega, h, sent_le i j, dealtBy_le i, held_le_six h i, pieceSets_le h⟩
theorem private_len_spec (ha : IsParty a i) (hb : IsParty b j) : transcript.private_len row a b ⦃ r => r.val = parcelLen i j ⦄ := by
  unfold transcript.private_len
  have := small hr i j; have := kem_val; have := usize_big
  refine spec_bind (sent_row hr ha hb) fun v hv => ?_
  have := hv.length
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, parcelLen]; simp [*]
theorem dealers_below_spec (ha : IsParty a i) : gate.dealers_below row a ⦃ r => r.val = if Form.bound then min i.val ρ.t else 0 ⦄ := by
  have ha' : a.val = i.val + 1 := ha
  unfold gate.dealers_below
  rw [hr.bound]
  split
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    simp [hy, hx, ha', hr.t]
  · simp
theorem entry_len_spec (k : U16) (ha : IsParty a i) : transcript.entry_len row k a ⦃ r => r.val = entryLen k.val i + gateLen k.val i ⦄ := by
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
    rw [gateLen, if_pos (.inl rfl)]
    show _ = 96 + 64 * _ + 0; omega
  · step*
    rw [gateLen, if_pos (.inr (.inl rfl))]
    show _ = 1600 + 0; omega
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
    rw [gateLen, if_pos (.inr (.inr (.inl rfl)))]
    show _ = 64 * _ + idsLen i + 64 * _ + 4416 * _ + 0
    simp [idsLen, h6, h5, h4, h3, h2, h1, hz, hy', hc, hc', hl]
  · rename_i n1 n2 n3
    have m1 : k.val ≠ 1 := fun c => n1 (UScalar.eq_of_val_eq c)
    have m2 : k.val ≠ 2 := fun c => n2 (UScalar.eq_of_val_eq c)
    have m3 : k.val ≠ 3 := fun c => n3 (UScalar.eq_of_val_eq c)
    step as ⟨z, hz⟩
    refine spec_bind (dealers_below_spec hr ha) fun c hc => ?_
    have : c.val ≤ 5 := by rw [hc]; split <;> omega
    have : z.val ≤ 1 := by rw [hz]; simp
    step as ⟨z0, h0⟩
    step as ⟨z1, h1⟩
    rw [entryLen, if_neg m1, if_neg m2, if_neg m3, h1, h0, hz, hc, gateLen, Bare]
    cases Form.bound <;> simp [hl, m1, m2, m3, mul_add]
theorem listedLen_le (k : ℕ) (i : Party (G φ κ)) : listedLen k i ≤ 2 ^ 15 := by
  have := small hr i i
  unfold listedLen entryLen sigLen idsLen; split_ifs <;> omega
theorem wireLen_le (k : ℕ) (i : Party (G φ κ)) : wireLen k i ≤ 2 ^ 15 := by
  have := small hr i i
  unfold wireLen gateLen listedLen entryLen sigLen idsLen; split_ifs <;> omega
theorem parcelLen_le (i j : Party (G φ κ)) : parcelLen i j ≤ 2 ^ 11 := by
  have := small hr i j
  unfold parcelLen; omega
end
theorem sig_len_spec (t : transcript.Transcript) : transcript.Transcript.sig_len t ⦃ r => r.val = sigLen t.round.val ⦄ := by
  unfold transcript.Transcript.sig_len sigLen
  split_ifs with a b b <;> simp_all [UScalar.eq_equiv, signature_val]
section
variable {t : transcript.Transcript} (hr : IsRow t.d.row ρ)
include hr
theorem listed_len_spec {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) :
    transcript.Transcript.listed_len t a ⦃ r => r.val = wireLen t.round.val i ⦄ := by
  unfold transcript.Transcript.listed_len
  have := wireLen_le hr t.round.val i; have := usize_big
  refine spec_bind (entry_len_spec hr t.round ha) fun x hx => spec_bind (sig_len_spec t) fun y hy => ?_
  unfold wireLen listedLen at *
  step*
theorem listed_lens_spec (e : U16) (he : e.val = ρ.n + 1) :
    transcript.Transcript.listed_lens t e ⦃ r => nats r.val = (parties (G φ κ)).map (wireLen t.round.val) ⦄ := by
  unfold transcript.Transcript.listed_lens transcript.Transcript.listed_lens_loop
  have := hr.sizes; have := usize_big
  refine spec_mono (push_loop steps16 (fun x : alloc.vec.Vec Usize => nats x.val) (parties (G φ κ)) (wireLen t.round.val) _ _ _ _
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
def Short (f : frame.Framed) (head : String) (parts : List Bytes) : Prop :=
  IsFrame f head parts ∧ f.input.val.length ≤ 64 + parts.length * (2 ^ 20 + 8)
theorem hk_short (nm head : String) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) (e : "rime/keygen/" ++ nm = head) :
    frame.hk tag ⦃ f => Short f head [] ⦄ := spec_mono (hk_frame nm tag h hl) fun _ h => ⟨e ▸ h.1, h.2.le⟩
theorem h_short (nm : String) {row : params.Row} (hr : IsRow row ρ) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) :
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
theorem dig_slice (a : Array U8 64#usize) : bytes a.to_slice.val = (dig a).bytes := by simp [dig_bytes]
theorem key_slice (a : Array U8 32#usize) : bytes a.to_slice.val = (key a).bytes := by simp [key_bytes]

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
  refine spec_bind (word_short hf _ ha.num (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ hb.num (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by rw [flat_length]; omega)) fun f hf => ?_
  rw [hd.pid] at hf
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
theorem coin_digest_spec (ha : IsParty a i) (x : Slice U8) {c : Key} (h : bytes x.val = c.bytes) :
    transcript.Transcript.coin_digest t a x ⦃ r => bytes r.val = B.bytes (n := 64) (hk O (.coin (pid O p) i c)) ⦄ := by
  unfold transcript.Transcript.coin_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "dkg/coin" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ ha.num (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by simp)) fun f hf => ?_
  rw [hd.pid] at hf
  refine spec_bind (coin_len_row hd.row) fun n hn => spec_bind (stream_frame hX hf.1 _) fun w hw => ?_
  step as ⟨r, hr⟩
  rw [hr, deref_val, hw, hn]; rfl
end Rime.Tie.Keygen
