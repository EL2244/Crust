import Refine.RimeStamped.Proof.GroupNew
import Refine.RimeStamped.Proof.Describe
import Refine.RimeStamped.Proof.Share
import Refine.RimeStamped.Proof.KeygenForms
import Rust.Rime.Funs.Transcript
import Refine.Rime87.Proof.Transcript
/-! # transcript.rs: parts of strings, lengths and hash calls -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Keygen
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Mldsa87.Encoding
open Common hiding fixed
export MaskedForm.Tie.Keygen (kem_val signature_val branch_ok branch_err residual_err dig_bytes key_bytes dig_of key_of fixed_of
  length_of slice_length deref_bytes join_bytes extend_bytes owned_get owned_length whole from16_spec cast16 first_spec first_turn
  total_spec parts_spec split_spec concat_spec sig_len_spec Short hk_short part_short word_short dig_slice key_slice)
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

theorem _root_.Rime.Mldsa87.StampedTie.IsParty.num {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : j.val = number i := h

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
    exact (spec_ok _).2 ⟨_, rfl, congrArg Rime.Mldsa87.MaskedForm.Tie.Why.party h⟩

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
theorem small (i j : Party (G φ κ)) : (above i).length + i.val + 1 = ρ.n ∧ ρ.n ≤ 8 ∧ (sent i j).length ≤ (dealtBy i).length ∧
    (dealtBy i).length ≤ (held i).length ∧ (held i).length ≤ 35 ∧ (pieceSets (G φ κ)).length ≤ 70 := by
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
    show _ = 64 * _ + idsLen i + 64 * _ + 5888 * _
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
theorem listedLen_le (k : ℕ) (i : Party (G φ κ)) : listedLen k i ≤ 2 ^ 18 := by
  have := small hr i i
  unfold listedLen entryLen sigLen idsLen; split_ifs <;> omega
theorem parcelLen_le (i j : Party (G φ κ)) : parcelLen i j ≤ 2 ^ 12 := by
  have := small hr i j
  unfold parcelLen; omega
end
section
variable {t : transcript.Transcript} (hr : IsRow t.d.row ρ)
include hr
theorem listed_len_spec {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) :
    transcript.Transcript.listed_len t a ⦃ r => r.val = listedLen t.round.val i ⦄ := by
  unfold transcript.Transcript.listed_len
  have := listedLen_le hr t.round.val i; have := usize_big
  refine spec_bind (entry_len_spec hr t.round ha) fun x hx => spec_bind (sig_len_spec t) fun y hy => ?_
  unfold listedLen at *
  step*
theorem listed_lens_spec (e : U16) (he : e.val = ρ.n + 1) :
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
theorem h_short (nm : String) {row : params.Row} (hr : IsRow row ρ) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) :
    frame.h row tag ⦃ f => Short f (pre ++ nm) [] ⦄ := spec_mono (h_frame nm hr tag h hl) fun _ h => ⟨h.1, h.2.le⟩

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
  refine spec_bind (word_short hf _ (IsParty.num ha) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (IsParty.num hb) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by rw [flat_length]; omega)) fun f hf => ?_
  rw [hd.pid] at hf
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
theorem coin_digest_spec (ha : IsParty a i) (x : Slice U8) {c : Key} (h : bytes x.val = c.bytes) :
    transcript.Transcript.coin_digest t a x ⦃ r => bytes r.val = B.bytes (n := 64) (hk O (.coin (pid O p) i c)) ⦄ := by
  unfold transcript.Transcript.coin_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "dkg/coin" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (IsParty.num ha) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by simp)) fun f hf => ?_
  rw [hd.pid] at hf
  refine spec_bind (coin_len_row hd.row) fun n hn => spec_bind (stream_frame hX hf.1 _) fun w hw => ?_
  step as ⟨r, hr⟩
  rw [hr, deref_val, hw, hn]; rfl
end Rime.Mldsa87.StampedTie.Keygen
