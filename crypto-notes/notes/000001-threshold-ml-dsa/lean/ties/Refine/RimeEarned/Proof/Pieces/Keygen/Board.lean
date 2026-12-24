import Refine.RimeEarned.Proof.Pieces.Keygen.Base
/-! # The lengths and the entries of a round -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

theorem board_new_spec {dx d} (h : IsDescription φ dx d) : transcript.Transcript.new dx ⦃ b => IsBoard φ b (Board.start φ d) ∧ b.d = dx ⦄ := by
  unfold transcript.Transcript.new
  refine spec_bind (holders_spec h.row) fun v hv => (spec_ok _).2 ⟨⟨h, hv, ⟨rfl, le_rfl, by simp [Board.start, Board.round], rfl⟩, h.did,
    fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun r r1 c => ?_⟩, rfl⟩ <;> simp [Board.start, Board.round] at c
  omega
theorem sent_below_spec (h : IsBoard φ bx t) (j l : U16) (hj : 1 ≤ j.val) (hl : 1 ≤ l.val ∧ l.val ≤ 20) :
    transcript.Transcript.sent_below bx j l ⦃ n => n.val = t.sent j.val l.val ⦄ := by
  unfold transcript.Transcript.sent_below transcript.Transcript.sent_below_loop
  have := usize_big
  refine span_loop steps16 _ (fun k (c : Usize) => c.val = sentOf t.d.ρ j.val k) _ _ _ _ (by simp [sentOf]) ?_ ?_
  · intro i it it' c h1 h2 e hc
    have h1 : 1 ≤ i.val := h1
    simp only [transcript.Transcript.sent_below_loop.body, e, bind_tc_ok]
    refine spec_bind (dealt_spec h.row _ (by rw [deref_val]; exact h.holders) j i hj) fun v hv => ?_
    have lv : v.val.length = (t.d.ρ.dealt j.val i.val).length := by rw [← hv, nats_length]
    have := dealt_le h.row j.val i.val
    have := sentOf_le h.row j.val i.val
    step as ⟨c', hc'⟩
    exact .inl ⟨_, rfl, by rw [hc', sentOf_succ _ _ h1, hc, ← lv]; simp⟩
  · intro it it' c e hc
    simp only [transcript.Transcript.sent_below_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, max_eq_right (show (1#u16 : U16).val ≤ l.val from hl.1)]; rfl⟩
theorem sent_spec (h : IsBoard φ bx t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) :
    transcript.Transcript.sent bx j ⦃ n => n.val = sentOf t.d.ρ j.val (t.d.ρ.N + 1) ⦄ := by
  unfold transcript.Transcript.sent
  have := usize_big; have hN := h.N; have en := h.d.row.n; have := h.d.row.counted.g
  have := sentOf_le h.row j.val (t.d.ρ.N + 1)
  refine spec_bind (g_spec h.d.row) fun a ha => ?_
  step as ⟨o, ho⟩
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  refine spec_bind (choose_spec m o (by omega)) fun c hc => ?_
  have e : o.val * c.val = sentOf t.d.ρ j.val (t.d.ρ.N + 1) := by rw [sentOf_all _ hj, hc, hm, ho, ha, en, hi]
  step as ⟨r, hr⟩
  rw [hr, e]
theorem body_len_spec (h : IsBoard φ bx t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) :
    transcript.Transcript.body_len bx j ⦃ n => n.val = t.bodyLen j.val ⦄ := by
  unfold transcript.Transcript.body_len
  have := usize_big; have := kem_val; have hN := h.N; have en := h.d.row.n
  rw [bodyLen_eq, ← h.round.1]
  split
  · next c =>
    step as ⟨i, hi⟩
    have b : ext.KEM.val * i.val = 1568 * (t.d.ρ.N - 1) := by rw [kem_val, hi, en]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [c, h2, h1, b]; rfl
  · next c =>
    refine spec_bind (sent_spec h j hj) fun n hn => ?_
    have := sentOf_le h.row j.val (t.d.ρ.N + 1)
    step as ⟨m, hm⟩
    rw [c, hm, hn]; rfl
  · next c =>
    refine spec_bind (held_spec h.d.row hj) fun n hn => ?_
    have := (rows_counted _ h.row).holders.2 j.val
    step as ⟨m, hm⟩
    rw [c, hm, hn]; rfl
  · next c => rw [c]; exact (spec_ok _).2 rfl
  · next c => rw [c]; exact (spec_ok _).2 rfl
  · next c =>
    have := h.k
    refine spec_bind (image_len_spec h.d.row) fun n hn => ?_
    step as ⟨m, hm⟩
    rw [c, hm, hn]; rfl
  · next h1 h2 h3 h4 h5 h7 =>
    unfold lenAt
    split
    · next c => exact (h1 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h2 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h3 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h4 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h5 (UScalar.eq_of_val_eq c)).elim
    · next c => exact (h7 (UScalar.eq_of_val_eq c)).elim
    · exact (spec_ok _).2 rfl
theorem IsBoard.bodyLen_le (h : IsBoard φ bx t) (j : ℕ) : t.bodyLen j ≤ 2 ^ 24 := lenAt_le h.row _ j
theorem entry_len_spec (h : IsBoard φ bx t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) :
    transcript.Transcript.entry_len bx j ⦃ n => n.val = t.bodyLen j.val + 4627 ⦄ := by
  unfold transcript.Transcript.entry_len
  have := usize_big; have := signature_val; have := h.bodyLen_le j.val
  refine spec_bind (body_len_spec h j hj) fun i hi => ?_
  step; omega
/-- The lengths of the entries of the parties below k. -/
def lensTo (t : Board) (k : ℕ) : List ℕ := (List.range' 1 (k - 1)).map (t.bodyLen · + 4627)
theorem lensTo_succ (t : Board) {k : ℕ} (h : 1 ≤ k) : lensTo t (k + 1) = lensTo t k ++ [t.bodyLen k + 4627] := map_succ _ h
theorem lensTo_le (h : IsBoard φ bx t) {k : ℕ} (hk : k ≤ t.d.ρ.N + 1) : (lensTo t k).sum ≤ 17000000 * (k - 1) := by
  induction k with
  | zero => simp [lensTo]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | p
    · simp [lensTo]
    · have := h.bodyLen_le k
      have := ih (by omega)
      rw [lensTo_succ t p, List.sum_append]; simp; omega
theorem lensTo_mono (t : Board) {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) : (lensTo t k).sum ≤ (lensTo t l).sum := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [lensTo_succ t (hk.trans h), List.sum_append]; omega
theorem total_len_spec (h : IsBoard φ bx t) : transcript.Transcript.total_len bx ⦃ n => n.val = (lensTo t (t.d.ρ.N + 1)).sum ⦄ := by
  unfold transcript.Transcript.total_len transcript.Transcript.total_len_loop
  have := usize_big; have hN := h.N
  refine spec_bind (parties_spec h.d) fun i hi => ?_
  step as ⟨i1, e1⟩
  refine span_loop steps16 _ (fun k (c : Usize) => c.val = (lensTo t k).sum) _ _ _ _ (by simp [lensTo]) ?_ ?_
  · intro j it it' c h1 h2 e hc
    have h1 : 1 ≤ j.val := h1
    simp only [transcript.Transcript.total_len_loop.body, e, bind_tc_ok]
    refine spec_bind (entry_len_spec h j (by omega)) fun n hn => ?_
    have := lensTo_le h (show j.val + 1 ≤ _ by omega)
    rw [lensTo_succ t h1, List.sum_append, List.sum_singleton] at this
    step as ⟨c', hc'⟩
    exact .inl ⟨_, rfl, by rw [hc', lensTo_succ t h1, List.sum_append, List.sum_singleton, hc, hn]⟩
  · intro it it' c e hc
    simp only [transcript.Transcript.total_len_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, max_eq_right (by simp; omega), e1, hi]⟩
/-- The bytes of each entry. -/
def chunks (v : List transcript.Entry) : List Bytes := v.map fun e => bytes e.body.val ++ bytes e.sig.val
theorem cut_entries_spec (h : IsBoard φ bx t) (b : Slice U8) (hb : b.val.length = (lensTo t (t.d.ρ.N + 1)).sum) :
    transcript.Transcript.cut_entries bx b ⦃ v => (chunks v.val).map List.length = lensTo t (t.d.ρ.N + 1) ∧
      (chunks v.val).flatten = bytes b.val ∧ ∀ a (ha : a < v.val.length), v.val[a].body.val.length = t.bodyLen (a + 1) ⦄ := by
  unfold transcript.Transcript.cut_entries transcript.Transcript.cut_entries_loop
  have := usize_big; have hN := h.N; have := signature_val
  refine spec_bind (parties_spec h.d) fun i hi => ?_
  step as ⟨i1, e1⟩
  refine span_loop steps16 _ (fun k (x : alloc.vec.Vec transcript.Entry × Usize) => x.2.val = (lensTo t k).sum ∧
    (chunks x.1.val).map List.length = lensTo t k ∧ (chunks x.1.val).flatten = (bytes b.val).take x.2.val ∧
    ∀ a (ha : a < x.1.val.length), x.1.val[a].body.val.length = t.bodyLen (a + 1)) _ _ _ _ (by simp [lensTo, chunks]) ?_ ?_
  · rintro j it it' ⟨out, at'⟩ h1 h2 e ⟨a1, a2, a3, a4⟩
    have h1 : 1 ≤ j.val := h1
    dsimp only at a1 a2 a3 a4
    simp only [transcript.Transcript.cut_entries_loop.body, e, bind_tc_ok]
    have lo : out.val.length = j.val - 1 := by simpa [chunks, lensTo] using congrArg List.length a2
    have m := lensTo_mono t (show 1 ≤ j.val + 1 by omega) (show j.val + 1 ≤ t.d.ρ.N + 1 by omega)
    have := lensTo_le h (le_refl _)
    rw [lensTo_succ t h1, List.sum_append, List.sum_singleton] at m
    refine spec_bind (body_len_spec h j (by omega)) fun n hn => ?_
    step as ⟨z, hz⟩
    refine spec_bind (slice_part rfl at' z hz (by simp; omega)) fun s hs => spec_bind (vec_bytes hs) fun v hv => ?_
    step as ⟨z1, hz1⟩
    refine spec_bind (slice_part (n := 4627) rfl z z1 (by omega) (by simp; omega)) fun s1 hs1 => spec_bind (vec_bytes hs1) fun v1 hv1 => ?_
    step as ⟨o, ho⟩
    step as ⟨z2, hz2⟩
    have lv : v.val.length = n.val := by rw [length_of hv]; simp [part]; omega
    have lv1 : v1.val.length = 4627 := by
      rw [length_of hv1, part, List.length_take, List.length_drop, bytes_length]; omega
    have ec : chunks o.val = chunks out.val ++ [bytes v.val ++ bytes v1.val] := by rw [ho]; simp [chunks]
    refine .inl ⟨_, rfl, by rw [lensTo_succ t h1, List.sum_append, List.sum_singleton, ← a1, ← hn]; show z2.val = _; omega, ?_, ?_, fun a ha => ?_⟩
    · rw [ec, List.map_append, a2, lensTo_succ t h1]; simp [lv, lv1, hn]
    · dsimp only
      rw [ec, List.flatten_append, a3, hv, hv1, show z2.val = at'.val + n.val + 4627 by omega, List.take_add, List.take_add, hz]
      simp [part]
    · simp only [ho]
      by_cases c : a < out.val.length
      · rw [List.getElem_append_left c]; exact a4 a c
      · obtain rfl : a = out.val.length := by simp [ho] at ha; omega
        simp [lv, hn, lo, show j.val - 1 + 1 = j.val by omega]
  · rintro it it' ⟨out, at'⟩ e ⟨a1, a2, a3, a4⟩
    simp only [transcript.Transcript.cut_entries_loop.body, e, bind_tc_ok]
    rw [max_eq_right (by simp; omega), e1, hi] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a2, by rw [a3, List.take_of_length_le (by simp at a1 ⊢; omega)], a4⟩
theorem entries_spec (h : IsBoard φ bx t) (b : Slice U8) : transcript.Transcript.entries bx b
    ⦃ (Gives (fun v e => IsEntries t v.val e) · (t.entries (bytes b.val))) ⦄ := by
  unfold transcript.Transcript.entries Board.entries
  rw [show t.d.parties.map (t.bodyLen · + 4627) = lensTo t (t.d.ρ.N + 1) from rfl]
  refine spec_bind (total_len_spec h) fun i hi => ?_
  split
  · next c =>
    refine spec_bind (cut_entries_spec h b (by rw [← hi, ← c]; simp)) fun v ⟨h1, h2, h3⟩ => ?_
    rw [split, decode_some (ok := (·.map List.length = lensTo t (t.d.ρ.N + 1))) (enc := List.flatten) (v := chunks v.val) h1 h2
      fun u u1 u2 => List.eq_iff_flatten_eq.2 ⟨u2.trans h2.symm, u1.trans h1.symm⟩]
    have lv : v.val.length = t.d.ρ.N := by simpa [chunks, lensTo] using congrArg List.length h1
    refine (spec_ok _).2 ⟨lv, fun a ha => ?_⟩
    have e : (chunks v.val)[a + 1 - 1]! = bytes v.val[a].body.val ++ bytes v.val[a].sig.val := by
      rw [Nat.add_sub_cancel, getElem!_pos _ _ (by simpa [chunks])]; simp [chunks]
    have l : (bytes v.val[a].body.val).length = t.bodyLen (a + 1) := by rw [bytes_length, h3 a ha]
    dsimp only
    rw [e, List.splitAt_eq, List.take_left' l, List.drop_left' l]
    exact ⟨rfl, rfl, l⟩
  · next c =>
    rw [split, decode_none fun v h1 h2 => c (UScalar.eq_of_val_eq (by
      rw [hi, ← h1, ← List.length_flatten, h2]; simp))]
    exact (spec_ok _).2 rfl
end Refine.RimeEarned.Pieces.Keygen
