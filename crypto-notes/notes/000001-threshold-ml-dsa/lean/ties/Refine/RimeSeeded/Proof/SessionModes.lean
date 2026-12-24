import Refine.RimeSeeded.Proof.SessionForms
/-! # session.rs: Respond -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit X
variable {K : ℕ}
/-- The words are the bits f. -/
def AreBits (l : List U8) (f : Fin K → Bool) : Prop := l.length = K ∧ ∀ k : Fin K, (l[k.val]!).val = (f k).toNat
/-- A list of K bits at the reader's place. -/
theorem codes_at (r : pack.Reader) (b : Slice U8) (n : Usize) (hn : n.val = K) (hK : K ≤ 512) (h : r.at.val ≤ b.length) :
    pack.Reader.codes r b 1#usize n ⦃ z => z.2.refusal = r.refusal ∧
      ((∃ v f, z.1 = .Ok v ∧ AreBits v.val f ∧ flagBytes (K := K) f <+: (bytes b.val).drop r.at.val ∧ z.2.at.val = r.at.val + (K + 7) / 8) ∨
        (z.1 = .Err r.refusal ∧ ∀ f : Fin K → Bool, ¬ flagBytes f <+: (bytes b.val).drop r.at.val)) ⦄ := by
  refine spec_mono (reader_codes_spec r b _ n h (.inl rfl) (by omega)) ?_
  rintro ⟨z, r'⟩ ⟨e, h2⟩
  have one : (1#usize).val = 1 := rfl
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  dsimp only at h2
  rw [one, hn, one_mul] at h2
  refine ⟨e, ?_⟩
  split_ifs at h2 with c d
  · obtain ⟨h3, v, rfl, hv⟩ := h2
    have := flagBytes_of (K := K) (((bytes b.val).drop r.at.val).take ((K + 7) / 8)) (by rw [List.length_take, List.length_drop]; omega)
      (by rwa [one_mul])
    refine .inl ⟨v, _, rfl, ⟨by simpa using congrArg List.length hv, fun k => ?_⟩, this.symm ▸ List.take_prefix .., h3⟩
    have e := congrArg (·[k.val]!) hv
    have l : k.val < v.val.length := by have := congrArg List.length hv; simp at this; rw [this]; exact k.isLt
    simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_range k.isLt,
      Option.map_some, Option.getD_some] at e ⊢
    rw [e]
    generalize Rust.number _ / _ = w
    rcases Nat.mod_two_eq_zero_or_one w with c | c <;> simp [c]
  · refine .inr ⟨h2.2, fun f hf => d ?_⟩
    rw [← flagBytes_length f, ← List.prefix_iff_eq_take.1 hf]; simpa using flags_lt f
  · exact .inr ⟨h2.1, fun f hf => c (by have := hf.length_le; simp at this ⊢; omega)⟩
theorem ones_count (b : Slice U8) {f : Fin K → Bool} (h : AreBits b.val f) (hK : K ≤ 512) :
    session.ones b ⦃ n => n.val = (Finset.univ.filter (f ·)).card ⦄ := by
  have := big
  unfold session.ones session.ones_loop
  refine index_loop _ (fun m (c : Usize) => c.val = (Finset.univ.filter fun k : Fin K => k.val < m ∧ f k).card ∧ c.val ≤ m) _ _ _ _
    (by simp) (by simp) (fun m it it' c hm e hc => ?_) fun it it' c e hc => ?_ <;> unfold session.ones_loop.body <;>
    simp only [e, bind_tc_ok, lift]
  · have lt : m.val < K := by simpa [h.1] using hm
    refine spec_bind (slice_index b m (by rw [h.1]; exact lt)) fun u hu => ?_
    have hb := h.2 ⟨_, lt⟩
    rw [← hu] at hb
    have := Bool.toNat_le (f ⟨_, lt⟩)
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, by scalar_tac⟩
    rw [hw, hc.1, show (core.convert.num.FromUsizeU8.from u).val = u.val by simp, hb, Finset.card_filter, Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨_, lt⟩), ← Finset.add_sum_erase _ (fun k : Fin K => if k.val < m.val + 1 ∧ f k then 1 else 0)
        (Finset.mem_univ ⟨_, lt⟩), Finset.sum_congr rfl fun k hk => if_congr (show k.val < m.val ∧ f k ↔ k.val < m.val + 1 ∧ f k from
          and_congr_left fun _ => by have := Fin.val_ne_of_ne (Finset.mem_erase.1 hk).1; dsimp only at this; omega) rfl rfl]
    cases f ⟨_, lt⟩ <;> simp [Nat.add_comm]
  · exact (spec_ok _).2 ⟨_, rfl, by rw [hc.1]; congr 1; ext k; simp [h.1]⟩
theorem both_spec (w b : Slice U8) {f f' : Fin K → Bool} (h : AreBits w.val f) (h' : AreBits b.val f') (hK : K ≤ 512) :
    session.both w b ⦃ o => AreBits o.val fun k => f k && f' k ⦄ := by
  have := big
  unfold session.both session.both_loop
  refine index_loop _ (fun m (o : alloc.vec.Vec U8) => o.val.length = m ∧ ∀ k : Fin K, k.val < m → (o.val[k.val]!).val = (f k && f' k).toNat)
    _ _ _ _ (by simp) (by simp) (fun m it it' o hm e ⟨h1, h2⟩ => ?_) fun it it' o e ⟨h1, h2⟩ => ?_ <;> unfold session.both_loop.body <;>
    simp only [e, bind_tc_ok, lift]
  · have lt : m.val < K := by simpa [h.1] using hm
    refine spec_bind (slice_index w m (by rw [h.1]; exact lt)) fun u hu => spec_bind (slice_index b m (by rw [h'.1]; exact lt)) fun y hy => ?_
    have e1 := h.2 ⟨_, lt⟩; have e2 := h'.2 ⟨_, lt⟩
    rw [← hu] at e1; rw [← hy] at e2
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by simp [ho, h1], fun k hk => ?_⟩
    rw [ho, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with d | d
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h2 k d
    · obtain rfl : k = ⟨m.val, lt⟩ := Fin.ext d
      rw [List.getElem?_append_right h1.le, h1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, UScalar.val_and, e1, e2]
      cases f ⟨_, lt⟩ <;> cases f' ⟨_, lt⟩ <;> rfl
  · exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1] using h1, fun k => h2 k (by simp [h.1])⟩
end
theorem respond_read {K : ℕ} (n : Usize) (hn : n.val = K) (hK : K ≤ 512) (b : Slice U8) : session.read_respond n b ⦃ r =>
    (∃ hd v f, r = .Ok (hd, v) ∧ AreBits v.val f ∧ bytes b.val = (dig hd).bytes ++ flagBytes (K := K) f) ∨
      (r = .Err .Malformed ∧ ∀ (hd : Dig) (f : Fin K → Bool), bytes b.val ≠ hd.bytes ++ flagBytes f) ⦄ := by
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  unfold session.read_respond
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap
  · exact try_err _ _ (by
      simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun _ _ e => by have := congrArg List.length e; simp at this c; omega⟩))
  have a1 : r1.at.val = 64 := by rw [h1.2.1]; simp
  obtain ⟨tl, e0⟩ := h1.2.2
  rw [List.nil_append, ← dig_bytes] at e0
  have dr : (bytes b.val).drop 64 = tl := by rw [← e0, List.drop_left' (length_B _)]
  have cancel {hd' : Dig} {y} (e : bytes b.val = hd'.bytes ++ y) : tl = y := by rw [← dr, e, List.drop_left' (length_B _)]
  refine try_ok _ _ (spec_bind (codes_at r1 b n hn hK h1.le) ?_)
  rintro ⟨z, r2⟩ ⟨e, ⟨v, f, rfl, a2, a3, a4⟩ | ⟨rfl, a2⟩⟩ 
  · refine try_ok _ _ (spec_bind (reader_done_spec r2 b) fun y hy => ?_)
    rw [a1, dr] at a3; rw [a1] at a4
    dsimp only at a4
    have lt : 64 + tl.length = b.length := by rw [← lb, ← e0, List.length_append, length_B]
    rw [hy, e, h1.1]
    split_ifs with c
    · exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, f, rfl, a2, by
        rw [← e0, (a3.eq_of_length (by rw [flagBytes_length]; omega)).symm]⟩))
    · exact try_err _ _ (by
        simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun _ _ u => c (by
          have := congrArg List.length (cancel u); rw [flagBytes_length] at this; omega)⟩))
  · rw [a1, dr] at a2; rw [h1.1]
    exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun _ f u => a2 f (cancel u ▸ List.prefix_refl _)⟩))

theorem respond_to_spec (hX : Computes φ O) (h : Ready O x g a) {c hd v e} (hc : IsFlagged g a c hd v e) (b : Slice U8) :
    session.Signer.respond_to x c b ⦃ r =>
      ((∀ (hd' : Dig) (want : Fin ρ.K → Bool), bytes b.val ≠ hd'.bytes ++ flagBytes want) → Refuses r .malformed) ∧
      ∀ (hd' : Dig) want, bytes b.val = hd'.bytes ++ flagBytes want →
        if hd' ≠ hd ∨ 4 < (Finset.univ.filter (want ·)).card then Refuses r .refused else
          Gives r fun m => bytes m.val = responsesBytes (answersBy O a e v want) ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  obtain ⟨S, lb, ec⟩ := e
  obtain ⟨own, rfl, hi, hS, rfl, hn, mu, W, p, fl, hp, rfl, hf, hb⟩ := hc
  unfold session.Signer.respond_to
  refine spec_bind (respond_read _ h.keyed.row.attempts (by omega) b) ?_
  rintro _ (⟨hd₀, w, f, rfl, hw, e₀⟩ | ⟨rfl, no⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ _ e => absurd e (no _ _)⟩)
  have one {hd' : Dig} {want} (e : bytes b.val = hd'.bytes ++ flagBytes want) : hd' = dig hd₀ ∧ want = f := by
    obtain ⟨e1, e2⟩ := List.append_inj (e.symm.trans e₀) (by simp)
    exact ⟨inj_B.1 e1, flagBytes_inj e2⟩
  refine try_ok _ _ (spec_bind (ones_count _ (by rw [deref_val]; exact hw) (by omega)) fun n hn' => ?_)
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u hu => spec_bind (owns_spec h _) fun o ho => ?_
  have test : ((u && o) && decide (n ≤ 4#usize)) = true ↔ ¬ (dig hd₀ ≠ dig c.hd ∨ 4 < (Finset.univ.filter (f ·)).card) := by
    simp only [Bool.and_eq_true, hu, ho, own, decide_eq_true_eq, to_slice_val, dig_inj, UScalar.le_equiv, hn', and_true, not_or, not_not, not_lt]
    rfl
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨fun no => absurd e₀ (no _ _), fun _ _ e => by
    obtain ⟨rfl, rfl⟩ := one e; rw [if_pos (not_not.1 (mt test.2 d))]; exact ⟨_, rfl, rfl⟩⟩
  have d' := test.1 d
  refine spec_bind (h.scaled S c.s hS hi) fun sh hs => spec_bind (both_spec _ _ (by rw [deref_val]; exact hw)
    (f' := fl) (by rw [deref_val]; exact hb) (by omega)) fun bits hbits =>
    spec_bind (response_len_at h.keyed.row) fun l hl => ?_
  have : n.val ≤ 4 := by rw [hn']; omega
  step as ⟨j, hj⟩
  refine spec_bind (answers_spec hX h c.s hS (by rw [deref_val]; exact hp) c.lb sh hs (fun k => f k && fl k) _ (by rw [deref_val]; exact hbits) _
    (by rw [deref_val]; exact hn) _ (by simp)) fun out ho => (spec_ok _).2 ⟨fun no => absurd e₀ (no _ _), fun _ want e => ?_⟩
  obtain ⟨rfl, rfl⟩ := one e
  rw [if_neg d']
  refine ⟨_, rfl, Eq.trans (by simpa using ho.2) (congrArg responsesBytes (funext fun k => ?_))⟩
  unfold respondBy answersBy keptBy
  dsimp only
  by_cases c1 : want k <;> by_cases c2 : fl k <;> cases p k <;> simp [c1, c2]
theorem wanted_other (h : Ready O x g a) (r b) : wanted.Signer.sign_wanted x r b ⦃ z => Refuses z .refused ⦄ := by
  unfold wanted.Signer.sign_wanted
  step as ⟨n, _⟩
  rw [shaped_at h.keyed.row, bind_tc_ok, if_pos (by simp [h.keyed.row.wanted])]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Tie.Seeded.Signing
