import Refine.Rime.Proof.SessionBase
/-! # session.rs: the requests read from bytes -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess
variable [X : rime.Ext] {ρ : Row}
namespace Sess

/-- The reader has read the bytes pre of b. -/
def At (r : pack.Reader) (b : Slice U8) (pre : Bytes) : Prop := r.refusal = .Malformed ∧ r.at.val = pre.length ∧ pre <+: bytes b.val
variable {r : pack.Reader} {b : Slice U8} {pre : Bytes}
omit X in
theorem At.le (h : At r b pre) : r.at.val ≤ b.length := by have := h.2.2.length_le; rw [Rust.bytes_length] at this; exact h.2.1 ▸ this
omit X in
theorem At.next (h : At r b pre) {r' : pack.Reader} {n : ℕ} (h1 : r'.refusal = r.refusal) (h2 : r'.at.val = r.at.val + n)
    (hn : n ≤ b.length - r.at.val) {y : Bytes} (hy : y = ((bytes b.val).drop r.at.val).take n) : At r' b (pre ++ y) ∧ y.length = n := by
  have := h.le
  have l : y.length = n := by rw [hy]; simp only [Slice.length] at hn; simp; omega
  obtain ⟨z, hz⟩ := h.2.2
  refine ⟨⟨h1.trans h.1, by rw [h2, h.2.1, List.length_append, l], ?_⟩, l⟩
  rw [hy, ← hz, h.2.1, List.drop_left]
  exact (List.prefix_append_right_inj _).2 (List.take_prefix ..)
theorem start_at (b : Slice U8) : pack.Reader.new .Malformed ⦃ r => At r b [] ⦄ :=
  spec_mono (reader_new_spec _) fun _ h => ⟨h.2, h.1, List.nil_prefix⟩
theorem take_at (h : At r b pre) (n : Usize) : pack.Reader.take r b n ⦃ z =>
    (∃ v, z.1 = .Ok v ∧ At z.2 b (pre ++ bytes v.val) ∧ v.val.length = n.val) ∨ (z.1 = .Err .Malformed ∧ b.length < pre.length + n.val) ⦄ := by
  refine spec_mono (reader_take_spec r b n h.le) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  split_ifs at h2 with c
  · obtain ⟨⟨v, e, hv⟩, h3⟩ := h2
    have := h.next h1 h3 c (y := bytes v.val) (by rw [hv, bytes_take, bytes_drop])
    exact .inl ⟨v, e, this.1, by simpa using this.2⟩
  · exact .inr ⟨h.1 ▸ h2.1, by have := h.le; have := h.2.1; omega⟩
theorem array_at (h : At r b pre) (N : Usize) : pack.Reader.array N r b ⦃ z =>
    (∃ v, z.1 = .Ok v ∧ At z.2 b (pre ++ bytes v.val)) ∨ (z.1 = .Err .Malformed ∧ b.length < pre.length + N.val) ⦄ := by
  refine spec_mono (reader_array_spec N r b h.le) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  split_ifs at h2 with c
  · obtain ⟨⟨v, e, hv⟩, h3⟩ := h2
    exact .inl ⟨v, e, (h.next h1 h3 c (y := bytes v.val) (by rw [hv, bytes_take, bytes_drop])).1⟩
  · exact .inr ⟨h.1 ▸ h2.1, by have := h.le; have := h.2.1; omega⟩
omit X in
theorem le16_number (y : Bytes) (h : y.length = 2) : le16 (Rust.number y) = y := by
  match y, h with
  | [a, c], _ =>
    have := a.isLt; have := c.isLt
    simp only [number_cons, number_nil, le16, List.cons.injEq, and_true]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp; omega)⟩
theorem word_at (h : At r b pre) : pack.Reader.word r b ⦃ z =>
    (∃ w, z.1 = .Ok w ∧ At z.2 b (pre ++ le16 w.val)) ∨ (z.1 = .Err .Malformed ∧ b.length < pre.length + 2) ⦄ := by
  refine spec_mono (reader_word_spec r b h.le) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  split_ifs at h2 with c
  · obtain ⟨⟨w, e, hw⟩, h3⟩ := h2
    have := h.next h1 h3 c rfl
    exact .inl ⟨w, e, by rw [hw, le16_number _ this.2]; exact this.1⟩
  · exact .inr ⟨h.1 ▸ h2.1, by have := h.le; have := h.2.1; omega⟩
theorem byte_at (h : At r b pre) : pack.Reader.byte r b ⦃ z =>
    (∃ v, z.1 = .Ok v ∧ At z.2 b (pre ++ [byte v])) ∨ (z.1 = .Err .Malformed ∧ b.length < pre.length + 1) ⦄ := by
  refine spec_mono (reader_byte_spec r b h.le) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  split_ifs at h2 with c
  · refine .inl ⟨_, h2.1, (h.next h1 h2.2 (by omega) ?_).1⟩
    rw [← bytes_get, List.drop_eq_getElem_cons (by simpa using c), getElem!_pos _ _ (by simpa using c)]; rfl
  · exact .inr ⟨h.1 ▸ h2.1, by have := h.le; have := h.2.1; omega⟩
theorem rest_at (h : At r b pre) : pack.Reader.rest r b ⦃ z => ∃ v, z.1 = .Ok v ∧ bytes b.val = pre ++ bytes v.val ⦄ := by
  refine spec_mono (reader_rest_spec r b h.le) ?_
  rintro ⟨x, r'⟩ ⟨-, ⟨v, e, hv⟩, -⟩
  obtain ⟨z, hz⟩ := h.2.2
  exact ⟨v, e, by rw [hv, bytes_drop, ← hz, h.2.1, List.drop_left]⟩
theorem done_at (h : At r b pre) : pack.Reader.done r b ⦃ x =>
    (x = .Ok () ∧ bytes b.val = pre) ∨ (x = .Err .Malformed ∧ b.length ≠ pre.length) ⦄ := by
  refine spec_mono (reader_done_spec r b) fun x hx => ?_
  split_ifs at hx with c
  · exact .inl ⟨hx, (h.2.2.eq_of_length (by rw [← h.2.1, c]; simp)).symm⟩
  · exact .inr ⟨h.1 ▸ hx, fun e => c (h.2.1.trans e.symm)⟩

/-! ## Commit -/
theorem read_listed_spec (t : U16) (h : At r b pre) : session.read_listed t r b ⦃ z =>
    (∃ s v, z.1 = .Ok (s, v) ∧ v.val.length = 64 * t.val ∧ b.length = pre.length + 2 + 64 * t.val ∧
      bytes b.val = pre ++ le16 s.val ++ bytes v.val) ∨
      (z.1 = .Err .Malformed ∧ b.length ≠ pre.length + 2 + 64 * t.val) ⦄ := by
  have := big
  unfold session.read_listed
  refine spec_bind (word_at h) ?_
  rintro ⟨_, r1⟩ (⟨w, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual, bind_tc_ok]; exact (spec_ok _).2 (.inr ⟨rfl, by omega⟩))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = 64 * t.val := by scalar_tac
  refine spec_bind (take_at h1 n) ?_
  rintro ⟨_, r2⟩ (⟨v, rfl, h2, l2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual, bind_tc_ok]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
  refine try_ok _ _ (spec_bind (done_at h2) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩)
  · exact try_ok _ _ ((spec_ok _).2 (.inl ⟨w, v, rfl, by omega, by have := of_bytes e; simp at this ⊢; omega, e⟩))
  · exact try_err _ _ (by simp only [residual, bind_tc_ok]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
theorem read_commit_spec (t : U16) (b : Slice U8) : session.read_commit t b ⦃ r =>
    (∃ q, r = .Ok q ∧ q.bound = false ∧ q.handles.val = [] ∧ bytes b.val = bytes q.hd.val ++ bytes q.salt.val) ∨
    (∃ q, r = .Ok q ∧ q.bound = true ∧ q.handles.val.length = 64 * t.val ∧ b.length = 98 + 64 * t.val ∧
      bytes b.val = bytes q.hd.val ++ bytes q.salt.val ++ le16 q.s.val ++ bytes q.handles.val) ∨
    (r = .Err .Malformed ∧ b.length ≠ 96 ∧ b.length ≠ 98 + 64 * t.val) ⦄ := by
  unfold session.read_commit
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr (.inr ⟨rfl, by simp at c ⊢; omega⟩)))
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨salt, rfl, h2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr (.inr ⟨rfl, by simp at c ⊢; omega⟩)))
  refine try_ok _ _ ?_
  dsimp only
  split_ifs with c
  · have c' : b.val.length = 96 := by scalar_tac
    exact (spec_ok _).2 (.inl ⟨_, rfl, rfl, rfl, (h2.2.2.eq_of_length (by simp [c'])).symm⟩)
  have c' : b.val.length ≠ 96 := by scalar_tac
  refine spec_bind (read_listed_spec t h2) ?_
  rintro ⟨_, r3⟩ (⟨s, v, rfl, l, e, e'⟩ | ⟨rfl, e⟩)
  · exact try_ok _ _ ((spec_ok _).2 (.inr (.inl ⟨_, rfl, rfl, l, by simp at e ⊢; omega, by simpa using e'⟩)))
  · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr (.inr ⟨rfl, c', by simp at e ⊢; omega⟩)))

/-! ## Reveal -/
/-- The parts of a Reveal request, with their lengths. -/
def Parts (ρ : Row) (b hd : Bytes) (s : ℕ) (cms sum ctx msg : Bytes) : Prop := hd.length = 64 ∧ cms.length = 64 * ρ.t ∧
  sum.length = 1920 * ρ.K ∧ ctx.length < 256 ∧ b = hd ++ le16 s ++ cms ++ sum ++ .ofNat 256 ctx.length :: ctx ++ msg
theorem read_pending_spec {row : params.Row} (hr : IsRow row ρ) (c : session.Committed) (b : Slice U8) : session.read_pending row c b ⦃ r =>
    (∃ hd q, r = .Ok (hd, q) ∧ q.c = c ∧
      Parts ρ (bytes b.val) (bytes hd.val) q.signers.val (bytes q.cms.val) (bytes q.sum.val) (bytes q.ctx.val) (bytes q.msg.val)) ∨
    (r = .Err .Malformed ∧ ∀ hd s cms sum ctx msg, ¬ Parts ρ (bytes b.val) hd s cms sum ctx msg) ⦄ := by
  have := big; have := sizes ρ hr.mem; have ht := hr.t; have hK := hr.attempts
  have short : b.length < 67 + 64 * ρ.t + 1920 * ρ.K → ∀ hd s cms sum ctx msg, ¬ Parts ρ (bytes b.val) hd s cms sum ctx msg :=
    fun c _ _ _ _ _ _ ⟨h1, h2, h3, _, e⟩ => by have := of_bytes e; simp at this c; omega
  unfold session.read_pending
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, short (by simp at c ⊢; omega)⟩))
  refine try_ok _ _ (spec_bind (word_at h1) ?_)
  rintro ⟨_, r2⟩ (⟨s, rfl, h2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, short (by simp at c ⊢; omega)⟩))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = 64 * ρ.t := by scalar_tac
  refine spec_bind (take_at h2 n) ?_
  rintro ⟨_, r3⟩ (⟨cms, rfl, h3, l3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, short (by simp at c ⊢; omega)⟩))
  refine try_ok _ _ (spec_bind (part_len_at hr) fun p hp => ?_)
  step as ⟨m, hm⟩
  rw [hp, hK] at hm
  refine spec_bind (take_at h3 m) ?_
  rintro ⟨_, r4⟩ (⟨sum, rfl, h4, l4⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, short (by simp at c ⊢; omega)⟩))
  refine try_ok _ _ (spec_bind (byte_at h4) ?_)
  rintro ⟨_, r5⟩ (⟨len, rfl, h5⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, short (by simp at c ⊢; omega)⟩))
  refine try_ok _ _ ?_
  have hl : (core.convert.num.FromUsizeU8.from len).val = len.val := by scalar_tac
  have hl' : len.val < 256 := by scalar_tac
  refine spec_bind (take_at h5 _) ?_
  rintro ⟨_, r6⟩ (⟨ctx, rfl, h6, l6⟩ | ⟨rfl, c⟩)
  swap
  · refine try_err _ _ ?_
    simp only [residual]
    refine (spec_ok _).2 (.inr ⟨rfl, fun hd' s' cms' sum' ctx msg ⟨g1, g2, g3, g4, e⟩ => ?_⟩)
    obtain ⟨z, hz⟩ := h5.2.2
    have lb := of_bytes e
    rw [e, List.append_assoc _ [byte len], List.append_assoc _ (_ :: ctx)] at hz
    have := congrArg Fin.val (List.cons.inj (List.append_inj hz (by simp; omega)).2).1
    simp [Nat.mod_eq_of_lt g4] at this lb c; omega
  refine try_ok _ _ (spec_bind (rest_at h6) ?_)
  rintro ⟨_, r7⟩ ⟨msg, rfl, e⟩
  refine try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, rfl, rfl, by simp, by simp; omega, by simp; omega, by simp; omega, ?_⟩))
  rw [e, show byte len = Fin.ofNat 256 (bytes ctx.val).length from Fin.ext (by simp [l6, hl, Nat.mod_eq_of_lt hl'])]
  simp

/-! ## Sign and Respond -/
theorem read_sign_spec (seeds tags : Usize) (h : seeds.val ≤ 16 ∧ tags.val ≤ 16) (b : Slice U8) : session.read_sign seeds tags b ⦃ r =>
    (∃ hd sds l, r = .Ok (hd, sds, l) ∧ sds.val.length = 48 * seeds.val ∧ l.val.length = 32 * tags.val ∧
      bytes b.val = bytes hd.val ++ bytes sds.val ++ bytes l.val) ∨
    (r = .Err .Malformed ∧ b.length ≠ 64 + 48 * seeds.val + 32 * tags.val) ⦄ := by
  have := big
  unfold session.read_sign
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
  refine try_ok _ _ ?_
  step as ⟨n, hn⟩
  refine spec_bind (take_at h1 n) ?_
  rintro ⟨_, r2⟩ (⟨sds, rfl, h2, l2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
  refine try_ok _ _ (spec_bind (wiped_spec _ _) ?_)
  rintro _ rfl
  step as ⟨m, hm⟩
  refine spec_bind (take_at h2 m) ?_
  rintro ⟨_, r3⟩ (⟨l, rfl, h3, l3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩)
  · exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, _, rfl, by omega, by omega, by simpa using e⟩))
  · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr ⟨rfl, by simp at c ⊢; omega⟩))
theorem read_respond_spec (K : Usize) (h : K.val ≤ 256) (b : Slice U8) : session.read_respond K b ⦃ r =>
    (∃ hd w, r = .Ok (hd, w) ∧ w.val.length = K.val) ∨ r = .Err .Malformed ⦄ := by
  unfold session.read_respond
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
  refine try_ok _ _ (spec_bind (reader_codes_spec r1 b _ K h1.le (.inl rfl) (by omega)) ?_)
  rintro ⟨x, r2⟩ ⟨e, h2⟩
  dsimp only at h2
  split_ifs at h2
  · obtain ⟨-, w, rfl, hw⟩ := h2
    refine try_ok _ _ (spec_bind (reader_done_spec r2 b) fun y hy => ?_)
    rw [hy, e, h1.1]
    split_ifs
    · exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, rfl, by simpa using congrArg List.length hw⟩))
    · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
  · rw [h2.2, h1.1]; exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
  · rw [h2.1, h1.1]; exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
end Sess
end Rime.Tie
