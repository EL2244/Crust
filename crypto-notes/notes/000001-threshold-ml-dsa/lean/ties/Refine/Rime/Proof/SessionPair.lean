import Refine.Rime.Proof.SessionSign
/-! # pair.rs -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess

section
omit X
theorem value_len_any (b : Bool) : pair.value_len b ⦃ r => r.val = 48 + 80 * b.toNat ⦄ := by
  have := big; have := Bool.toNat_le b
  unfold pair.value_len gate.PASS gate.GATE
  have e : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> rfl
  simp only [lift, bind_tc_ok]
  generalize core.convert.num.FromUsizeBool.from b = z at e ⊢
  exact spec_bind (Usize.mul_spec (by simp [e]; omega)) fun d hd => spec_mono (Usize.add_spec (by simp [hd, e]; omega)) fun r hr => by
    simp [hr, hd, e]
theorem value_len_spec : pair.value_len false ⦃ r => r.val = 48 ⦄ := by
  have := big
  unfold pair.value_len gate.PASS gate.GATE
  have e : (core.convert.num.FromUsizeBool.from false).val = 0 := rfl
  simp only [lift, bind_tc_ok]
  generalize core.convert.num.FromUsizeBool.from false = z at e ⊢
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  scalar_tac
theorem serves_spec {row : params.Row} (hr : IsRow row ρ) : pair.serves row ⦃ r => r = true ↔ ρ.t = 2 ⦄ := by
  unfold pair.serves
  simp [form_at hr, masked_masked, masked_flags, ← hr.t, UScalar.eq_equiv, em']
theorem ones_spec (b : Slice U8) (h : b.val.length ≤ 256) : session.ones b ⦃ _ => True ⦄ := by
  have := big
  unfold session.ones session.ones_loop
  refine index_loop _ (fun k (c : Usize) => c.val ≤ 255 * k) _ _ _ _ (by simp) (by simp) (fun m it it' c hm e hc => ?_)
    fun it it' c e _ => ?_ <;> unfold session.ones_loop.body <;> simp only [e, bind_tc_ok, lift]
  · step as ⟨u, _⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by scalar_tac⟩
  · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
/-- The two members of a set of two, in order. -/
theorem pair_seeds (S : Finset (Fin ρ.n)) (hS : S.card = 2) {i : Fin ρ.n} (hi : i ∈ S) (u w : Seed) :
    ((listOf S).flatMap fun j => B.bytes (if j = i then u else w)) = if rank S i = 0 then u.bytes ++ w.bytes else w.bytes ++ u.bytes := by
  have hl := listOf_length S; have nd := listOf_nodup S; have hr := listOf_rank hi; have := rank_lt hi
  rw [hS] at hl
  obtain ⟨j, k, e⟩ := List.length_eq_two.1 hl
  rw [e] at nd hr ⊢
  have ne : j ≠ k := by simpa using nd
  split_ifs with c
  · obtain rfl : j = i := by simpa [c] using hr
    simp [ne.symm]
  · obtain rfl : k = i := by rw [show rank S i = 1 by omega] at hr; simpa using hr
    simp [ne]
end
theorem respond_foreign (h : Ready O x g a) (c : session.Flagged) (hc : ¬ Owns g a c.owner) (b : Slice U8) :
    session.Signer.respond_to x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have hK := h.keyed.row.attempts
  unfold session.Signer.respond_to
  refine spec_bind (read_respond_spec _ (by omega) b) ?_
  rintro _ (⟨hd, w, rfl, l⟩ | rfl)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inl ⟨_, rfl, rfl⟩))
  refine try_ok _ _ (spec_bind (ones_spec _ (by simp; omega)) fun n _ => ?_)
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u _ => spec_bind (owns_spec h _) fun o ho => spec_ite (fun d => ?_) fun _ =>
    (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
  simp only [Bool.and_eq_true] at d
  exact absurd (ho.1 d.1.2) hc
omit X in
theorem read_pair_any (h : Ready O x g a) (c : session.Committed) (b : Slice U8) {P : Bytes → Res session.Pending → Prop}
    (hP : ∀ s : Slice U8, session.Signer.read_reveal x c s ⦃ P (bytes s.val) ⦄) {L : ℕ} (hL : L = 48 + 80 * Form.bound.toNat) :
    pair.Signer.read_pair x c b ⦃ r => if ρ.t ≠ 2 ∨ b.length < L then r = .Err .Malformed else
        (∃ e, r = .Err e ∧ P ((bytes b.val).take (b.length - L)) (.Err e)) ∨
        ∃ q w, r = .Ok (q, w) ∧ P ((bytes b.val).take (b.length - L)) (.Ok q) ∧ bytes w.val = (bytes b.val).drop (b.length - L) ⦄ := by
  unfold pair.Signer.read_pair
  rw [h.keyed.row.bound]
  refine spec_bind (value_len_any _) fun n hn => spec_bind (serves_spec h.keyed.row) fun s hs => ?_
  rw [← hL] at hn
  have e : ((decide (b.len < n) || decide ¬ s = true) = true) ↔ ρ.t ≠ 2 ∨ b.length < L := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs, UScalar.lt_equiv, hn, or_comm]; simp
  refine spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (e.1 d)])) fun d => ?_
  have d' := mt e.2 d
  simp only [if_neg d']
  have : L ≤ b.length := by omega
  step as ⟨i, hi⟩
  step as ⟨u, hu, _⟩
  have ei : i.val = b.length - L := by simp at hi; simp; omega
  refine spec_bind (hP u) ?_
  rw [hu, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, ei]
  rintro (q | e) hq
  · refine try_ok _ _ ?_
    step as ⟨w, hw, _⟩
    exact spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 (.inr ⟨_, _, rfl, hq, by rw [hv, hw, bytes_drop, ei]⟩)
  · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inl ⟨_, rfl, hq⟩))
omit X in
theorem clone_bytes (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU8.clone) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem early_spec [Free] (hX : Computes φ O) (h : Ready O x g a) (q : session.Pending) {v hd S cms sum ctx msg}
    (hq : IsPending g a q v (.reveal hd S cms sum ctx msg)) (y : Array U8 64#usize) (s : U16) (c m other : Slice U8) :
    pair.Signer.reveal_early x q y s c m other ⦃ r => if ρ.t ≠ 2 ∨ other.length ≠ 48 then r = .Err .Malformed else
      if ¬ (dig y = g.gid ∧ Approves s c m S ctx msg) then r = .Err .Refused else ∃ z w b, r = .Ok (z, w, b) ∧ bytes w.val = v.sd.bytes ∧
        IsRevealed g a z hd (v, sessionAt O g S cms sum ctx msg) ∧
        bytes b.val = signBytes hd S fun j => if j = a.i then v.sd else fixed 48 other.val ⦄ := by
  have := big
  unfold pair.Signer.reveal_early session.Pending.impl.signers session.Signer.handle wipe.Wiped.new
  simp only [h.keyed.row.free, Bool.false_eq_true, if_false, bind_tc_ok, bind_assoc_eq, lift]
  refine spec_bind value_len_spec fun n hn => ?_
  have e : ((other.len != n || x.g.row.t != 2#u16) = true) ↔ ρ.t ≠ 2 ∨ other.length ≠ 48 := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, UScalar.eq_equiv, hn, h.keyed.row.t, or_comm]; simp
  refine spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (e.1 d)])) fun d => ?_
  have d' := mt e.2 d
  simp only [if_neg d']
  have t2 : ρ.t = 2 := by omega
  have lo : other.val.length = 48 := by simp only [Slice.length] at d'; omega
  refine spec_bind (place_model hq.2.2.1 h.party) fun i hi => spec_bind (reveal_spec hX h q hq y s c m) fun z hz => ?_
  by_cases ap : ¬ (dig y = g.gid ∧ Approves s c m S ctx msg)
  · rw [if_pos ap] at hz; subst hz
    exact try_err _ _ (by simp only [residual, if_pos ap]; exact (spec_ok _).2 rfl)
  simp only [if_neg ap] at hz ⊢
  obtain ⟨⟨z, w⟩, rfl, z1, z2⟩ := hz
  refine try_ok _ _ (spec_bind (to_vec_spec _) fun th hth => ?_)
  rw [clone_bytes]
  refine spec_bind (Pₘ := (w = ·)) ((spec_ok _).2 rfl) fun _ ev => ?_
  subst ev
  have lw : w.val.length = 48 := (of_bytes z1).trans (length_B _)
  step as ⟨s2, e3, _⟩
  have own : bytes s2.val = v.sd.bytes := by rw [e3, ← z1]; simp [List.slice, List.take_of_length_le, lw]
  step as ⟨s3, e4, _⟩
  have peer : bytes s3.val = B.bytes (fixed 48 other.val) := by
    rw [e4, hth, bytes_fixed _ lo]; simp [List.slice, List.take_of_length_le, lo]
  have l2 := of_bytes own; have l3 := of_bytes peer
  rw [length_B] at l2 l3
  refine spec_bind (Pₘ := fun u => bytes u.val = if rank S.1 a.i = 0 then v.sd.bytes ++ B.bytes (fixed 48 other.val)
    else B.bytes (fixed 48 other.val) ++ v.sd.bytes) ?_ fun sds e5 => ?_
  · unfold pair.ordered
    refine spec_ite (fun c => ?_) fun c => ?_ <;> refine spec_mono (pack_join_spec _ _ (by simp; omega)) fun u hu => ?_ <;>
      simp only [decide_eq_true_eq, UScalar.eq_equiv, hi] at c
    · rw [hu, if_pos (by simpa using c), bytes_append, own, peer]
    · rw [hu, if_neg (by simpa using c), bytes_append, own, peer]
  have l5 : sds.val.length = 96 := by rw [of_bytes e5]; split_ifs <;> simp
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun u hu => ?_
  step as ⟨s5, e6, _⟩
  refine spec_bind (pack_join_spec _ _ (by simp [hu, e6, hth]; omega)) fun b hb => (spec_ok _).2 ⟨_, _, _, rfl, z1, z2, ?_⟩
  rw [hb, deref_val, hu, e6, hth, List.drop_of_length_le (by simp [lo]), List.append_nil, bytes_append, deref_val, e5, to_slice_val,
    ← dig_bytes, z2.c.hd, signBytes, pair_seeds S.1 (S.2.trans t2) z2.mem]
end Sess
end Rime.Tie
