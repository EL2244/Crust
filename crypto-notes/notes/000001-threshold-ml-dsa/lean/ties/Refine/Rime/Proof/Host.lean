import Refine.Rime.Statement.Host
import Refine.Rime.Proof.Keygen
import Refine.Rime.Proof.Frame
import Refine.Rime.Proof.Sets
import Refine.Rime.Proof.SessionBase
import Rime.Proof.Encoding.OneBase
/-! # host.rs, and the frames of link.rs -/
noncomputable section
namespace Rime.Tie.Host
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess

theorem same (s : Slice U8) (a : Array U8 64#usize) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) _ _
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
section
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} (hX : Computes φ O) (step : host.Step) {q : Slice U8} (hq : Room q.length)
include hX hq
theorem head_spec (gid) (l : U16) : host.head gid l step q ⦃ r => bytes r.val = head O (dig gid) l.val step (bytes q.val) ⦄ := by
  have := big
  have room : q.val.length + 2 ^ 22 ≤ Usize.max := hq
  have no : (IScalar.hcast .U16 (read_discriminant step) : U16).val = code step := by
    cases step <;> simp [host.Step.read_discriminant, read_discriminant, IScalar.hcast_val_eq, code]
  unfold host.head
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "reply" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ =>
    spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => spec_bind (word_frame a2 _ (by simp at l1; omega)) fun f ⟨a3, l3⟩ =>
    spec_bind (part_frame a3 _ (by simp at l1; omega)) fun f ⟨a4, _⟩ => spec_mono (public_frame hX a4 _) fun r hr => ?_
  rw [hr, no, to_slice_val, head, named, dig_bytes]; rfl
theorem new_spec (gid) (l : U16) : link.Asked.new gid l step q ⦃ a => a.due = decide (q.val ≠ []) ∧ a.step = step ∧ a.bytes.val = q.val ∧
    bytes a.head.val = head O (dig gid) l.val step (bytes q.val) ⦄ := by
  unfold link.Asked.new core.slice.Slice.is_empty
  simp only [pure, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (head_spec hX step hq gid l) fun a ha => (spec_ok _).2 ⟨?_, rfl, hv, ha⟩
  simp only [decide_eq_true_eq, decide_eq_decide]
  exact not_congr ⟨fun c => List.eq_nil_of_length_eq_zero (by scalar_tac), fun c => by have : q.val.length = 0 := by rw [c]; rfl
                                                                                       scalar_tac⟩
end
section
variable [X : rime.Ext]
theorem under_spec (a : Array U8 64#usize) (b : Slice U8) : host.under a b ⦃ u => u = true ↔ 64 < b.length ∧ bytes a.val <+: bytes b.val ⦄ := by
  unfold host.under
  refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff, not_and]; intro h; exact absurd (by scalar_tac) c)
  have c : 64 < b.length := by scalar_tac
  step as ⟨s, hs, _⟩
  replace hs : s.val = b.val.take 64 := by simpa [List.slice] using hs
  rw [same, spec_ok, decide_eq_true_iff, hs, and_iff_right c, List.prefix_iff_eq_take, Rust.bytes_length, a.property]
  exact ⟨fun e => by rw [← e]; simp [bytes, List.map_take], fun e => bytes_injective (by rw [e]; simp [bytes, List.map_take])⟩
theorem answers_spec (a : link.Asked) (b : Slice U8) :
    link.Asked.answers a b ⦃ u => u = true ↔ a.due = true ∧ 64 < b.length ∧ bytes a.head.val <+: bytes b.val ⦄ := by
  unfold link.Asked.answers
  exact spec_ite (fun c => spec_mono (under_spec _ _) fun u h => by rw [h, and_iff_right c]) fun c => (spec_ok _).2 (by simp [c])
theorem fits_spec (a : link.Asked) (b : Slice U8) :
    link.Asked.fits a b ⦃ u => u = true ↔ b.val = [] ∨ a.due = true ∧ 64 < b.length ∧ bytes a.head.val <+: bytes b.val ⦄ := by
  unfold link.Asked.fits core.slice.Slice.is_empty
  simp only [pure, bind_tc_ok]
  refine spec_ite (fun c => (spec_ok _).2 (iff_of_true rfl (.inl (List.eq_nil_of_length_eq_zero (by scalar_tac))))) fun c =>
    spec_mono (answers_spec a b) fun u h => ?_
  rw [h, or_iff_right fun e => c (by have : b.val.length = 0 := by rw [e]; rfl
                                     scalar_tac)]
theorem value_spec (a : link.Asked) (b : Slice U8) : link.Asked.value a b ⦃ v => v.val = if a.due = true then b.val.drop 64 else a.bytes.val ⦄ := by
  unfold link.Asked.value
  refine spec_ite (fun c => ?_) fun c => by rw [vec_clone]; exact (spec_ok _).2 (if_neg c).symm
  rw [if_pos c]
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (List.drop_eq_nil_of_le (by scalar_tac)).symm
  step as ⟨u, hu, _⟩
  exact spec_mono (to_vec_spec _) fun v hv => by rw [hv, hu]
theorem framed_spec (a : Array U8 64#usize) (m : alloc.vec.Vec U8) (hm : m.length + 64 ≤ Usize.max) : link.framed a m ⦃ r => r.val = a.val ++ m.val ⦄ := by
  unfold link.framed
  refine spec_bind (wiped_spec _ _) fun v hv => ?_
  subst hv
  simp only [lift, bind_tc_ok]
  refine spec_mono (pack_join_spec _ _ (by simp at hm ⊢; omega)) fun r hr => ?_
  rw [hr, to_slice_val, deref_val]
end
theorem frames : Frames := by
  refine ⟨fun φ ρ κ O hX step q hq => ⟨fun x => head_spec hX step hq _ _, fun x => ?_, fun gid l => spec_mono (new_spec hX step hq gid l) ?_⟩,
    fun a m hm => framed_spec a m (by unfold Room at hm; omega), fun y l s q y' l' s' q' hl hl' h e => ?_⟩
  · simpa only [clear_link.ClearSigner.head, clear_link.ClearSigner.group, clear_link.ClearSigner.party, clear.ClearSigner.group, clear.ClearSigner.party,
      group.Group.impl.gid, bind_tc_ok] using head_spec hX step hq x.x.c.g.gid x.x.share.i
  · rintro a ⟨h1, -, h3, h4⟩ b
    have due : a.due = true ↔ q.val ≠ [] := by rw [h1, decide_eq_true_iff]
    refine ⟨spec_mono (answers_spec a b) fun u h => by rw [h, due, h4], spec_mono (fits_spec a b) fun u h => by rw [h, due, h4],
      spec_mono (value_spec a b) fun v h => ?_⟩
    rw [h, h3]
    by_cases c : q.val = []
    · rw [if_pos c, if_neg (fun d => due.1 d c), c]
    · rw [if_neg c, if_pos (due.2 c)]
  have small (s : host.Step) : code s < 2 ^ 16 := by cases s <;> decide
  have := frame_parts (by
    have : (padded "rime/keygen/reply").length = 64 := by decide
    simp [frame_eq, this, le64_length, le16] at h ⊢; omega) e
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨a, b, c, d⟩ := this
  refine ⟨inj_B.1 a, le16_inj hl hl' b, ?_, d⟩
  replace c := le16_inj (small _) (small _) c
  cases s <;> cases s' <;> first | rfl | cases c
theorem notes : Notes := fun x y own b c r e => by
  unfold host.OpenSession.request_pair core.slice.Slice.is_empty
  simp only [e, pure, bind_tc_ok]
  refine spec_ite (fun z => ?_) fun z => (spec_ok _).2 ⟨rfl, (if_neg fun a => z (by simp [a.1])).mpr rfl⟩
  have z : c.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
  by_cases n : r = .Err .Nobody
  swap
  · have : ∀ r : Res (alloc.vec.Vec U8), r ≠ .Err .Nobody → r = r ∧ if c.val = [] ∧ r = .Err .Nobody then
        ∃ q : U16, q.val = 2 ^ (own.val - 1) ∧ judge.OpenSession.silent x q = ok x else x = x := fun r n => ⟨rfl, (if_neg fun a => n a.2).mpr rfl⟩
    rcases r with v | a
    · simpa using this _ n
    · cases a <;> first | exact absurd rfl n | simp
  subst n
  have seat : 1 ≤ own.val ∧ own.val - 1 < 16 := by
    unfold judge.OpenSession.pair_request at e
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (has_spec x.s own)
    rw [array_ne, bind_tc_ok, eu, bind_tc_ok] at e
    split_ifs at e with _ _ _ h <;> try cases Result.ok_injective e
    all_goals
      rw [hu, Bool.and_eq_true, decide_eq_true_iff] at h
      exact ⟨h.1, by_contra fun a => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by scalar_tac : x.s.val < 2 ^ 16) (Nat.pow_le_pow_right two_pos (by omega)))] at h
        exact nomatch h.2⟩
  dsimp only
  rw [bind_tc_ok, bind_tc_ok]
  show (own - 1#u16 >>= fun i => 1#u16 <<< i >>= fun w => judge.OpenSession.silent x w >>= fun x' => ok (core.result.Result.Err Abort.Nobody, x')) ⦃ _ ⦄
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  have ew : w.val = 2 ^ (own.val - 1) := by
    rw [hw, hi, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) seat.2) (by simp [U16.size, U16.numBits]))
  have s : judge.OpenSession.silent x w = ok { x with quiet := x.quiet ||| (w &&& x.s) } := by simp [judge.OpenSession.silent, lift]
  rw [s, bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, ?_⟩
  split
  · exact ⟨w, ew, s⟩
  · simp_all
theorem form_ok [rime.Ext] (r : params.Row) : ∃ f, params.Row.form r = ok f := by
  unfold params.Row.form; cases r.suite <;> exact ⟨_, rfl⟩
theorem form_ne (a b : params.Form) :
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm a b = ok (decide (a ≠ b)) :=
  (ne_of_eq _ (form_eq a b)).trans (by simp)
theorem expects : Expects := by
  refine ⟨fun place s d f r e => ?_, fun gid s d c p r e => ?_, fun r => ⟨rfl, rfl, rfl⟩, fun d r e => ?_, fun s d b r e => ?_, fun y order h => ?_, fun s d b r e => ?_⟩
  · unfold host.KeyGen.start_at
    rw [e, bind_tc_ok]
    rcases r with ⟨run, m⟩ | a
    · refine try_ok _ _ ?_
      exact spec_ite (fun c => (spec_ok _).2 (if_pos c).symm) fun c => (spec_ok _).2 (if_neg c).symm
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 rfl
  · unfold host.repair_key_for
    rw [e, bind_tc_ok]
    rcases r with ⟨shown, ek⟩ | a
    · refine try_ok _ _ ?_
      show (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 shown gid >>= fun b => if b then _ else _) ⦃ _ ⦄
      rw [array_eq, bind_tc_ok]
      exact spec_ite (fun c => (spec_ok _).2 (if_pos (by simpa using c)).symm) fun c => (spec_ok _).2 (if_neg (by simpa using c)).symm
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 rfl
  · unfold host.description_row
    rw [e, bind_tc_ok]
    rcases r with z | a
    · exact try_ok _ _ ((spec_ok _).2 rfl)
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 rfl
  · unfold open_link.OpenSigner.recover
    rw [e, bind_tc_ok]
    rcases r with x | a
    · refine try_ok _ _ ?_
      obtain ⟨f, hf⟩ := form_ok x.g.row
      dsimp only
      rw [hf, bind_tc_ok, form_eq, bind_tc_ok]
      exact spec_ite (fun c => (spec_ok _).2 (if_pos (by rw [of_decide_eq_true c])).symm)
        fun c => (spec_ok _).2 (if_neg fun z => c (decide_eq_true (Result.ok_injective z))).symm
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 rfl
  · unfold open_link.OpenCoordinator.new
    obtain ⟨f, hf⟩ := form_ok y.row
    rw [hf] at h
    rw [hf, bind_tc_ok, form_ne, bind_tc_ok, if_pos (by simpa using h)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · unfold clear_link.ClearSigner.recover
    rw [e, bind_tc_ok]
    rcases r with z | a
    · exact try_ok _ _ ((spec_ok _).2 rfl)
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 rfl
theorem places : Places := fun φ ρ hρ κ O hX p d hp hd => ⟨by
  obtain ⟨r, e, z, rfl, hz⟩ := spec_imp_exists (read_desc hX hρ hp d hd)
  refine spec_mono (expects.2.2.2.1 d _ e) fun r a => ⟨_, a, hz.row.t, hz.row.n, hz.row.attempts, hz.row.suite, hz.row.bound, hz.row.wanted⟩,
  fun s fresh i hi place => by
  obtain ⟨r₀, e₀, h₀⟩ := spec_imp_exists (Keygen.start_spec hX hρ hp d hd s fresh)
  replace h₀ := h₀.2 i hi
  refine spec_mono (expects.1 place s d fresh r₀ e₀) fun r a => ?_
  unfold Matches at h₀
  cases hy : run O (key fresh) (Model.round1 p (key s) i) with
  | none =>
    rw [hy] at h₀; obtain ⟨e, rfl, he⟩ := h₀
    subst a; split
    · exact e₀
    · exact .inr ⟨e, rfl, he⟩
  | some y =>
    rw [hy] at h₀; obtain ⟨z, rfl, -, hz⟩ := h₀
    have : z.1.i.val = number i := by
      cases hy2 : y.2 <;> rw [hy2] at hz <;> exact hz.1.party
    subst a; dsimp only; split
    · next c => rw [if_pos (UScalar.eq_of_val_eq (this.trans c.symm))]; exact e₀
    · next c => rw [if_neg fun e : z.1.i = place => c (e ▸ this)]; exact .inl ⟨_, rfl, rfl⟩⟩
end Rime.Tie.Host
