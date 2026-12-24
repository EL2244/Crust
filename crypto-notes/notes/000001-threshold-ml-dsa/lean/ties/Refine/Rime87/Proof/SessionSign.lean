import Refine.Rime87.Proof.SessionBits
/-! # session.rs: Sign -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess

omit X in
theorem members_le (s : U16) : sets.members s ⦃ r => r.val.length ≤ 16 ⦄ := spec_mono (members_spec s) fun r h => by
  have := congrArg List.length h
  rw [nats_length, List.length_map] at this
  exact this ▸ (List.length_filter_le ..).trans (by simp)
omit X in
theorem taggers_le (h : Ready O x g a) (r : session.Revealed) :
    session.Signer.taggers x r ⦃ v => v.val.length ≤ 16 ∧ (r.c.handles.val = [] → v.val = []) ⦄ := by
  have := sizes ρ h.keyed.row.mem; have hp : x.share.i.val = a.i.val + 1 := h.party; have : a.i.val < ρ.n := a.i.isLt
  unfold session.Signer.taggers sets.others_in
  step as ⟨b, hb⟩
  refine spec_ite (fun _ => (spec_ok _).2 (by simp)) fun c => ?_
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok]
  exact spec_mono (members_le _) fun v hv => ⟨hv, fun e => absurd (by simp [hb, e]) c⟩
/-- A state of another key or party. -/
theorem pads_foreign (h : Ready O x g a) (r : session.Revealed) (hr : ¬ Owns g a r.c.owner) (b : Slice U8) :
    session.Signer.pads x r b ⦃ z => z = .Err .Malformed ∨ z = .Err .Refused ⦄ := by
  unfold session.Signer.pads
  refine spec_bind (members_le _) fun ms hm => spec_bind (taggers_le h r) fun os ho => ?_
  refine spec_bind (read_sign_spec _ _ ⟨by simpa using hm, by simpa using ho.1⟩ b) ?_
  rintro _ (⟨hd, sds, l, rfl, -⟩ | ⟨rfl, -⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inl rfl))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u _ => spec_bind (owns_spec h _) fun w hw => ?_
  exact spec_ite (fun c => absurd (hw.1 (Bool.and_eq_true _ _ ▸ c).2) hr) fun _ => (spec_ok _).2 (.inr rfl)
variable {r : session.Revealed} {hd : Dig} {v : Masked.Values ρ} {c : Masked.Session ρ (φ.world87 κ)}
theorem pads_short (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) (hb : b.length ≠ 64 + 48 * ρ.t) :
    session.Signer.pads x r b ⦃ z => z = .Err .Malformed ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.pads
  refine spec_bind (members_model (n := ρ.n) (by omega) hr.set) fun ms hm => spec_bind (taggers_le h r) fun os ho => ?_
  have lm : ms.val.length = ρ.t := by simpa [c.S.2] using congrArg List.length hm
  refine spec_bind (read_sign_spec _ _ ⟨by simp; omega, by simpa using ho.1⟩ b) ?_
  rintro _ (⟨hd, sds, l, rfl, l1, l2, e⟩ | ⟨rfl, -⟩)
  · have := of_bytes e
    have l0 : l.val.length = 0 := by simpa [ho.2 hr.c.plain] using l2
    simp [lm, l0] at this l1 hb; omega
  · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 rfl)
theorem pads_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) {hd' sd}
    (hb : bytes b.val = signBytes hd' c.S sd) : session.Signer.pads x r b ⦃ z => if hd' ≠ hd then z = .Err .Refused else
      (unopened O g (listOf c.S.1) sd c.commits).elim (∃ p, z = .Ok p ∧ ArePads g O p.val (listOf c.S.1) sd)
        fun _ => Refuses z .coordinator ⦄ := by
  have := sizes ρ h.keyed.row.mem
  have lS : (listOf c.S.1).length = ρ.t := by rw [listOf_length, c.S.2]
  unfold session.Signer.pads
  refine spec_bind (members_model (n := ρ.n) (by omega) hr.set) fun ms hm => spec_bind (taggers_le h r) fun os ho => ?_
  have lm : ms.val.length = ρ.t := by simpa [c.S.2] using congrArg List.length hm
  have lb := of_bytes hb
  rw [signBytes, List.length_append, row_length, lS, length_B] at lb
  refine spec_bind (read_sign_spec _ _ ⟨by simp; omega, by simpa using ho.1⟩ b) ?_
  rintro _ (⟨hd1, sds, l, rfl, l1, l2, e⟩ | ⟨rfl, e⟩)
  swap; · simp [ho.2 hr.c.plain, lm, lb] at e
  have l0 : l.val = [] := List.length_eq_zero_iff.1 (by simpa [ho.2 hr.c.plain] using l2)
  rw [hb, l0, bytes_nil, List.append_nil, signBytes] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u hu => spec_bind (owns_spec h _) fun w hw => ?_
  have hu' : (u && w) = true ↔ hd' = hd := by
    rw [Bool.and_eq_true, hw, hu, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj, hr.c.hd, dig_of e1.symm]
    exact and_iff_left hr.c.owner
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos (mt hu'.2 d)])
  simp only [if_neg (not_not.2 (hu'.1 d))]
  refine spec_bind (open_seeds_spec hX h.keyed _ (by simpa using hm) (by omega) _ _ (sd := sd) (d := c.commits) (by simpa using e2.symm)
    (by rw [deref_val, hr.cms, members_eq])) ?_
  rintro ⟨pads, bad⟩ ⟨p1, p2⟩
  dsimp only at p1 p2
  generalize unopened O g (listOf c.S.1) sd c.commits = z at p2 ⊢
  cases z with
  | none =>
    refine spec_ite (fun d => absurd (UScalar.eq_of_val_eq p2 : bad = 0#u16) (bne_iff_ne.1 d)) fun _ => ?_
    refine spec_bind (untagged_nil _ _ (by simpa using ho.2 hr.c.plain) _ _) fun y hy => ?_
    rw [if_pos hy]; exact (spec_ok _).2 ⟨_, rfl, p1⟩
  | some j =>
    have p2' : bad.val = j.val + 1 := p2
    have nz : bad ≠ 0#u16 := fun e => by rw [e] at p2'; simp at p2'
    refine spec_ite (fun _ => ?_) fun d => absurd (bne_iff_ne.2 nz) d
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun e he => ?_
    unfold session.unopened
    rw [he, hr.c.plain, List.isEmpty_nil, if_pos rfl, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
omit X in
theorem opens_iff (sd : Fin ρ.n → Seed) :
    (∀ j, (opensAt O g c sd j).1 = c.commits j) ↔ unopened O g (listOf c.S.1) sd c.commits = none := by
  simp only [unopened, List.find?_eq_none, mem_listOf, decide_eq_true_eq, ne_eq, not_not, opensAt]
  exact forall_congr' fun j => by split_ifs with h <;> simp [h]
omit X in
theorem pad_eq (sd : Fin ρ.n → Seed) : ∑ j, (opensAt O g c sd j).2 = padOf O g (listOf c.S.1) sd := by
  rw [padOf_listOf, ← Finset.sum_subset (Finset.subset_univ c.S.1) fun j _ h => by simp [opensAt, h]]
  exact Finset.sum_congr rfl fun j h => by simp [opensAt, h]
omit X in
theorem open_pads_spec (pads : Slice (alloc.vec.Vec U8)) : session.open_pads pads ⦃ _ => True ⦄ := by
  unfold session.open_pads session.open_pads_loop
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial (fun m it it' _ hm e _ => ?_) fun it it' e _ => ?_ <;>
    unfold session.open_pads_loop.body <;> simp only [e, bind_tc_ok]
  · step as ⟨w, _⟩
    exact spec_bind (ct.open_slice_spec _ _) fun _ _ => (spec_ok _).2 (by simp)
  · exact (spec_ok _).2 (by simp)
variable (O g a c v) in
/-- The code's picks and label, and the model's responses w under them. -/
def Steers (sd : Fin ρ.n → Seed) (y : alloc.vec.Vec (Option rime.steer.Pick) × Array U8 64#usize) (w : Fin ρ.K → Option (Vec 7 Fq)) : Prop :=
  let W k := openSum ρ.t (c.sum k - padOf O g (listOf c.S.1) sd k)
  ArePicks g y.1.val c.mu W (fun k => pickAt O g c.mu (W k)) ∧ w = answersBy O a c.S (dig y.2) v fun k => pickAt O g c.mu (W k)
/-- The picks and the label of the challenges, or the reason of the refusal. -/
theorem steer_at (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) {hd' sd}
    (hb : bytes b.val = signBytes hd' c.S sd) : session.Signer.steer x r b ⦃ z => if hd' ≠ hd then z = .Err .Refused else
      Matches z (signAt O g a c v sd) (signBlame O g.gid c sd) (Steers O g a v c sd) ⦄ := by
  unfold session.Signer.steer
  refine spec_bind (pads_spec hX h hr b hb) fun z hz => ?_
  by_cases d : hd' ≠ hd
  · rw [if_pos d] at hz; subst hz
    exact try_err _ _ (by simp only [residual, if_pos d]; exact (spec_ok _).2 rfl)
  simp only [if_neg d] at hz ⊢
  have blame : signBlame O g.gid c sd = (unopened O g (listOf c.S.1) sd c.commits).elim .refused
    fun _ => .coordinator := rfl
  simp only [signAt, pad_eq, opens_iff, blame]
  generalize unopened O g (listOf c.S.1) sd c.commits = u at hz ⊢
  cases u with
  | some j =>
    obtain ⟨e, rfl, he⟩ := hz
    rw [if_neg (by simp)]
    exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨e, rfl, he⟩)
  | none =>
    obtain ⟨pads, rfl, hp⟩ := hz
    refine try_ok _ _ (spec_bind (open_pads_spec _) fun _ _ => spec_bind (steer_all_spec hX h.keyed r.mu _ (by simpa using hr.sum) _ (by simpa using hp)) fun pk hk => ?_)
    rw [hr.mu] at hk
    refine spec_bind (some_spec (picks := pk.deref) (by simpa using hk)) fun s hs => spec_ite (fun e => ?_) fun e => ?_
    · rw [if_pos ⟨rfl, hs.1 e⟩]
      refine spec_bind (challenges_spec hX h.keyed r.ssid (picks := pk.deref) (by simpa using hk)) fun lb hl => ?_
      exact (spec_ok _).2 ⟨_, rfl, hk, funext fun k => by
        rw [hl, hr.ssid]; unfold answersAt answersBy picksAt; with_reducible rfl⟩
    · rw [if_neg fun w => e (hs.2 w.2)]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem bits_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (lb : Array U8 64#usize)
    (picks : Slice (Option rime.steer.Pick)) {W p} (hp : ArePicks g picks.val c.mu W p) : session.Signer.bits x r lb picks
    ⦃ b => b.val.length = ρ.K ∧ ∀ k : Fin ρ.K, (b.val[k.val]!).val = (answersBy O a c.S (dig lb) v p k).isSome.toNat ⦄ := by
  unfold session.Signer.bits
  refine spec_bind (h.rest c.S r.s hr.set hr.mem) fun rest h1 => spec_bind (all_bits_spec hX h hr hp lb rest h1) fun bits hb => ?_
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  rw [spec_ok]; exact hb
theorem signed_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (lb : Array U8 64#usize)
    (picks : Slice (Option rime.steer.Pick)) {W p} (hp : ArePicks g picks.val c.mu W p) : session.Signer.signed x r lb picks
    ⦃ o => bytes o.val = answerBytes (answersBy O a c.S (dig lb) v p) ∧ o.val.length ≤ 2 ^ 21 ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have hK := h.keyed.row.attempts
  unfold session.Signer.signed
  refine spec_bind (bits_spec hX h hr lb picks hp) fun bits hb => spec_bind (h.scaled c.S r.s hr.set hr.mem) fun sh h2 => ?_
  step as ⟨i, hi⟩
  refine spec_bind (response_len_at h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  rw [hn] at hj
  step as ⟨k, hk⟩
  refine spec_bind (flags_spec _ (by omega) (fun k => (answersBy O a c.S (dig lb) v p k).isSome) (by rw [deref_val]; exact hb)) fun f hf => ?_
  have lf := of_bytes hf
  rw [flagBytes_length] at lf
  refine spec_bind (extend_spec _ _ (by simp)) fun o ho => ?_
  refine spec_mono (answers_spec hX h r.s hr.set hp lb sh h2 (fun _ => true) _ (by rw [deref_val]; exact hb) _
    (by rw [deref_val]; exact hr.c.nonces) o (by simp [ho]; omega)) fun y hy => ?_
  exact ⟨by rw [hy.2, ho, answerBytes_eq, ← hf]; simp; rfl, by omega⟩
theorem steer_err (r : session.Revealed) (b : Slice U8) {P : Abort → Prop} (h : session.Signer.pads x r b ⦃ z => ∃ e, z = .Err e ∧ P e ⦄) :
    session.Signer.steer x r b ⦃ z => ∃ e, z = .Err e ∧ P e ⦄ := by
  unfold session.Signer.steer
  refine spec_bind h ?_
  rintro _ ⟨e, rfl, he⟩
  exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨e, rfl, he⟩)
omit X in
theorem spec_same {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) {r : α} (e : m = ok r) : P r := by
  rw [e] at h; exact (spec_ok _).1 h
omit X in
/-- A string of the length of a Sign request is one. -/
theorem sign_of (S : SignerSet (G φ κ)) (b : Bytes) (h : b.length = 64 + 48 * ρ.t) : ∃ hd sd, b = signBytes hd S sd :=
  ⟨fix 64 b, fun j => fix 48 ((b.drop 64).drop (48 * (listOf S.1).idxOf j)), by
    rw [signBytes, row_of _ (listOf_nodup _) _ (by rw [List.length_drop, listOf_length, S.2, h]; exact Nat.add_sub_cancel_left ..),
      bytes_fix _ (by omega), List.take_append_drop]⟩
variable (O g a hd v c) in
/-- The claim OnSign, with the model's step as an expression. -/
def OnAt {α : Type} (b : Bytes) (z : Res α) (P : (Fin ρ.n → Seed) → α → (Fin ρ.K → Option (Vec 7 Fq)) → Prop) : Prop :=
  (b.length ≠ 64 + 48 * ρ.t → Refuses z .malformed) ∧ ∀ hd' sd, b = signBytes hd' c.S sd →
    if hd' ≠ hd then Refuses z .refused else Matches z (signAt O g a c v sd) (signBlame O g.gid c sd) (P sd)
theorem steer_on (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) :
    session.Signer.steer x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z (Steers O g a v c) ⦄ := by
  by_cases l : b.length = 64 + 48 * ρ.t
  · obtain ⟨hd₀, sd₀, e₀⟩ := sign_of c.S (bytes b.val) (by simpa using l)
    obtain ⟨z, e, -⟩ := spec_imp_exists (steer_at hX h hr b e₀)
    rw [e]
    refine (spec_ok _).2 ⟨fun n => absurd (by simpa using l) n, fun hd' sd e' => ?_⟩
    have := spec_same (steer_at hX h hr b e') e
    by_cases d : hd' ≠ hd
    · rw [if_pos d] at this ⊢; exact ⟨_, this, rfl⟩
    · rwa [if_neg d] at this ⊢
  · refine spec_mono (steer_err r b (P := (· = .Malformed)) (spec_mono (pads_short h hr b l) fun z e => ⟨_, e, rfl⟩)) ?_
    rintro _ ⟨_, rfl, rfl⟩
    refine ⟨fun _ => ⟨_, rfl, rfl⟩, fun hd' sd e => absurd ?_ l⟩
    have := of_bytes e
    rw [signBytes, List.length_append, row_length, listOf_length, c.S.2, length_B] at this
    exact this
omit X in
/-- The steps after steering. -/
theorem on_bind {α β : Type} {b : Bytes} {z : Res α} {P Q} (hz : OnAt O g a hd v c b z P)
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res β))
    (h1 : ∀ y sd w, P sd y w → f (.Continue y) ⦃ r => Gives r (Q sd · w) ⦄) (h2 : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
    (core.result.Result.Insts.CoreOpsTry.branch z >>= f) ⦃ r => OnAt O g a hd v c b r Q ⦄ := by
  cases z with
  | Err e =>
    refine try_err _ _ (h2 e ▸ (spec_ok _).2 ⟨fun l => ?_, fun hd' sd l => ?_⟩)
    · obtain ⟨_, u, w⟩ := hz.1 l; cases u; exact ⟨_, rfl, w⟩
    · have := hz.2 hd' sd l
      split_ifs at this ⊢
      · obtain ⟨_, u, w⟩ := this; cases u; exact ⟨_, rfl, w⟩
      · generalize signAt O g a c v sd = o at this ⊢
        cases o <;> obtain ⟨_, u, w⟩ := this <;> cases u
        exact ⟨_, rfl, w⟩
  | Ok y =>
    have get (hd' sd) (l : b = signBytes hd' c.S sd) : ¬ hd' ≠ hd ∧ ∃ w, signAt O g a c v sd = some w ∧ P sd y w := by
      have := hz.2 hd' sd l
      split_ifs at this with d
      · obtain ⟨_, u, -⟩ := this; cases u
      · generalize signAt O g a c v sd = o at this ⊢
        cases o <;> obtain ⟨_, u, w⟩ := this <;> cases u
        exact ⟨d, _, rfl, w⟩
    have l : b.length = 64 + 48 * ρ.t := by by_contra n; obtain ⟨_, u, -⟩ := hz.1 n; cases u
    obtain ⟨hd₀, sd₀, e₀⟩ := sign_of c.S b l
    obtain ⟨-, w₀, -, p₀⟩ := get _ _ e₀
    obtain ⟨r, e, -⟩ := spec_imp_exists (h1 y _ _ p₀)
    refine try_ok _ _ (e ▸ (spec_ok _).2 ⟨fun n => absurd l n, fun hd' sd l => ?_⟩)
    obtain ⟨d, w, e', p⟩ := get _ _ l
    rw [if_neg d, e']; exact spec_same (h1 y _ _ p) e
theorem sign_other (h : Ready O x g a) (md : Form.mode ≠ .plain) (r b) : session.Signer.sign x r b = ok (.Err .Refused) := by
  unfold session.Signer.sign
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, masked_ne, h.keyed.row.wanted, bind_tc_ok]
  rw [if_pos (by revert md; cases Form.mode <;> simp)]
theorem sign_on (hX : Computes φ O) (h : Ready O x g a) (md : Form.mode = .plain) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) :
    session.Signer.sign x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z fun _ m y => bytes m.val = answerBytes y ∧ m.val.length ≤ 2 ^ 21 ⦄ := by
  unfold session.Signer.sign
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, masked_ne, h.keyed.row.wanted, bind_tc_ok]
  rw [if_neg (by simp [md])]
  refine spec_bind (steer_on hX h hr b) fun z hz => on_bind hz _ ?_ residual
  rintro ⟨picks, lb⟩ sd w ⟨h1, rfl⟩
  exact spec_bind (signed_spec hX h hr lb _ (by simpa using h1)) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
theorem flag_other (h : Ready O x g a) (md : Form.mode ≠ .flags) (r b) : session.Signer.flag x r b = ok (.Err .Refused) := by
  unfold session.Signer.flag
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, flags_ne, bind_tc_ok]
  rw [if_pos (by simp [md])]
theorem flag_on (hX : Computes φ O) (h : Ready O x g a) (md : Form.mode = .flags) (hr : IsRevealed g a r hd (v, c)) (b : Slice U8) :
    session.Signer.flag x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z fun _ o y =>
      bytes o.2.val = flagBytes (fun k => (y k).isSome) ∧ IsFlagged O g a o.1 hd y ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.flag
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, flags_ne, bind_tc_ok]
  rw [if_neg (by simp [md])]
  refine spec_bind (steer_on hX h hr b) fun z hz => on_bind hz _ ?_ residual
  rintro ⟨picks, lb⟩ sd w ⟨h1, rfl⟩
  refine spec_bind (bits_spec hX h hr lb _ (by simpa using h1)) fun bits hb =>
    spec_bind (flags_spec _ (by omega) _ (by rw [deref_val]; exact hb)) fun o ho => (spec_ok _).2 ⟨_, rfl, ho, ?_⟩
  exact ⟨hr.c.owner, hr.c.hd, c.S, v, _, _, _, hr.mem, hr.set, h1, hr.c.nonces, rfl, hb⟩
/-- A call that begins by steering refuses where the pads do. -/
theorem foreign_steer (h : Ready O x g a) (r : session.Revealed) (hr : ¬ Owns g a r.c.owner) (b : Slice U8) :
    session.Signer.steer x r b ⦃ Stops ⦄ :=
  spec_mono (steer_err r b (P := fun e => e = .Malformed ∨ e = .Refused) (spec_mono (pads_foreign h r hr b) fun _ e =>
    e.elim (fun e => ⟨_, e, .inl rfl⟩) fun e => ⟨_, e, .inr rfl⟩)) fun _ ⟨_, e, u⟩ =>
      u.elim (fun u => .inl ⟨_, e, u ▸ rfl⟩) fun u => .inr ⟨_, e, u ▸ rfl⟩
end Sess
end Rime.Mldsa87.MaskedForm.Tie
