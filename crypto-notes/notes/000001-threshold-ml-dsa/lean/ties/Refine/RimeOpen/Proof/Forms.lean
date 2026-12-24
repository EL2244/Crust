import Refine.RimeOpen.Proof.Sign
import Refine.Rime.Proof.SessionModes
/-! # States of another key, and the calls of other forms, are refused for a reason that the request fixes -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit X
variable {α β : Type} {P Q : Prop} {r : pack.Reader} {b : Slice U8} {pre : Bytes} {n : ℕ}
theorem By.bad (h : ¬ P) : By P (.Err .Malformed : Res α) := ⟨_, rfl, by rw [if_neg h]; rfl⟩
theorem By.good (h : P) : By P (.Err .Refused : Res α) := ⟨_, rfl, by rw [if_pos h]; rfl⟩
theorem By.iff {z : Res α} (h : By P z) (e : P ↔ Q) : By Q z := propext e ▸ h
theorem is_bad (h : ¬ P) : (ok (.Err .Malformed) : Result (Res α)) ⦃ By P ⦄ := (spec_ok _).2 (.bad h)
theorem is_good (h : P) : (ok (.Err .Refused) : Result (Res α)) ⦃ By P ⦄ := (spec_ok _).2 (.good h)
theorem by_on {z : Res β} (h : By Q z) (e : Q ↔ P) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α))
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (core.result.Result.Insts.CoreOpsTry.branch z >>= f) ⦃ By P ⦄ := by
  obtain ⟨w, rfl, h⟩ := h
  exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 ⟨_, rfl, propext e ▸ h⟩)
theorem halts_by (h : ¬ P) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α))
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (core.result.Result.Insts.CoreOpsTry.branch (.Err .Malformed) >>= f) ⦃ By P ⦄ :=
  by_on (.bad h) Iff.rfl f hf
theorem Long.lt {y : Bytes} (h : Long n y) : n < y.length := by obtain ⟨_, -, h⟩ := h; omega
theorem Long.slice (h : Long n (bytes b.val)) : n < b.length := by simpa using h.lt
theorem byte_there {v : U8} (h : At r b (pre ++ [byte v])) (e : pre.length = n) : (bytes b.val)[n]? = some (byte v) := by
  obtain ⟨z, hz⟩ := h.2.2
  rw [← hz, List.append_assoc, List.getElem?_append_right e.le, e, Nat.sub_self]; rfl
theorem long_iff {v : U8} (h : At r b (pre ++ [byte v])) (e : pre.length = n) : Long n (bytes b.val) ↔ n + 1 + v.val ≤ b.length := by
  rw [Long, byte_there h e, Rust.bytes_length]
  exact ⟨fun ⟨_, u, w⟩ => by cases u; exact w, fun w => ⟨_, rfl, w⟩⟩
theorem at_len (h : At r b pre) : pre.length ≤ b.length := h.2.1 ▸ h.le
theorem among_iff {i : Fin ℓ.n} {w : U16} (hn : ℓ.n ≤ 16) (h : pre ++ le16 w.val <+: bytes b.val) (e : pre.length = n) :
    Among i n (bytes b.val) ↔ ∃ S : Finset (Fin ℓ.n), IsSet w S ∧ S.card = ℓ.t ∧ i ∈ S := by
  obtain ⟨z, hz⟩ := h
  rw [Among, ← hz, List.append_assoc, List.drop_left' e]
  refine exists_congr fun S => ⟨fun ⟨u, v, y, hy⟩ => ⟨?_, u, v⟩, fun ⟨u, v, y⟩ => ⟨v, y, z, by rw [show w.val = setNo S from u]⟩⟩
  exact (Sess.le16_inj ((setNo_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) hn)) (by scalar_tac) (List.append_inj hy rfl).1).symm
theorem long_parts {y : Bytes} : Long (96 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K) y ↔ ∃ hd aud cms sum ctx msg, Parts ℓ y hd aud cms sum ctx msg := by
  generalize hm : 192 * bits ℓ.t * ℓ.K = m
  constructor
  · rintro ⟨c, e, l⟩
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    refine ⟨y.take 64, (y.drop 64).take 32, (y.drop 96).take (64 * ℓ.t), (y.drop (96 + 64 * ℓ.t)).take m,
      (y.drop (96 + 64 * ℓ.t + m + 1)).take c.val, y.drop (96 + 64 * ℓ.t + m + 1 + c.val), by simp; omega, by simp; omega, by simp; omega,
      by simp [hm]; omega, by simp, ?_⟩
    rw [← List.take_add, ← List.take_add, ← List.take_add, show ((y.drop (96 + 64 * ℓ.t + m + 1)).take c.val).length = c.val by simp; omega,
      show Fin.ofNat 256 c.val = y[96 + 64 * ℓ.t + m] from Fin.ext (by rw [e]; simp), List.append_assoc, List.cons_append,
      show y.drop (96 + 64 * ℓ.t + m + 1 + c.val) = (y.drop (96 + 64 * ℓ.t + m + 1)).drop c.val from List.drop_drop.symm,
      List.take_append_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
  · rintro ⟨hd, aud, cms, sum, ctx, msg, a0, a1, a2, a3, a4, rfl⟩
    refine ⟨.ofNat 256 ctx.length, ?_, by simp [Nat.mod_eq_of_lt a4]; omega⟩
    rw [List.append_assoc, Option.mem_def, List.getElem?_append_right (by simp; omega),
      show 96 + 64 * ℓ.t + m - (hd ++ aud ++ cms ++ sum).length = 0 by simp; omega]; rfl
theorem form_is (y : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq .Open y = ok (decide (.Open = y)) := form_eq _ _
theorem form_not (y : params.Form) (h : ¬ .Open = y) :
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm .Open y = ok true :=
  ne_of_eq (c := false) _ ((form_eq _ _).trans (congrArg ok (decide_eq_false h)))
theorem total_open {row : params.Row} (hr : IsRowOpen row ℓ) : content.total_len row ⦃ r => r.val = 1920 * ℓ.K ⦄ := by
  have := line_sizes ℓ hr.mem; have := hr.level.k; have := hr.attempts; have := big
  have e : row.bases.len.val = 0 := by simp [hr.bases]
  unfold content.total_len content.highs_len
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨f, hf⟩
  simp only [*] at *; omega
end
variable (h : Ready O x g a)
include h
theorem unowned {α : Type} {P : Prop} (p : P) {o : session.Owner} (f : ¬ owns o g a) (c : Prop) [Decidable c] (k : Result (Res α)) :
    (if c then ok (.Err .Refused) else session.Signer.owns x o >>= fun b => if b then k else ok (.Err .Refused) : Result (Res α)) ⦃ By P ⦄ :=
  spec_ite (fun _ => is_good p) fun _ => spec_bind (owns_spec h _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => is_good p

/-! ## The open form -/
theorem commit_foreign (c : open.OpenOffer) (hc : ¬ owns c.owner g a) (b fresh) :
    open.Signer.open_commit x c b fresh ⦃ By (b.length = 98 ∧ Among a.i 96 (bytes b.val)) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem
  unfold open.Signer.open_commit
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨_, rfl, h2⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => c (by simpa using u.1)) _ Sess.residual
  have am := among_iff (i := a.i) (n := 96) (by omega) h3.2.2 (by simp)
  rw [← h.keyed.row.t] at am
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun _ q =>
    spec_ite (fun d => ?_) fun d => is_bad fun u => d (q.2 (am.1 u.2)))
  simp only [array_ne, bind_tc_ok]
  exact unowned h ⟨by simpa using of_bytes e, am.2 (q.1 d)⟩ hc _ _
theorem read_by (c : open.OpenCommitted) (hc : ¬ owns c.owner g a) (b : Slice U8) :
    open.Signer.read_open_reveal x c b ⦃ By (Long (96 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K) (bytes b.val)) ⦄ :=
  read_parts h c b (fun n => .bad fun u => by obtain ⟨_, _, _, _, _, _, p⟩ := long_parts.1 u; exact n _ _ _ _ _ _ p)
    fun _ _ _ _ _ _ p => ⟨fun _ => .good (long_parts.2 ⟨_, _, _, _, _, _, p⟩), fun _ w => absurd w hc⟩
theorem reveal_foreign (q : open.OpenRequest) (hq : ¬ owns q.c.owner g a) (id s c m) : open.Signer.open_reveal x q id s c m ⦃ By True ⦄ := by
  unfold open.Signer.open_reveal
  exact spec_bind (under_spec h _ _) fun o ho => spec_ite (fun d => absurd (ho.1 d).2 hq) fun _ => is_good trivial
theorem pair_foreign (q : open.OpenRequest) (hq : ¬ owns q.c.owner g a) (id s c m other) :
    open.Signer.open_reveal_and_sign x q id s c m other ⦃ By (other.length = 4675) ⦄ := by
  have := big; have : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
  unfold open.Signer.open_reveal_and_sign
  step as ⟨i, hi⟩
  exact spec_ite (fun _ => is_bad (by scalar_tac)) fun _ => spec_bind (reveal_foreign h q hq id s c m) fun r hr =>
    by_on hr (iff_of_true trivial (by scalar_tac)) _ Sess.residual
theorem sign_by (w : open.OpenRevealed) (hw : ¬ owns w.c.owner g a) (b : Slice U8) :
    open.Signer.open_sign x w b ⦃ By (b.length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1)) ⦄ :=
  sign_parts h w b .bad fun _ _ _ e _ _ => ⟨fun _ => .good (by have := of_bytes e; simp at this ⊢; omega), fun _ u => absurd u hw⟩

/-! ## The masked form and its options -/
theorem other_offer (hX : Computes φ O) (fresh) : session.Signer.offer x fresh ⦃ z =>
    bytes z.2.val = first (O.shake256 (frame "rime/open-65/handle" [(seed fresh).bytes])) 64 ⦄ := by
  have := big
  unfold session.Signer.offer session.Signer.owner
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "handle" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_bind (public_frame hX a1 _) fun hd e => spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ?_
  rw [to_slice_val, ← seed_bytes] at e
  rw [hv, to_slice_val]; exact e
theorem listed_any (q : session.CommitRequest) (hq : q.bound = true → q.handles.val.length = 64 * ℓ.t) :
    session.Signer.listed x q ⦃ _ => True ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem
  unfold session.Signer.listed
  split_ifs with c
  swap; · simp
  step as ⟨i, hi⟩
  have := ones_le q.s.val (x.share.i.val - 1)
  have hp := h.party; have := a.i.isLt
  step as ⟨p, hp'⟩
  · unfold IsParty at hp; scalar_tac
  refine spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun b hb => ?_
  split_ifs with d
  swap; · simp
  obtain ⟨S, s1, s2, s3⟩ := hb.1 d
  have := rank_lt s3
  rw [s1, hp, Nat.add_sub_cancel, ones_rank] at hi
  have := hq c; have := h.keyed.row.t
  step*
theorem other_commit (o b fresh) : session.Signer.commit x o b fresh ⦃ By (b.length = 96 ∨ b.length = 98 + 64 * ℓ.t) ⦄ := by
  unfold session.Signer.commit
  refine spec_bind (read_commit_spec _ b) fun r hr => ?_
  rw [h.keyed.row.t] at hr
  have no (q : session.CommitRequest) (hq : q.bound = true → q.handles.val.length = 64 * ℓ.t) : session.Signer.fits x o q ⦃ r => r = false ⦄ := by
    unfold session.Signer.fits session.Signer.takes
    simp only [h.keyed.row.form, h.keyed.row.shaped, form_is, lift, bind_tc_ok, LawfulMonad.bind_assoc]
    exact spec_bind (same_spec _ _) fun _ _ => spec_bind (owns_spec h _) fun _ _ => spec_bind (listed_any h q hq) fun _ _ => by simp
  obtain ⟨q, rfl, q1, -, e⟩ | ⟨q, rfl, -, q2, e⟩ | ⟨rfl, n1, n2⟩ := hr
  · exact try_ok _ _ (spec_bind (no q (by simp [q1])) fun _ u => by
      rw [if_neg (by simp [u])]; exact is_good (.inl (by simpa using of_bytes e)))
  · exact try_ok _ _ (spec_bind (no q fun _ => q2) fun _ u => by rw [if_neg (by simp [u])]; exact is_good (.inr e.1))
  · exact halts_by (not_or.2 ⟨n1, n2⟩) _ Sess.residual
theorem other_read (c : session.Committed) (hc : ¬ owns c.owner g a) (b) : session.Signer.read_reveal x c b
    ⦃ By (Long (66 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K) (bytes b.val) ∧ Among a.i 64 (bytes b.val)) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have ht := h.keyed.row.t; have hK := h.keyed.row.attempts
  have bb : 192 * bits ℓ.t * ℓ.K ≤ 192 * 13 * 125 := Nat.mul_le_mul (by omega) (by omega)
  generalize hN : 66 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K = N
  have rd : session.read_pending x.g.row c b ⦃ r => (∃ hd q, r = .Ok (hd, q) ∧ q.c = c ∧ Long N (bytes b.val) ∧
      bytes hd.val ++ le16 q.signers.val <+: bytes b.val) ∨ (r = .Err .Malformed ∧ ¬ Long N (bytes b.val)) ⦄ := by
    unfold session.read_pending
    refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
    rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := u.slice; simp at c; scalar_tac⟩))
    refine try_ok _ _ (spec_bind (word_at h1) ?_)
    rintro ⟨_, r2⟩ (⟨s, rfl, h2⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := u.slice; simp at c; scalar_tac⟩))
    refine try_ok _ _ ?_
    simp only [lift, bind_tc_ok]
    step as ⟨n, hn⟩
    have hn' : n.val = 64 * ℓ.t := by scalar_tac
    refine spec_bind (take_at h2 n) ?_
    rintro ⟨_, r3⟩ (⟨cms, rfl, h3, l3⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := u.slice; simp at c; scalar_tac⟩))
    refine try_ok _ _ (spec_bind (part_len_open h.keyed.row) fun p hp => ?_)
    refine spec_bind (Usize.mul_spec (show p.val * x.g.row.attempts.val ≤ Usize.max by rw [hp, hK]; omega)) fun m hm => ?_
    rw [hp, hK] at hm
    refine spec_bind (take_at h3 m) ?_
    rintro ⟨_, r4⟩ (⟨sum, rfl, h4, l4⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := u.slice; simp at c; scalar_tac⟩))
    refine try_ok _ _ (spec_bind (byte_at h4) ?_)
    rintro ⟨_, r5⟩ (⟨len, rfl, h5⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := u.slice; simp at c; scalar_tac⟩))
    have lg := long_iff (n := N) h5 (by simp; omega)
    have hl : (core.convert.num.FromUsizeU8.from len).val = len.val := by scalar_tac
    refine try_ok _ _ (spec_bind (take_at h5 _) ?_)
    rintro ⟨_, r6⟩ (⟨ctx, rfl, h6, l6⟩ | ⟨rfl, c⟩)
    swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (.inr ⟨rfl, fun u => by have := lg.1 u; simp at c; scalar_tac⟩))
    refine try_ok _ _ (spec_bind (rest_at h6) ?_)
    rintro ⟨_, r7⟩ ⟨msg, rfl, -⟩
    exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, rfl, rfl, lg.2 (by have := at_len h6; simp at this; scalar_tac), by simpa using h2.2.2⟩))
  unfold session.Signer.read_reveal
  refine spec_bind rd ?_
  rintro _ (⟨hd, q, rfl, rfl, lg, pf⟩ | ⟨rfl, n⟩); swap; · exact halts_by (fun u => n u.1) _ Sess.residual
  have am := among_iff (i := a.i) (n := 64) (by omega) pf (by simp)
  rw [← h.keyed.row.t] at am
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun _ u =>
    spec_ite (fun d => ?_) fun d => is_bad fun v => d (u.2 (am.1 v.2)))
  refine spec_bind (Pₘ := fun r => r = false) ?_ fun _ e => by rw [if_neg (by simp [e])]; exact is_good ⟨lg, am.2 (u.1 d)⟩
  unfold session.Signer.names
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun _ _ => spec_bind (owns_spec h _) fun o ho => ?_
  obtain rfl : o = false := by by_contra z; exact hc (ho.1 (by simpa using z))
  step*
theorem other_pair (c b) : pair.Signer.read_pair x c b ⦃ By False ⦄ := by
  unfold pair.Signer.read_pair pair.serves
  rw [h.keyed.row.bound]
  refine spec_bind value_len_spec fun _ _ => ?_
  simp only [h.keyed.row.form, form_is, lift, bind_tc_ok]
  rw [if_pos (by simp)]; exact is_bad id
theorem other_reveal (q : session.Pending) (f : ¬ owns q.c.owner g a) (id s c m) : session.Signer.reveal x q id s c m ⦃ By True ⦄ := by
  unfold session.Signer.reveal
  exact spec_bind (under_spec h _ _) fun _ ho => spec_ite (fun d => absurd (ho.1 d).2 f) fun _ => is_good trivial
theorem other_early (q : session.Pending) (f : ¬ owns q.c.owner g a) (id s c m b) :
    pair.Signer.reveal_early x q id s c m b ⦃ By (ℓ.t = 2 ∧ b.length = 48) ⦄ := by
  have := h.keyed.row.t
  unfold pair.Signer.reveal_early session.Pending.impl.signers
  rw [h.keyed.row.bound]
  refine spec_bind value_len_spec fun _ _ => spec_ite (fun d => is_bad fun u => by simp at d; scalar_tac) fun d => ?_
  simp only [bind_tc_ok]
  exact spec_bind (place_spec _ _) fun _ _ => spec_bind (other_reveal h q f id s c m) fun r e =>
    by_on e (iff_of_true trivial (by simp at d; scalar_tac)) _ Sess.residual
theorem other_respond (c : session.Flagged) (f : ¬ owns c.owner g a) (b) : session.Signer.respond_to x c b
    ⦃ By (∃ (hd : Dig) (want : Fin ℓ.K → Bool), bytes b.val = hd.bytes ++ flagBytes want) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem
  unfold session.Signer.respond_to
  refine spec_bind (respond_read _ h.keyed.row.attempts (by omega) b) ?_
  rintro _ (⟨hd, w, want, rfl, hw, e⟩ | ⟨rfl, no⟩); swap; · exact halts_by (fun ⟨_, _, u⟩ => no _ _ u) _ Sess.residual
  refine try_ok _ _ (spec_bind (ones_count _ (by rw [deref_val]; exact hw) (by omega)) fun n _ => ?_)
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u _ => spec_bind (owns_spec h _) fun o ho => spec_ite (fun d => ?_) fun _ => is_good ⟨_, _, e⟩
  simp only [Bool.and_eq_true] at d
  exact absurd (ho.1 d.1.2) f

/-! ## The one-round forms and repair -/
theorem other_once (o b fresh) : once.Signer.commit_once x o b fresh ⦃ By (b.length = 98 ∧ Among a.i 96 (bytes b.val)) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem
  unfold once.Signer.commit_once
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨_, rfl, h2⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => c (by simpa using u.1)) _ Sess.residual
  have am := among_iff (i := a.i) (n := 96) (by omega) h3.2.2 (by simp)
  rw [← h.keyed.row.t] at am
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun _ q =>
    spec_ite (fun d => ?_) fun d => is_bad fun u => d (q.2 (am.1 u.2)))
  have p : b.length = 98 ∧ Among a.i 96 (bytes b.val) := ⟨by simpa using of_bytes e, am.2 (q.1 d)⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun _ _ => spec_ite (fun _ => ?_) fun _ => is_good p
  refine spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => ?_) fun _ => is_good p
  step as ⟨e, he⟩
  rw [if_pos (by simpa [h.keyed.row.bases] using he)]
  exact is_good p
theorem other_bind (c b) : once.Signer.bind x c b ⦃ By (b.length = 64 + 64 * ℓ.t + 1920 * ℓ.K) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.bind
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_open h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, l2⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (done_at h2) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by simp at c; scalar_tac) _ Sess.residual
  have p : b.length = 64 + 64 * ℓ.t + 1920 * ℓ.K := by have := of_bytes e; simp at this; scalar_tac
  refine try_ok _ _ (spec_bind (place_small _ _) fun pl hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok, h.keyed.row.form, form_not .Stamped nofun, if_true]
  exact spec_ite (fun _ => is_good p) fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => is_good p) fun _ => is_good p
theorem other_plain (c b) : once.Signer.ask_plain x c b ⦃ By (Long (96 + 64 * ℓ.t + 1920 * ℓ.K) (bytes b.val)) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem; have := h.keyed.row.t; have := big
  generalize hN : 96 + 64 * ℓ.t + 1920 * ℓ.K = N
  unfold once.Signer.ask_plain
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_open h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, l2⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (take_at h2 _) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3, l3⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨len, rfl, h4⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.slice; simp at c; scalar_tac) _ Sess.residual
  have lg := long_iff (n := N) h4 (by simp; scalar_tac)
  have hl : (core.convert.num.FromUsizeU8.from len).val = len.val := by scalar_tac
  refine try_ok _ _ (spec_bind (take_at h4 _) ?_)
  rintro ⟨_, r5⟩ (⟨_, rfl, h5, l5⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := lg.1 u; simp at c; scalar_tac) _ Sess.residual
  have p := lg.2 (by have := at_len h5; simp at this; scalar_tac)
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨_, rfl, -⟩
  refine try_ok _ _ (spec_bind (place_small _ _) fun pl hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok, h.keyed.row.form, form_not .Plain nofun, if_true]
  exact spec_ite (fun _ => is_good p) fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => is_good p) fun _ => is_good p
theorem other_ask (c : once.Bound) (f : ¬ owns c.x.owner g a) (b) : once.Signer.ask x c b
    ⦃ By (Long (66 + 48 * ℓ.t) (bytes b.val) ∧ ∀ y ∈ (bytes b.val)[66 + 48 * ℓ.t]?, y.val ≤ 189) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem; have := h.keyed.row.t; have := big
  generalize hN : 66 + 48 * ℓ.t = N
  unfold once.Signer.ask
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.1.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, l2⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.1.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.1.slice; simp at c; scalar_tac) _ Sess.residual
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨len, rfl, h4⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := u.1.slice; simp at c; scalar_tac) _ Sess.residual
  have lg := long_iff (n := N) h4 (by simp; scalar_tac)
  have at' := byte_there (n := N) h4 (by simp; scalar_tac)
  have hl : (core.convert.num.FromUsizeU8.from len).val = len.val := by scalar_tac
  refine try_ok _ _ (spec_bind (take_at h4 _) ?_)
  rintro ⟨_, r5⟩ (⟨_, rfl, h5, l5⟩ | ⟨rfl, c⟩); swap; · exact halts_by (fun u => by have := lg.1 u.1; simp at c; scalar_tac) _ Sess.residual
  have p := lg.2 (by have := at_len h5; simp at this; scalar_tac)
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨_, rfl, -⟩
  have bv : (byte len).val = len.val := rfl
  refine try_ok _ _ (spec_bind (show content.CONTEXT ⦃ z => z.val = 189 ⦄ by unfold content.CONTEXT content.STAMP; step*) fun _ _ =>
    spec_ite (fun _ => is_bad fun u => by have := u.2 _ at'; scalar_tac) fun _ => ?_)
  simp only [array_ne, bind_tc_ok]
  exact unowned h ⟨p, fun y hy => by rw [at'] at hy; cases hy; scalar_tac⟩ f _ _
theorem other_sign_once (q : once.Asked) (f : ¬ owns q.b.x.owner g a) (id s c m) : once.Signer.sign_once x q id s c m ⦃ By True ⦄ := by
  unfold once.Signer.sign_once
  exact spec_bind (under_spec h _ _) fun _ ho => spec_ite (fun d => absurd (ho.1 d).2 f) fun _ => is_good trivial
theorem other_parcel (gid j ek) : repair.Signer.repair_parcel x gid j ek ⦃ By True ⦄ := by
  have e : repair.repairable x.g j = ok (.Err .Refused) := by unfold repair.repairable params.Suite.seeded; rw [h.keyed.row.suite]; simp
  unfold repair.Signer.repair_parcel
  simp only [e, bind_tc_ok]
  exact try_err _ _ (by simp only [Sess.residual]; exact is_good trivial)
theorem other_signs (c b) : session.Signer.sign x c b ⦃ By True ⦄ ∧ session.Signer.flag x c b ⦃ By True ⦄ ∧
    wanted.Signer.sign_wanted x c b ⦃ By True ⦄ := by
  unfold session.Signer.sign session.Signer.flag wanted.Signer.sign_wanted
  simp only [h.keyed.row.form, h.keyed.row.shaped, h.keyed.row.wanted, form_not .Masked nofun, form_not .Flags nofun, bind_tc_ok]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (by simp)]; exact is_good trivial
  · rw [if_pos (by simp)]; exact is_good trivial
  · step as ⟨_, _⟩
    rw [if_pos (by simp)]; exact is_good trivial
end Rime.Tie.OpenTie
