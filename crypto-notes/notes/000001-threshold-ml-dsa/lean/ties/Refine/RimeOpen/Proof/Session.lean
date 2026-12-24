import Refine.RimeOpen.Proof.Forms
/-! # open.rs: the order for two signers, and all claims on a signer -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
omit X in
theorem sig_len : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
omit X in
theorem fix_take {n : ℕ} {y : Bytes} (h : n ≤ y.length) : B.bytes (fix n y) = y.take n :=
  List.ext_getElem (by simp; omega) fun i h1 _ => by
    have : i < n := by simpa using h1
    simp [B.bytes, fix, List.getElem?_eq_getElem (show i < y.length by omega)]
theorem pair_parts (h : Ready O x g a) (c : open.OpenCommitted) (b : Slice U8) {P : Res (open.OpenRequest × alloc.vec.Vec U8) → Prop}
    {Q : Bytes → Res open.OpenRequest → Prop} (bad : ℓ.t ≠ 2 ∨ b.length < 4675 → P (.Err .Malformed))
    (read : ∀ s, open.Signer.read_open_reveal x c s ⦃ Q (bytes s.val) ⦄)
    (good : ¬ (ℓ.t ≠ 2 ∨ b.length < 4675) → ∀ r, Q ((bytes b.val).take (b.length - 4675)) r → match r with
      | .Err e => P (.Err e) | .Ok q => ∀ v : alloc.vec.Vec U8, bytes v.val = (bytes b.val).drop (b.length - 4675) → P (.Ok (q, v))) :
    open.Signer.read_open_pair x c b ⦃ P ⦄ := by
  have := big; have := sig_len; have ht := h.keyed.row.t
  unfold open.Signer.read_open_pair
  step as ⟨i, hi⟩
  refine spec_ite (fun d => (spec_ok _).2 (bad (.inr (by scalar_tac)))) fun d => spec_ite (fun e => (spec_ok _).2 (bad (.inl (by scalar_tac)))) fun e => ?_
  have n : ¬ (ℓ.t ≠ 2 ∨ b.length < 4675) := by scalar_tac
  step as ⟨j, hj⟩
  step as ⟨m, hm⟩
  have em : m.val = b.length - 4675 := by scalar_tac
  step as ⟨s, hs', _⟩
  refine spec_bind (read s) fun r hr => ?_
  have := good n r (by rw [← em, ← bytes_take]; simpa [hs', List.slice] using hr)
  cases r with
  | Err e => exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 this)
  | Ok q =>
    refine try_ok _ _ ?_
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ b (by scalar_tac)) fun s1 ⟨h1, _⟩ => ?_
    exact spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 (this v (by rw [hv, h1, bytes_drop, em]))
omit X in
theorem OnAsk.map {α β : Type} {k b} {r : Res α} {r' : Res β} {P : α → _ → Prop} {P' : β → _ → Prop} (h : OnAsk O g a k b r P)
    (e : ∀ w, Refuses r w → Refuses r' w) (o : ∀ y, Gives r (P · y) → Gives r' (P' · y)) : OnAsk O g a k b r' P' :=
  ⟨fun n => e _ (h.1 n), fun u pick cms padded ctx M i => by
    have := h.2 u pick cms padded ctx M i
    split_ifs at this ⊢
    exacts [e _ this, e _ this, o _ this]⟩
omit X in
/-- The two members of a set of two, by the rank of one of them. -/
theorem two_members {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2) {i : Fin n} (hi : i ∈ S) : ∃ j, j ≠ i ∧ listOf (S.erase i) = [j] ∧
    listOf S = if rank S i = 0 then [i, j] else [j, i] := by
  obtain ⟨j, ej⟩ := List.length_eq_one_iff.1 (show (listOf (S.erase i)).length = 1 by rw [listOf_length, Finset.card_erase_of_mem hi, hS])
  have mj : j ∈ S.erase i := (mem_listOf _ _).1 (by rw [ej]; simp)
  obtain ⟨u, v, e⟩ := List.length_eq_two.1 ((listOf_length S).trans hS)
  have g := listOf_rank hi; have l := rank_lt hi; have nd := listOf_nodup S
  have m : j ∈ listOf S := (mem_listOf _ _).2 (Finset.mem_of_mem_erase mj)
  have ne := Finset.ne_of_mem_erase mj
  refine ⟨j, ne, ej, ?_⟩
  rw [e] at g m nd ⊢
  split_ifs with z
  · rw [z] at g; obtain rfl : u = i := by simpa using g
    simp at m; simp [m.resolve_left ne]
  · rw [show rank S i = 1 by omega] at g; obtain rfl : v = i := by simpa using g
    simp at m; simp [m.resolve_right ne]
theorem pair_spec (hX : Computes φ O) (h : Ready O x g a) (q : open.OpenRequest) {k u pick cms padded ctx M}
    (hq : IsRequest O g a q k (.reveal u pick cms padded ctx M)) (id : Array U8 64#usize) (s : U16) (c m other : Slice U8) :
    open.Signer.open_reveal_and_sign x q id s c m other ⦃ r => if other.length ≠ 4675 then Refuses r .malformed else
      if ¬ (dig id = g.gid ∧ s.val = setNo k.S.1 ∧ bytes c.val = ctx ∧ bytes m.val = M) then Refuses r .refused else
      let y := step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)
      y.1.elim (Refuses r .nobody) fun rep => if ℓ.t ≠ 2 then Refuses r .malformed else
        let sd (j : Fin ℓ.n) : Seed := if j = a.i then rep.1 else fixed 48 other.val
        let sig (_ : Fin ℓ.n) : B 4627 := fixed 4627 (other.val.drop 48)
        ∃ cn, y.2.1.other = some (k, some cn) ∧ Matches r (step O g a () (.sign u sd sig) y.2.1).1 (signBlame O g a k.S cn sd sig)
          fun z rep' => bytes z.val = revealBytes rep ++ signBytes rep' ⦄ := by
  have := big; have := sig_len; have := line_sizes ℓ h.keyed.row.mem
  obtain rfl : u = k.u := hq.2.1
  unfold open.Signer.open_reveal_and_sign
  step as ⟨i, hi⟩
  refine spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, rfl⟩)) fun d => ?_
  have lo : other.val.length = 4675 := by scalar_tac
  simp only [if_neg (not_not.2 (show other.length = 4675 from lo))]
  refine spec_bind (reveal_spec hX h q hq id s c m) fun r hr => ?_
  split_ifs at hr with ap
  swap
  · subst hr; exact try_err _ _ (by simp only [Sess.residual, if_pos ap]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  simp only [if_neg (not_not.2 ap)]
  generalize step O g a () (.reveal k.u pick cms padded ctx M) (ofToken k none) = y at hr ⊢
  obtain ⟨_ | rep, lk, nt⟩ := y
  · obtain rfl : r = .Err .Nobody := hr
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  obtain ⟨rfl, four, ⟨r1, value⟩, rfl, ev, hr⟩ := hr
  dsimp only at ev hr
  have lv := of_bytes ev
  rw [revealBytes, List.length_append, List.length_append, show (rep.2.1.flatMap B.bytes).length = 48 * rep.2.1.length from row_length rep.2.1 fun z => z, four, length_B, length_B] at lv
  refine try_ok _ _ (spec_bind (wiped_spec _ _) fun value' e' => ?_)
  rw [e']
  step as ⟨mine, m1, _⟩
  step as ⟨theirs, t1, _⟩
  have em : bytes mine.val = rep.1.bytes := by
    rw [m1, List.slice, bytes_take, bytes_drop, ev, revealBytes, List.append_assoc]; exact List.take_left' (length_B _)
  have et : bytes theirs.val = B.bytes (fixed 48 other.val) := by
    rw [t1, List.slice, List.drop_zero, ← bytes_fixed (n := 48) _ (by simp [lo])]
    exact congrArg B.bytes (funext fun i => by simp [Rust.fixed, fix, bytes_take, List.getElem?_take_of_lt i.isLt])
  refine spec_bind (place_model hr.c'.set h.party) fun p hp => ?_
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = if rank k.S.1 a.i = 0 then rep.1.bytes ++ B.bytes (fixed 48 other.val)
    else B.bytes (fixed 48 other.val) ++ rep.1.bytes) (spec_ite (fun z => ?_) fun z => ?_) fun sds es => ?_
  · exact spec_mono (pack_join_spec _ _ (by scalar_tac)) fun v hv => by rw [hv, bytes_append, em, et, if_pos (by scalar_tac)]
  · exact spec_mono (pack_join_spec _ _ (by scalar_tac)) fun v hv => by rw [hv, bytes_append, em, et, if_neg (by scalar_tac)]
  have ls : sds.val.length = 96 := by have := of_bytes es; split_ifs at this <;> simpa using this
  refine spec_bind (wiped_spec _ _) fun sds' e' => ?_
  rw [e']
  simp only [lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp [ls]; omega)) fun v hv => spec_bind (wiped_spec _ _) fun v' e' => ?_
  rw [e']
  step as ⟨s3, h3, _⟩
  refine spec_bind (pack_join_spec _ _ (by simp [hv, h3, ls]; omega)) fun req hreq => spec_bind (wiped_spec _ _) fun req' e' => ?_
  rw [e']
  by_cases two : ℓ.t = 2
  swap
  · refine spec_bind (sign_short h r1 _ (by simp [hreq, hv, h3, ls, lo]; omega)) fun z hz => ?_
    subst hz
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (by rw [Option.elim_some, if_pos two]; exact ⟨_, rfl, rfl⟩))
  obtain ⟨j, ne, e1, e2⟩ := two_members (k.S.2.trans two) hr.c'.mem
  refine spec_bind (sign_spec hX h hr _ (u := k.u) (sd := fun j => if j = a.i then rep.1 else fixed 48 other.val)
    (sig := fun _ => fixed 4627 (other.val.drop 48)) ?_) fun z hz => ?_
  · rw [deref_val, hreq, deref_val, hv, bytes_append, bytes_append, to_slice_val, deref_val, es, ← dig_bytes, hr.c'.hd, signRequestBytes, e1, e2, h3,
      List.flatMap_singleton, bytes_fixed (n := 4627) _ (by simp [lo])]
    split_ifs <;> simp only [List.flatMap_cons, List.flatMap_nil, if_neg ne, if_true, List.append_nil]
  rw [if_neg (not_not.2 rfl)] at hz
  simp only [Option.elim_some, if_neg (not_not.2 two)]
  generalize (step O g a () (.sign k.u _ _) _).1 = o at hz ⊢
  rcases o with _ | rep'
  · obtain ⟨e, rfl, he⟩ := hz
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 ⟨_, rfl, e, rfl, he⟩)
  obtain ⟨w, rfl, w1, w2⟩ := hz
  refine try_ok _ _ (spec_bind (pack_join_spec _ _ (by simp; omega)) fun out ho => (spec_ok _).2 ⟨_, rfl, _, rfl, ?_⟩)
  show bytes out.val = _
  rw [ho, bytes_append, deref_val, deref_val, ev, w1]

variable (O) in
/-- The relations on states. -/
def linksOf : Links φ κ := ⟨IsOffer O, IsCommitted O, IsRequest O, IsRevealed O⟩
theorem signs (hX : Computes φ O) (h : Ready O x g a) (R : Links φ κ) (h1 : R.offer = IsOffer O) (h2 : R.committed = IsCommitted O)
    (h3 : R.request = IsRequest O) (h4 : R.revealed = IsRevealed O) : Signs O R x g a where
  offer fresh := spec_mono (offer_spec hX h fresh) fun r hr => by
    rw [step_offer, h1]; exact ⟨_, rfl, _, rfl, hr⟩
  commit c o b fresh ho := spec_mono (commit_spec hX h c (h1 ▸ ho) b fresh) fun r hr => ⟨hr.1, fun u salt S e => by
    have := hr.2 u salt S e
    by_cases i : a.i ∉ S.1
    · rw [if_pos i] at this ⊢; exact this
    by_cases j : u ≠ o.2
    · rw [if_neg i, if_pos j] at this ⊢; exact this
    rw [if_neg i, if_neg j] at this ⊢
    obtain ⟨f, u'⟩ := o
    obtain rfl : u = u' := not_not.1 j
    have s := step_commit O g a f (seed fresh) u salt S (not_not.1 i)
    dsimp only at s this ⊢
    split_ifs at s this
    · rw [s.1, s.2, h1, h2]
      obtain ⟨z, rfl, z1, z2, z3⟩ := this
      exact ⟨z, rfl, z1, ⟨_, rfl, z2⟩, _, rfl, z3⟩
    · rw [s]; exact this⟩
  read c k b hc := h3 ▸ read_open_spec h c (h2 ▸ hc) b
  asks q k u pick cms padded ctx M hq := by
    rw [h3] at hq
    obtain ⟨cm, -, st, -, -, -, rfl, rfl, -⟩ := hq
    unfold open.OpenRequest.impl.signers open.OpenRequest.context open.OpenRequest.message
    exact ⟨(spec_ok _).2 (st ▸ cm.set), (spec_ok _).2 (by rw [deref_val]), (spec_ok _).2 (by rw [deref_val])⟩
  reveal q k u pick cms padded ctx M id s c m hq := spec_mono (reveal_spec hX h q (h3 ▸ hq) id s c m) fun r hr => by
    split_ifs at hr ⊢
    swap; · exact ⟨_, hr, rfl⟩
    dsimp only at hr ⊢
    generalize step O g a () _ _ = y at hr ⊢
    obtain ⟨_ | rep, lk, nt⟩ := y
    · exact ⟨_, hr, rfl⟩
    · obtain ⟨rfl, -, z, rfl, z1, z2⟩ := hr
      exact ⟨z, rfl, z1, _, rfl, h4 ▸ z2⟩
  sign w k cn b hw := by
    rw [h4] at hw
    have l1 : (listOf k.S.1).length = ℓ.t := by rw [listOf_length, k.S.2]
    have l2 : (listOf (k.S.1.erase a.i)).length = ℓ.t - 1 := by rw [listOf_length, Finset.card_erase_of_mem hw.c'.mem, k.S.2]
    by_cases n : b.length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1)
    swap
    · refine spec_mono (sign_short h w b n) fun r hr => ⟨fun _ => ⟨_, hr, rfl⟩, fun u sd sig e => absurd ?_ n⟩
      have := of_bytes e
      rwa [signRequestBytes, List.length_append, List.length_append, row_length, row_length, l1, l2, length_B] at this
    have lb : (bytes b.val).length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) := by rw [Rust.bytes_length]; exact n
    obtain ⟨r, er, -⟩ := spec_imp_exists (sign_spec hX h hw b (u := fix 64 (bytes b.val))
      (sd := fun j => fix 48 ((((bytes b.val).drop 64).take (48 * ℓ.t)).drop (48 * (listOf k.S.1).idxOf j)))
      (sig := fun j => fix 4627 (((bytes b.val).drop (64 + 48 * ℓ.t)).drop (4627 * (listOf (k.S.1.erase a.i)).idxOf j))) (by
        rw [signRequestBytes, row_of _ (listOf_nodup _) _ (by rw [l1, List.length_take, List.length_drop]; omega),
          row_of _ (listOf_nodup _) _ (by rw [l2, List.length_drop]; omega), fix_take (by omega), ← List.take_add, List.take_append_drop]))
    rw [er]
    exact (spec_ok _).2 ⟨fun c => absurd n c, fun u sd sig e => by
      have := (spec_ok _).1 (er ▸ sign_spec hX h hw b e)
      by_cases d : u ≠ k.u
      · rw [if_pos d] at this ⊢; exact this
      rw [if_neg d] at this ⊢
      generalize (step O g a () _ _).1 = o at this ⊢
      rcases o with _ | rep
      · exact this
      · obtain ⟨z, rfl, z1, -⟩ := this
        exact ⟨z, rfl, z1⟩⟩
  readPair c k b hc := pair_parts h c b (Q := fun y r => OnAsk O g a k y r (IsRequest O g a · k)) (fun n => by rw [if_pos n]; exact ⟨_, rfl, rfl⟩)
    (read_open_spec h c (h2 ▸ hc)) fun n r hr => by
      cases r with
      | Err e => dsimp only; rw [if_neg n]; exact hr.map (fun w ⟨_, u, v⟩ => ⟨_, by cases u; rfl, v⟩) fun _ ⟨_, u, _⟩ => by cases u
      | Ok q =>
        intro v hv
        rw [if_neg n, h3]
        exact hr.map (fun w ⟨_, u, _⟩ => by cases u) fun _ ⟨_, u, w⟩ => ⟨_, rfl, by cases u; exact w, hv⟩
  signPair q k u pick cms padded ctx M id s c m other hq := pair_spec hX h q (h3 ▸ hq) id s c m other
  foreign := ⟨fun c b fresh hc => commit_foreign h c hc b fresh, fun c b hc => ⟨read_by h c hc b,
      pair_parts h c b (Q := fun y => By (Long (96 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K) y)) (fun n => .bad fun u => by omega)
        (read_by h c hc) fun n r hr => by
          obtain ⟨e, rfl, w⟩ := hr
          exact By.iff ⟨e, rfl, w⟩ ⟨fun u => ⟨by omega, by omega, u⟩, fun u => u.2.2⟩⟩,
    fun q id s c m other hq => ⟨reveal_foreign h q hq id s c m, pair_foreign h q hq id s c m other⟩, fun w b hw => sign_by h w hw b⟩
  forms := ⟨fun fresh => spec_mono (other_offer h hX fresh) fun _ e => e, fun o b fresh => ⟨other_commit h o b fresh, other_once h o b fresh⟩,
    fun c b => ⟨other_pair h c b, fun f => other_read h c f b⟩, fun q id s c m b f => ⟨other_reveal h q f id s c m,
      by unfold pair.Signer.reveal_and_sign; exact spec_bind (other_early h q f id s c m b) fun _ e => by_on e Iff.rfl _ Sess.residual,
      by unfold pair.Signer.reveal_and_flag; exact spec_bind (other_early h q f id s c m b) fun _ e => by_on e Iff.rfl _ Sess.residual⟩,
    other_signs h, fun c b f => other_respond h c f b, fun c b => ⟨other_bind h c b, other_plain h c b⟩, fun c b f => other_ask h c f b,
    fun q id s c m f => other_sign_once h q f id s c m, fun o b fresh => by
      unfold stuck.Signer.hedged; simp only [h.keyed.row.form, form_is, decide_true, bind_tc_ok, if_true]; exact is_good trivial, other_parcel h⟩
end Rime.Tie.OpenTie
