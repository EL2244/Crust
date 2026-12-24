import Refine.RimeStamped.Proof.SessionDraws
import Refine.RimeStamped.Proof.SessionForms
import Refine.RimeStamped.Statement.Calls
/-! # once.rs: Offer, Commit, Bind and the tests before the approval -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess
theorem offer_spec (hX : Computes φ O) (h : Ready O x g a) (fresh : Array U8 48#usize) : session.Signer.offer x fresh
    ⦃ z => bytes z.2.val = (hs O (.handle (seed fresh))).bytes ∧ IsOffer g a z.1 (hs O (.handle (seed fresh))) ⦄ := by
  have := big
  unfold session.Signer.offer session.Signer.owner
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "handle" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_bind (public_frame hX a1 _) fun hd e => spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ?_
  rw [to_slice_val, ← seed_bytes] at e
  exact ⟨by rw [hv, to_slice_val]; exact e, ⟨h.keyed.gid, h.party⟩, dig_of e⟩
theorem token_spec (hX : Computes φ O) (h : Ready O x g a) (hd : Array U8 64#usize) (salt : Array U8 32#usize) (s : U16) {S : SignerSet (G φ κ)}
    (hs' : IsSet s S.1) : once.Signer.token x hd salt s ⦃ r => dig r = tauAt O g a (dig hd) (key salt) S ⦄ := by
  have := big
  unfold once.Signer.token
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "token" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 ⊢; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at l1 l3 ⊢; omega)) fun f ⟨a4, l4⟩ => ?_
  refine spec_bind (word_frame a4 _ (by simp at l1 l3 l4; omega)) fun f ⟨a5, _⟩ => ?_
  refine spec_mono (public_frame hX a5 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, to_slice_val, ← dig_bytes, ← dig_bytes, ← key_bytes, h.keyed.gid, h.party, show s.val = setNo S.1 from hs']
  rfl
attribute [local irreducible] drawAt shown totalBytes tauAt AreColumns AreSums AreCores in
set_option maxRecDepth 20000 in
theorem commit_spec (hX : Computes φ O) (h : Ready O x g a) (o : session.Offer) {hd : Dig} (ho : IsOffer g a o hd) (b : Slice U8)
    (fresh : Array U8 48#usize) : once.Signer.commit_once x o b fresh ⦃ r =>
    ((∀ u salt (S : SignerSet (G φ κ)), a.i ∈ S.1 → bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
    ∀ u salt (S : SignerSet (G φ κ)), a.i ∈ S.1 → bytes b.val = commitRequestBytes u salt S → if u ≠ hd then Refuses r .refused else
      let y := step O g a (seed fresh) (.commit u salt S) ⟨some hd, none⟩
      Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧ IsOffer g a z.2.1 rep.2.2 ∧
        ∃ k, y.2.1.other = some (k, none) ∧ IsDrawn g a z.1 k ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have hK := h.keyed.row.attempts; have hm := bases_length h.keyed.row
  have h7 := h.keyed.row.level.l'
  have bad {r : Res (once.Drawn × session.Offer × alloc.vec.Vec U8)} (e : r = .Err .Malformed) (n : b.length ≠ 98) {P : Dig → Key → SignerSet (G φ κ) → Prop}
      {Q : Prop} : (Q → Refuses r .malformed) ∧ ∀ u salt (S : SignerSet (G φ κ)), a.i ∈ S.1 → bytes b.val = commitRequestBytes u salt S → P u salt S :=
    ⟨fun _ => ⟨_, e, rfl⟩, fun u salt S _ e => absurd (by have := of_bytes e; simpa [commitRequestBytes] using this) n⟩
  unfold once.Signer.commit_once
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨u, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨salt, rfl, h2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨s, rfl, h3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simpa using c)))
  have split (u' salt') (S : SignerSet (G φ κ)) (e' : bytes b.val = commitRequestBytes u' salt' S) :
      dig u = u' ∧ key salt = salt' ∧ IsSet s S.1 := by
    obtain ⟨e1, e2⟩ := List.append_inj (e.symm.trans e') (by simp)
    obtain ⟨e3, e4⟩ := List.append_inj e1 (by simp)
    exact ⟨dig_of (by simpa using e3), inj_B.1 ((key_bytes _).trans e4),
      le16_inj (by scalar_tac) ((setNo_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by show ρ.n ≤ 16; omega))) e2⟩
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun _ q => spec_ite (fun d => ?_) fun d =>
    (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun u' salt' S m e' => absurd (q.2 ⟨S.1, (split _ _ _ e').2.2, S.2.trans h.keyed.row.t.symm, m⟩) d⟩)
  obtain ⟨S₀, s1, s2, s3⟩ := q.1 d
  let S : SignerSet (G φ κ) := ⟨S₀, s2.trans h.keyed.row.t⟩
  have eb : bytes b.val = commitRequestBytes (dig u) (key salt) S := by
    rw [e, commitRequestBytes, dig_bytes, key_bytes, show s.val = setNo S₀ from s1]; simp; rfl
  refine spec_mono (P₀ := fun r => if dig u ≠ hd then Refuses r .refused else
      let y := step O g a (seed fresh) (.commit (dig u) (key salt) S) ⟨some hd, none⟩
      Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧ IsOffer g a z.2.1 rep.2.2 ∧
        ∃ k, y.2.1.other = some (k, none) ∧ IsDrawn g a z.1 k) ?_ fun r hr => ⟨fun n => absurd eb (n _ _ S s3), fun u' salt' S' _ e' => ?_⟩
  · simp only [lift, bind_tc_ok]
    refine spec_bind (same_spec _ _) fun c hc => spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_
    swap; · rw [if_pos fun w => d (by rw [hc, to_slice_val, to_slice_val, decide_eq_true_eq, dig_inj, w, ho.2])]; exact ⟨_, rfl, rfl⟩
    obtain rfl : dig u = hd := by rw [hc, to_slice_val, to_slice_val, decide_eq_true_eq, dig_inj] at d; exact d.trans ho.2
    simp only [if_neg (not_not.2 rfl), step_commit O g a _ _ _ S s3]
    refine spec_bind (owns_spec h _) fun c hc => ?_
    rw [if_pos (hc.2 ho.1)]
    step as ⟨em, he⟩
    rw [if_neg (by rw [he]; intro w; have := hm.symm.trans (show x.g.row.bases.val.length = 0 by simpa using w); omega), h.keyed.row.bound,
      if_neg Bool.false_ne_true]
    refine spec_bind (token_spec hX h u salt s (S := S) s1) fun tk e0 => ?_
    step as ⟨n1, _⟩
    refine spec_bind (wiped_spec _ _) fun sums e1 => ?_
    step as ⟨n2, _⟩
    refine spec_bind (wiped_spec _ _) fun cols e2 => ?_
    refine spec_bind (hX.f _ _ _ _ tk (by simp) (by simp)) fun w hw => ?_
    have lw : w.val.length = 1 := by simpa using congrArg List.length hw
    step as ⟨blk, hb⟩
    have ek : fixed 136 blk.val = φ.F a.rootKey 4 3 (dig tk) := by
      have := congrArg (·[0]?) hw
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < w.val.length by omega), Option.map_some] at this
      rw [hb, ← h.root, ← show frame.TAG.val = 4 by unfold frame.TAG; rfl]
      simpa using this
    refine spec_bind (cut_spec _ _ _ (by simp)) fun sd hsd => ?_
    have es : seed sd = Prf.use φ.F a.rootKey (.seed (tauAt O g a (dig u) (key salt) S)) := by
      rw [seed, block_cut ek (by simp) (by simpa using hsd), e0]; rfl
    simp only [Array.to_slice_mut]
    refine spec_bind (full_spec sd) fun s4 e4 => ?_
    refine spec_bind (opened_spec hX h.keyed _ h.party s4 (s := seed sd) (by rw [e4, seed_bytes])) fun op eo => ?_
    step as ⟨s5, d1, d2⟩
    step as ⟨s6, e6⟩
    generalize hcm : Array.from_slice _ s6 = cm
    have ec : dig cm = (hs O (.commit g.gid a.i (seed sd))).1 := dig_of (by
      rw [← hcm, e6, Array.from_slice_val _ _ (by scalar_tac), d1, List.slice, bytes_take, bytes_drop, to_slice_val, eo]; simp)
    refine spec_bind (total_at h.keyed.row) fun n3 _ => ?_
    step as ⟨n4, _⟩
    refine spec_bind (wiped_spec _ _) fun out e7 => spec_bind (extend_spec _ _ (by simp [e7]; omega)) fun out1 e8 => ?_
    have e8' : out1.val = cm.val := by rw [e8, e7]; simp
    refine spec_bind (put_draws_spec hX h _ rfl (by rw [e1]; rfl) (by rw [e2]; rfl) out1 (by simp [e8'])) ?_
    rintro ⟨good, t, o2⟩ ⟨p1, p2, c, sm, cl, rfl, p3, p4, p5⟩
    dsimp only at p1 p2 p3 p4 p5 ⊢
    rw [e0] at p1 p2 p3 p4 p5
    refine spec_bind (ct.open_spec _ _) fun good' e' => ?_
    subst e'
    refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_
    swap; · rw [Body.of, if_neg fun w => d (p1.2 w)]; exact ⟨_, rfl, rfl⟩
    refine spec_bind (offer_spec hX h fresh) ?_
    rintro ⟨next, hd'⟩ ⟨o1, o2'⟩
    dsimp only at o1 o2' ⊢
    have l1 := of_bytes p2; have l2 := of_bytes o1
    rw [List.length_append, totalBytes_length h.keyed.row.mem] at l1
    refine spec_bind (pack_join_spec _ _ (by simp [e8'] at l1 l2 ⊢; omega)) fun z ez => (spec_ok _).2 ?_
    rw [Body.of, if_pos (p1.1 d)]
    rw [es] at ec
    refine ⟨_, rfl, ?_, o2', _, rfl, ⟨ho.1, rfl, e0, s1, s3, p3, p4, p5⟩, es, ec⟩
    rw [ez, bytes_append, deref_val, deref_val, p2, o1, e8', ← dig_bytes cm, ec, commitBytes]; rfl
  · obtain ⟨rfl, rfl, w⟩ := split _ _ _ e'
    obtain rfl : S' = S := Subtype.ext (setNo_injective (w.symm.trans s1))
    exact hr
omit X in
/-- The digest of the party in the list. -/
theorem listed_slot {S : SignerSet (G φ κ)} (c : Stamped.Batch ρ) {j : Fin ρ.n} (hj : j ∈ S.1) :
    ((listedBytes S c).drop (64 * rank S.1 j)).take 64 = (c.cms j).bytes := by
  have lt := rank_lt hj
  have := row_slot (listOf S.1) c.cms (listOf_rank hj)
  rw [listedBytes, members_eq, List.drop_append_of_le_length (by rw [row_length, listOf_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, row_length, listOf_length]; omega), this]
theorem bind_spec (h : Ready O x g a) (w : once.Drawn) {k} (hw : IsDrawn g a w k) (b : Slice U8) : once.Signer.bind x w b ⦃ r =>
    ((∀ (u : Dig) c, bytes b.val ≠ u.bytes ++ listedBytes k.S c) → Refuses r .malformed) ∧
    ∀ (u : Dig) c, bytes b.val = u.bytes ++ listedBytes k.S c → if u ≠ k.u then Refuses r .refused else
      Matches r (step O g a () (.bind u c.cms c.total) ⟨none, some (k, none)⟩).1 .coordinator
        fun z rep => bytes z.2.val = rep.bytes ∧ IsBound g a z.1 k c ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have ht := h.keyed.row.t
  have len (c : Stamped.Batch ρ) : (listedBytes k.S c).length = 64 * ρ.t + (2560 * ρ.K + 4608 * ρ.m) := by
    rw [listedBytes, List.length_append, members_eq, row_length, listOf_length, k.S.2, totalBytes_length h.keyed.row.mem]
  have bad {r : Res (once.Bound × alloc.vec.Vec U8)} (e : r = .Err .Malformed) (n : b.length ≠ 64 + (64 * ρ.t + (2560 * ρ.K + 4608 * ρ.m)))
      {P : Dig → Stamped.Batch ρ → Prop} {Q : Prop} :
      (Q → Refuses r .malformed) ∧ ∀ (u : Dig) c, bytes b.val = u.bytes ++ listedBytes k.S c → P u c :=
    ⟨fun _ => ⟨_, e, rfl⟩, fun u c e => absurd (by have := of_bytes e; simpa [len] using this) n⟩
  unfold once.Signer.bind
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨u, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_at h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  have hj' : j.val = 64 * ρ.t + (2560 * ρ.K + 4608 * ρ.m) := by scalar_tac
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨l, rfl, h2, l2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  refine try_ok _ _ (spec_bind (done_at h2) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl (by simp at c; scalar_tac)))
  have some : ¬ ∀ (u : Dig) c, bytes b.val ≠ u.bytes ++ listedBytes k.S c := fun n => by
    obtain ⟨tot, et⟩ := totalBytes_of h.keyed.row.mem ((bytes l.val).drop (64 * ρ.t)) (by simp; omega)
    refine n (dig u) ⟨fun j => fix 64 (((bytes l.val).take (64 * ρ.t)).drop (64 * (listOf k.S.1).idxOf j)), tot⟩ ?_
    rw [e, listedBytes, members_eq, row_of _ (listOf_nodup _) _ (by rw [listOf_length, k.S.2]; simp; omega), et, List.take_append_drop, dig_bytes]
    simp
  have split (u' : Dig) (c) (e' : bytes b.val = u'.bytes ++ listedBytes k.S c) : dig u = u' ∧ bytes l.val = listedBytes k.S c := by
    obtain ⟨e1, e2⟩ := List.append_inj (e.symm.trans e') (by simp)
    exact ⟨dig_of (by simpa using e1), e2⟩
  have lt := rank_lt hw.1.mem
  rw [k.S.2] at lt
  refine try_ok _ _ (spec_bind (place_model hw.1.set h.party) fun p hp => ?_)
  step as ⟨at', hat⟩
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun d => (spec_ok _).2 ⟨fun n => absurd n some, fun u' c e' => ?_⟩) fun d => ?_
  · rw [if_pos fun w => (by simpa using d : u ≠ _) (Aeneas.Std.Array.ext _ _ (dig_inj.2 ((split _ _ e').1.trans (w.trans hw.1.hd.symm))))]; exact ⟨_, rfl, rfl⟩
  have eu : dig u = k.u := by rw [← hw.1.hd]; exact congrArg dig (by simpa using d)
  refine spec_bind (owns_spec h _) fun c hc => ?_
  rw [if_pos (hc.2 hw.1.owner)]
  have same : core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm .Stamped .Stamped = ok false :=
    ne_of_eq (c := true) _ ((form_is .Stamped).trans (by simp))
  simp only [h.keyed.row.form, bind_tc_ok, same, lift, Bool.false_eq_true, if_false]
  step as ⟨en, hen⟩
  step as ⟨s, hs', _⟩
  refine spec_bind (same_spec _ _) fun sm hsm => ?_
  have iff (u' : Dig) (c) (e' : bytes b.val = u'.bytes ++ listedBytes k.S c) : sm = true ↔ c.cms a.i = k.cm := by
    rw [hsm, decide_eq_true_eq, ← Rust.bytes_inj, hs', List.slice, bytes_take, bytes_drop, (split _ _ e').2, hat, hp,
      show en.val - 64 * rank k.S.1 a.i = 64 by omega, listed_slot c hw.1.mem, to_slice_val, ← dig_bytes, hw.2.2, inj_B]
  refine spec_ite (fun d => spec_bind (to_vec_spec _) fun v hv => ?_) fun d => ?_ <;>
    refine (spec_ok _).2 ⟨fun n => absurd n some, fun u' c e' => ?_⟩ <;> obtain ⟨rfl, el⟩ := split _ _ e' <;>
    rw [if_neg (not_not.2 eu), eu, step_bind]
  · rw [if_pos ((iff _ _ e').1 d)]
    exact ⟨_, rfl, by rw [hv, to_slice_val, ← seed_bytes, hw.2.1], hw.1, el⟩
  · rw [if_neg fun w => d ((iff _ _ e').2 w)]; exact ⟨_, rfl, rfl⟩
end Sess
end Rime.Mldsa87.StampedTie
