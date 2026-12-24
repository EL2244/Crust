import Refine.Nunatak.Proof.Party.Mid
import Refine.Nunatak.Proof.Pieces
import Refine.Nunatak.Proof.Tags
/-! # What a signer holds for a step on an attempt of the model -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

/-- Attempt t of the notes is the model's attempt r on the nonce k, which the party signs as signer i. No mark is read. -/
structure Sited (p : Party) (n : Note) (M : Names) (st : MState) (t : ℕ) (r : Protocol.AttemptRec etaMac)
    (k : Protocol.NonceRec) (i : Signer) : Prop where
  find : st.find (M.attempt (n.id t)) = some (r, k)
  nonce : ∃ m ∈ n.nonces[n.attempts[t]!.nonce]?, r.nonce = M.nonce m.id
  roles : r.batch.roles = k.roles ∧ k.roles (roleOf i) = p
variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {m : NonceNote} {r : Protocol.AttemptRec etaMac} {k : Protocol.NonceRec} {i : Signer}
theorem Placed.sited {n M t} (h : Placed p n M st t m r k i) : Sited p n M st t r k i :=
  ⟨h.find, ⟨m, h.note, h.nonce⟩, h.roles.2.2⟩
/-- Marks may move. -/
theorem Sited.like {n n' M t} (h : Sited p n M st t r k i) (a : Marks x n) (a' : Marks x' n') (l : Like x x')
    (ht : t < x.attempts.val.length) : Sited p n' M st t r k i := by
  refine ⟨by rw [id_of_marks a a' l]; exact h.find, ?_, h.roles⟩
  obtain ⟨m, hm, e⟩ := h.nonce
  obtain ⟨b, hb, w⟩ := l.attempt (List.getElem?_eq_getElem (l.length.1 ▸ ht))
  simp only [nunatak.party.AttemptMark.mk.injEq] at w
  rw [a'.get (List.getElem?_eq_getElem (l.length.1 ▸ ht)), w.2.2.1]
  rw [a.get hb] at hm
  have u : n.nonces = _ := (congrArg (·.2.1) a.1).symm
  have u' : n'.nonces = _ := (congrArg (·.2.1) a'.1).symm
  have v := congrArg (·[b.nonce.val]?) l.nonces
  simp only [u, u', marks, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hm v ⊢
  obtain ⟨c, hc, rfl⟩ := hm
  rw [hc, Option.map_some] at v
  obtain ⟨c', hc', v⟩ := Option.map_eq_some_iff.1 v
  simp only [nunatak.party.NonceMark.mk.injEq] at v
  exact ⟨_, ⟨c', hc', rfl⟩, by rw [e, v.1]⟩

theorem lacking_own (i : Signer) : lacking (pieceOf i) = roleOf i.rev := by fin_cases i <;> rfl
/-- The places of the pair keys and pieces of signer i: its own is named by the other signer, and piece C by the dealer. -/
theorem own_place {ρ : nunatak.Roles} {ρ' : Roles} (number : x.number.val = p) (h : IsRoles ρ ρ') (own : ρ' (roleOf i) = p) :
    Valid ρ ∧ (ownAt x ρ).val = ρ' (roleOf i.rev) ∧ ρ.dealer.val = ρ' 0 ∧ ρ' (roleOf i.rev) ≠ p ∧ ρ' 0 ≠ p := by
  obtain ⟨a, b, c⟩ := h
  have ne : ∀ {u v : Role}, u ≠ v → (ρ' u).val ≠ (ρ' v).val := fun g e => g (ρ'.injective (Fin.ext e))
  refine ⟨⟨a ▸ (ρ' 0).isLt, b ▸ (ρ' 1).isLt, c ▸ (ρ' 2).isLt, fun e => ne (u := 0) (v := 1) (by decide) (by rw [← a, ← b, e]),
    fun e => ne (u := 0) (v := 2) (by decide) (by rw [← a, ← c, e]),
    fun e => ne (u := 1) (v := 2) (by decide) (by rw [← b, ← c, e])⟩, ?_, a, ?_, ?_⟩
  · unfold ownAt
    subst own
    fin_cases i
    · rw [if_pos (UScalar.eq_of_val_eq (b.trans number.symm))]; exact c
    · rw [if_neg fun e => ne (u := 1) (v := 2) (by decide) (by rw [← b, e]; exact number)]; exact b
  · rw [← own]; exact fun e => absurd (ρ'.injective e) (by fin_cases i <;> decide)
  · rw [← own]; exact fun e => absurd (ρ'.injective e) (by fin_cases i <;> decide)
theorem Mid.holdsKey (h : Mid O K p x y z N st) (roles : IsRoles z.roles k.roles) (own : k.roles (roleOf i) = p) :
    HoldsKey i (K.at r k) y.key ∧ y.key.pk = x.public := by
  have ρ : IsRoles y.roles k.roles := h.session.notes.2.2.1 ▸ roles
  obtain ⟨v, e₁, e₂, n₁, n₂⟩ := own_place h.base.number ρ own
  have e := h.session.key
  rw [key_held_eq x _ v] at e
  rw [← ok_injective e]
  refine ⟨⟨?_, ?_, h.base.key.2, h.base.key.1⟩, rfl⟩
  · simpa only [e₁, keyPieceAt, lacking_own] using (h.base.pieces _ n₁).1
  · simp only [e₂]; exact (h.base.pieces _ n₂).1
/-- The batch of an attempt, and what the party holds of it. -/
theorem Base.batchOf (h : Base O K p x N st) {t : ℕ} {a : nunatak.party.AttemptMark} (ha : x.attempts.val[t]? = some a)
    (s : Sited p (N.party p) N.names st t r k i) : ∃ b, x.batches.val[a.batch.val]? = some b ∧
      (N.party p).id t = (bytes b.sid.val, a.number.val) ∧ HasBatch O K p N.link b r.batch i ∧
      HasAttempt O K (bytes b.sid.val) a r i := by
  obtain ⟨b, hb, r', hr', e, w⟩ := h.attempts t a ha
  obtain rfl : r' = r := Option.some.inj (hr'.symm.trans (find_iff.1 s.find).1)
  obtain ⟨B, hB, i', H⟩ := h.batches b (List.mem_of_getElem? hb)
  obtain rfl : r'.batch = B := Option.some.inj (e.trans hB)
  have own : r'.batch.roles (roleOf i) = p := s.roles.1 ▸ s.roles.2
  obtain rfl := signer_unique H.roles.2 own
  exact ⟨b, hb, (Marked.id h.marks.1 ha hb).1, H, w _ own⟩
theorem tag_clone (y : RustTag) : (core.clone.CloneArray 9#usize core.clone.CloneU32).clone y = ok y := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 y fun _ _ => rfl)
  exact e.trans (by rw [hr])
theorem batch_held_spec [nunatak.Ext] (R : Runs O) (h : Base O K p x N st) (j : Usize) {b B}
    (hb : x.batches.val[j.val]? = some b) (H : HasBatch O K p N.link b B i) :
    nunatak.party.Party.batch_held x j ⦃ e => e.sid = b.sid ∧ e.key_tags = b.key_tags ∧
      IsChi e.chi (O.chi (K.pair (B.roles (roleOf i.rev))) (bytes b.sid.val)) ∧
      IsTags e.key_masks.val (O.keyMasks (K.pair (B.roles (roleOf i.rev))) (bytes b.sid.val)) ∧
      bytes e.mac_key.val = N.link (bytes b.sid.val) ⦄ := by
  obtain ⟨v, e₁, e₂, n₁, n₂⟩ := own_place h.number H.roles.1 H.roles.2
  obtain ⟨l, eb⟩ := List.getElem?_eq_some_iff.1 hb
  unfold nunatak.party.Party.batch_held nunatak.tags.Chi.of nunatak.tags.key_masks
  step as ⟨b', hb'⟩
  rw [hb', eb, piece_keys_eq x _ v, clone_vec _ tag_clone, e₁, e₂]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  step with (Runs.chi R _ _) as ⟨c, hc⟩
  step with (Runs.keyMasks R _ _) as ⟨m, hm⟩
  step with (Runs.link R _ _) as ⟨a, ha⟩
  rw [(h.pieces _ n₁).2] at hc hm
  rw [(h.pieces _ n₂).2] at ha
  exact ⟨hc, hm, ha.trans H.link.symm⟩
theorem own_pair {b B} (h : Base O K p x N st) (H : HasBatch O K p N.link b B i) :
    Fin.ofNat 3 (if b.roles.first.val = p then b.roles.second else b.roles.first).val = B.roles (roleOf i.rev) := by
  have e := (own_place h.number H.roles.1 H.roles.2).2.1
  unfold ownAt at e
  simp only [UScalar.eq_equiv, h.number] at e
  rw [e]; exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
theorem session_batch_loop (v : alloc.vec.Vec (Usize × nunatak.online.BatchHeld)) (b : Usize) :
    nunatak.party.Party.session_batch_loop ⟨0#usize, v.len⟩ v b v.len ⦃ j =>
      j = v.len ∧ b ∉ v.val.map (·.1) ∨ ∃ e ∈ v.val[j.val]?, e.1 = b ⦄ := by
  unfold nunatak.party.Party.session_batch_loop
  refine index_loop (fun y : Span × Usize => nunatak.party.Party.session_batch_loop.body v b y.1 y.2)
    (fun n j => j = v.len ∧ b ∉ (v.val.take n).map (·.1) ∨ ∃ e ∈ v.val[j.val]?, e.1 = b) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro n it it' j hn en hj
    have hn : n.val < v.val.length := by simpa using hn
    simp only [nunatak.party.Party.session_batch_loop.body, en, bind_tc_ok]
    step as ⟨u, w, e⟩
    split_ifs with c
    · exact (WP.spec_ok _).2 ⟨_, rfl, .inr ⟨_, List.getElem?_eq_getElem hn, by rw [← e]; exact c⟩⟩
    · refine (WP.spec_ok _).2 ⟨_, rfl, hj.imp_left fun ⟨a, d⟩ => ⟨a, ?_⟩⟩
      rw [List.take_succ_eq_append_getElem hn, List.map_append, List.mem_append, ← e]
      simpa [Ne.symm c] using d
  · intro it it' j en hj
    simp only [nunatak.party.Party.session_batch_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hj⟩
theorem session_batch_mid [nunatak.Ext] (R : Runs O) (h : Mid O K p x y z N st) (cap : x.batches.val.length ≤ 2 ^ 20)
    {t : ℕ} {a : nunatak.party.AttemptMark} (ha : x.attempts.val[t]? = some a) (s : Sited p (N.party p) N.names st t r k i) :
    nunatak.party.Party.session_batch x y a.batch ⦃ b y' => Mid O K p x y' z N st ∧ { y' with batches := y.batches } = y ∧
      ∃ e ∈ y'.batches.val[b.val]?, HoldsBatch i (K.at r k) (N.linkAt O.mac p t) e.2 ∧
        bytes e.2.sid.val = ((N.party p).id t).1 ⦄ := by
  obtain ⟨b, hb, id, H, -⟩ := h.base.batchOf ha s
  have holds : ∀ e : nunatak.online.BatchHeld, e.sid = b.sid → e.key_tags = b.key_tags →
      IsChi e.chi (O.chi (K.pair (r.batch.roles (roleOf i.rev))) (bytes b.sid.val)) →
      IsTags e.key_masks.val (O.keyMasks (K.pair (r.batch.roles (roleOf i.rev))) (bytes b.sid.val)) →
      bytes e.mac_key.val = N.link (bytes b.sid.val) →
      HoldsBatch i (K.at r k) (N.linkAt O.mac p t) e ∧ bytes e.sid.val = ((N.party p).id t).1 := fun e a₁ a₂ a₃ a₄ a₅ =>
    ⟨⟨a₂ ▸ H.tags, by simpa only [H.key] using a₃, by simpa only [H.key] using a₄, by simpa only [Notes.linkAt, id] using a₅⟩,
      by rw [id, a₁]⟩
  obtain ⟨nd, all⟩ := h.session.batches
  unfold nunatak.party.Party.session_batch
  step with session_batch_loop y.batches a.batch as ⟨j, hj⟩
  rcases hj with ⟨rfl, new⟩ | ⟨e, he, eb⟩
  · rw [if_pos rfl]
    have room : y.batches.val.length ≤ x.batches.val.length := by
      have := List.Nodup.length_le_of_subset (l₂ := List.range x.batches.val.length)
        (nd.map (f := (·.val)) fun u v g => UScalar.eq_of_val_eq g) fun u hu => by
          simp only [List.map_map, List.mem_map, Function.comp] at hu
          obtain ⟨e, he, rfl⟩ := hu
          obtain ⟨_, hb', -⟩ := all e he
          simpa using (List.getElem?_eq_some_iff.1 hb').1
      simpa using this
    have := usize_room
    step with batch_held_spec R h.base a.batch hb H as ⟨e, a₁, a₂, a₃, a₄, a₅⟩
    step as ⟨v, hv⟩
    refine ⟨⟨h.base, h.note, h.session.notes, h.session.key, ⟨?_, fun u hu => ?_⟩, h.session.steps⟩,
      (a.batch, e), by simp [hv], holds e a₁ a₂ a₃ a₄ a₅⟩
    · simp only [hv, List.map_append, List.map_singleton]
      exact List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun u hu w hw g => new (by
        rw [List.mem_singleton] at hw; rwa [← hw, ← g])⟩
    · simp only [hv, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact all u hu
      · exact ⟨b, hb, a₁, a₂, by simp only [own_pair h.base H]; exact ⟨a₃, a₄, a₅⟩⟩
  · have l := (List.getElem?_eq_some_iff.1 he).1
    rw [if_neg (by scalar_tac)]
    obtain ⟨b', hb', a₁, a₂, a₃⟩ := all e (List.mem_of_getElem? he)
    obtain rfl : b' = b := Option.some.inj ((eb ▸ hb').symm.trans hb)
    simp only [own_pair h.base H] at a₃
    exact (WP.spec_ok _).2 ⟨h, rfl, e, he, holds _ a₁ a₂ a₃.1 a₃.2.1 a₃.2.2⟩
theorem nonce_expand [nunatak.Ext] (R : Runs O) (a s n) : nunatak.pieces.NoncePiece.expand a s n ⦃ u =>
    IsNonce u (O.nonce (bytes a.val) (bytes s.val) n.val) ⦄ := by
  obtain ⟨⟨u, v⟩, e, h⟩ := WP.spec_imp_exists (R.nonce a s n)
  simp only [nunatak.pieces.NoncePiece.expand, e, bind_tc_ok]
  exact (WP.spec_ok _).2 h
theorem attempt_expand [nunatak.Ext] (R : Runs O) (a s n) : nunatak.pieces.AttemptPiece.expand a s n ⦃ u =>
    IsAttempt u (O.attempt (bytes a.val) (bytes s.val) n.val) ⦄ := by
  obtain ⟨⟨u, v, w⟩, e, h⟩ := WP.spec_imp_exists (R.attempt a s n)
  simp only [nunatak.pieces.AttemptPiece.expand, e, bind_tc_ok]
  exact (WP.spec_ok _).2 h
theorem eta_key_spec [nunatak.Ext] (R : Runs O) (a s n) : nunatak.engine.eta_key a s n ⦃ u =>
    (gf u.1, gf u.2) = O.etaKey (bytes a.val) (bytes s.val) n.val ⦄ := by
  obtain ⟨⟨u, v⟩, e, h⟩ := WP.spec_imp_exists (R.etaKey a s n)
  simp only [nunatak.engine.eta_key, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  step as ⟨g₁, h₁⟩
  step as ⟨g₂, h₂⟩
  rw [h₁, h₂, Array.val_to_slice, Array.val_to_slice]; exact h
theorem party_commit_xi (A : Mat) (hA : IsMat x.public.a A) (u : nunatak.pieces.NoncePiece) (X : NoncePiece)
    (d : nunatak.pieces.AttemptPiece) (P : AttemptPiece) (J : Piece) (g : Vec 5 (ZMod 8)) (o : Option (Slice U8))
    (hu : IsNonce u X) (hd : IsAttempt d P) (ho : match o with | some s => J = 2 ∧ Below 8 s.val g | none => J ≠ 2) :
    nunatak.party.Party.commit_xi x u d o ⦃ v => Below q v.val (xi' A g J X P) ⦄ := by
  unfold nunatak.party.Party.commit_xi
  step with commitment_spec _ A u X d P J g o hA hu hd ho as ⟨w, hw⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with commit_x_spec w.deref d.dither2.deref o.isSome J _ _ (deref_val w ▸ hw) (deref_val d.dither2 ▸ hd.2.2)
    (by cases o <;> simp_all) as ⟨v, hv⟩
  exact commit_xi_spec _ _ (deref_val v ▸ hv)
theorem held_mid [nunatak.Ext] (R : Runs O) (h : Base O K p x N st) (t : Usize) (ht : t.val < x.attempts.val.length)
    (s : Sited p (N.party p) N.names st t.val r k i) :
    nunatak.party.Party.held x t ⦃ e => HoldsAttempt i (K.at r k) e ∧ e.attempt.val = ((N.party p).id t.val).2 ⦄ := by
  obtain ⟨b, hb, id, H, A⟩ := h.batchOf (List.getElem?_eq_getElem ht) s
  obtain ⟨m, hm, en⟩ := s.nonce
  rw [h.marks.get (List.getElem?_eq_getElem ht), Marked.nonce? h.marks.1] at hm
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨k', hk', i', C⟩ := h.nonces c (List.mem_of_getElem? hc)
  obtain rfl : k' = k := Option.some.inj ((show st.nonces[r.nonce]? = some k' from en ▸ hk').symm.trans (find_iff.1 s.find).2)
  obtain rfl := signer_unique C.roles.2 s.roles.2
  obtain ⟨v, e₁, e₂, n₁, n₂⟩ := own_place h.number H.roles.1 H.roles.2
  obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨lc, ec⟩ := List.getElem?_eq_some_iff.1 hc
  have X₁ := C.pieces _ (.inl rfl); have X₂ := C.pieces _ (.inr rfl)
  have P₁ := A.pieces _ (.inl rfl); have P₂ := A.pieces _ (.inr rfl)
  have κ := A.key
  rw [lacking_own] at X₁ P₁
  rw [← s.roles.1] at X₁ X₂
  unfold nunatak.party.Party.held nunatak.tags.tag_masks nunatak.pieces.eta
  step as ⟨a, ha⟩
  subst ha
  step as ⟨b', hb'⟩
  step as ⟨c', hc'⟩
  rw [hb', hc', eb, ec, piece_keys_eq x _ v, e₁, e₂]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, vec_clone, clone_vec core.clone.CloneI32 (fun _ => rfl), Std.lift]
  step with nonce_expand R as ⟨y₁, h₁⟩
  step with nonce_expand R as ⟨y₂, h₂⟩
  step with attempt_expand R as ⟨m₁, h₃⟩
  step with attempt_expand R as ⟨m₂, h₄⟩
  step with eta_key_spec R as ⟨δ, h₅⟩
  step with (Runs.masks R _ _ _) as ⟨μ₁, μ₂, h₆, h₇⟩
  rw [(h.pieces _ n₁).2] at h₁ h₃ h₅ h₆ h₇
  rw [(h.pieces _ n₂).2] at h₂ h₄
  replace h₁ : IsNonce y₁ (k'.X (pieceOf i')) := X₁ ▸ h₁
  replace h₂ : IsNonce y₂ (k'.X 2) := X₂ ▸ h₂
  rw [← P₁] at h₃
  replace h₄ : IsAttempt m₂ (r.P 2) := P₂ ▸ h₄
  step with xi_spec _ _ h₁ as ⟨ξ₁, a₁⟩
  step with xi_spec _ _ h₂ as ⟨ξ₂, a₂⟩
  step with party_commit_xi _ h.key.1.2.2 _ _ _ _ (pieceOf i') k'.g none h₁ h₃ (Fin.castSucc_lt_last i').ne as ⟨ζ₁, a₃⟩
  step with party_commit_xi _ h.key.1.2.2 _ _ _ _ 2 k'.g (some c.rounding.deref) h₂ h₄ ⟨rfl, deref_val c.rounding ▸ C.rounding⟩ as ⟨ζ₂, a₄⟩
  step with (Runs.eta R _ _ _) as ⟨η, h₈⟩
  rw [(h.pieces _ n₁).2, ← A.eta] at h₈
  step as ⟨g, hg⟩
  refine ⟨⟨⟨a₁, h₁.2, h₃.1, a₃⟩, ⟨a₂, h₂.2, h₄.1, a₄⟩, C.rounding, h₈, A.masked, ⟨A.tags.1, A.tags.2.1, (hg.trans (by rw [Array.val_to_slice])).trans A.tags.2.2⟩,
    ?_⟩, by rw [id]⟩
  simp only [κ]
  exact ⟨h₆, h₇, h₅⟩

end Refine.Nunatak
