import Refine.Nunatak.Proof.Party.SecondBase
/-! # E₂ answers a start -/
noncomputable section
namespace Refine.Nunatak.Second
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {k : ℕ} {a : nunatak.party.Approval}

theorem step2_ok {S : Setting} {L : Link} {log msg b : Bytes} {ch w} (e : step2 S L log msg b = .ok (ch, w)) :
    b.length = 832 ∧ w.length = 3904 := by
  unfold step2 at e
  split at e; · cases e
  split at e; · cases e
  dsimp only at e
  split at e; · cases e
  cases e
  rename_i l _ _
  exact ⟨not_not.1 l, by simp⟩
theorem step2_test {S : Setting} {L : Link} {log msg b : Bytes} :
    match startTest L log b with
    | .error e => step2 S L log msg b = .error e ∧ e ≠ .Tag
    | .ok _ => ∀ e, step2 S L log msg b = .error e → e = .Tag := by
  unfold startTest step2
  split_ifs
  · simp
  · intro e h; dsimp only at h; split at h <;> cases h; rfl
  · simp
theorem small (w : Words64) {n : ℕ} (h : n ≤ 2 ^ 60) : n < Usize.max := by rw [wide w]; omega

theorem answer_item_after [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (i : nunatak.party.Item)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) (ho : out.val.length ≤ 2 ^ 41) :
    ∃ r x' y' out' o, nunatak.party.Party.answer_item x y a i out = ok (r, x', y', out') ∧
      sem (alone K) (answerItem O.mac c p k (itemOf i) >>= fun b => pure [b]) N st = pure o ∧
      After O K p k x a out N o r x' y' a out' := by
  have refuse {e} (g : gate N p k (itemOf i) z = .error e)
      (E : nunatak.party.Party.answer_item x y a i out = ok (.Err e, x, y, out)) : ∃ r x' y' out' o,
      nunatak.party.Party.answer_item x y a i out = ok (r, x', y', out') ∧
      sem (alone K) (answerItem O.mac c p k (itemOf i) >>= fun b => pure [b]) N st = pure o ∧
      After O K p k x a out N o r x' y' a out' :=
    ⟨_, _, _, _, _, E, sem_bind_error _ _ _ (answerItem_refused _ _ _ h.note g), .refused h s ha⟩
  have rel := released_eq h ha
  have rg := h.base.ranges s
  have mk : Marked x (N.party p) := h.base.marks.1
  by_cases hr : (y.released || a.released) = true
  · exact refuse (by rw [gate, rel, if_pos hr]) (by rw [nunatak.party.Party.answer_item, if_pos hr])
  cases hn : i.name with
  | none => exact refuse (by simp only [gate, rel, hr, itemOf, hn]; rfl) (by
      rw [nunatak.party.Party.answer_item, if_neg hr]
      simp only [nunatak.party.start_name, hn, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, residual_eq])
  | some id =>
  obtain ⟨r₁, e₁, f₁⟩ := WP.spec_imp_exists (find_attempt_note x id _ mk rg)
  rw [h.base.number, ← found_eq] at f₁
  have gid : (itemOf i).id = some (bytes id.1.val, id.2.val) := by simp only [itemOf, hn]; rfl
  cases hf : found (N.party p) p (bytes id.1.val, id.2.val) with
  | none =>
    rw [hf] at f₁; subst f₁
    exact refuse (by simp only [gate, rel, hr, gid, hf]; rfl) (by
      rw [nunatak.party.Party.answer_item, if_neg hr]
      simp only [nunatak.party.start_name, hn, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, e₁, residual_eq])
  | some t₀ =>
  rw [hf] at f₁
  obtain ⟨t, rfl, rfl⟩ := f₁
  have lt : t.val < x.attempts.val.length := h.base.marks.length.1 ▸ (found_some p _ _ hf).1
  obtain ⟨am, ham⟩ : ∃ am, x.attempts.val[t.val]? = some am := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨lb, ln⟩ := rg am (List.mem_of_getElem? ham)
  obtain ⟨b, hb⟩ : ∃ b, x.batches.val[am.batch.val]? = some b := ⟨_, List.getElem?_eq_getElem lb⟩
  obtain ⟨nm, hnm⟩ : ∃ nm, x.nonces.val[am.nonce.val]? = some nm := ⟨_, List.getElem?_eq_getElem ln⟩
  have roles := (mk.id ham hb).2
  have used : (N.party p).attempts[t.val]!.used = am.used := by rw [mk.attempt ham]; rfl
  obtain ⟨spent, busy⟩ := mk.mark ham hnm
  have yr := h.session.notes.2.2.1
  have head : nunatak.party.Party.answer_item x y a i out = nunatak.party.Party.answer_item x y a i out := rfl
  conv at head =>
    rhs
    rw [nunatak.party.Party.answer_item, if_neg hr]
    simp only [nunatak.party.start_name, hn, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, e₁, vget _ _ ham,
      vget _ _ hb, vget _ _ hnm, roles_ne]
  by_cases d₀ : b.roles = y.roles
  swap
  · exact refuse (e := .Order) (by simp only [gate, rel, hr, gid, hf, roles, ← yr]; simp [d₀])
      (by rw [head, if_pos (by simpa using d₀)])
  rw [if_neg (by simpa using d₀)] at head
  by_cases d₁ : am.used = true
  · exact refuse (e := .Used) (by simp only [gate, rel, hr, gid, hf, roles, ← yr, used]; simp [d₀, d₁])
      (by rw [head, if_pos d₁])
  rw [if_neg d₁] at head
  by_cases d₂ : nm.spent = true
  · exact refuse (e := .Used) (by simp only [gate, rel, hr, gid, hf, roles, ← yr, spent]; simp [d₀, d₂])
      (by rw [head, if_pos d₂])
  rw [if_neg d₂] at head
  by_cases d₄ : nm.busy = true
  · exact refuse (e := .Used) (by simp only [gate, rel, hr, gid, hf, roles, ← yr, busy]; simp [d₀, d₄])
      (by rw [head, if_pos d₄])
  rw [if_neg d₄] at head
  have nd := named_eq h.base.marks.1 h.base.marks.2.2 rg ham
  by_cases d₃ : (N.party p).Named t.val
  · exact refuse (e := .Used) (by simp only [gate, rel, hr, gid, hf, roles, ← yr]; simp [d₀, d₃])
      (by rw [head, nd, bind_tc_ok, if_pos (by simpa using d₃)])
  rw [nd, bind_tc_ok, if_neg (by simpa using d₃)] at head
  have g : gate N p k (itemOf i) z = .ok t.val := by
    simp only [gate, rel, hr, gid, hf, roles, ← yr, used, spent, busy]; simp [d₀, d₁, d₂, d₃, d₄]
  obtain ⟨m, r, n, P, role, fresh, free⟩ := gate_placed s g
  have E := answerItem_eq (alone K) O.mac c (K := K) (c' := peer n 1) h.note g rfl P.find role fresh free
    (by rw [peer_at]; decide) (fun x e => alone_step K e P.find) fun _ _ =>
      ⟨by rw [received, if_pos ((peer_at 1 1).2 rfl)], .inl ((peer_at 1 1).2 rfl)⟩
  have T := answerOut_settled (K := K) O.mac c (itemOf i).body s h.note g P
  have na : am.nonce.val = nonceAt x t.val := by simp [nonceAt, ham]
  have unspent : m.spent = false := by rw [← spent_eq P, spent]; simpa using d₂
  have short : z.msg.length < 2 ^ 30 := h.session.notes.2.2.2.2
  have msg₀ : bytes y.formatted.val = z.msg := h.session.notes.1
  unfold answerOut at E T
  dsimp only at E T
  rw [show (itemOf i).body = bytes i.body.val from rfl] at E T
  -- the length and the MAC
  obtain ⟨r₀, e₀, G₀⟩ := WP.spec_imp_exists (check_start_note R h.base t ham y.formatted.deref i.body.deref
    (by rw [deref_val, ← bytes_length, msg₀]; exact short))
  simp only [deref_val, msg₀] at G₀
  have tag := step2_test (S := K.at r n) (L := N.linkAt O.mac p t.val) (msg := z.msg) (b := bytes i.body.val)
    (log := header ((N.party p).id t.val).1 ((N.party p).id t.val).2 z.msg)
  generalize startTest _ _ _ = test at G₀ tag
  rcases r₀ with _ | e <;> rcases test with e' | _ <;> simp only [Gives] at G₀
  swap
  · subst G₀
    simp only [e₀, bind_tc_ok, residual_eq] at head
    simp only [tag.1, if_neg tag.2] at E
    exact ⟨_, _, _, _, _, head, sem_bind_error _ _ _ E, .noted h s ha (by simp) (by simp) (by simp) (by simp)⟩
  have idle {u v} (hu : u ∈ z.steps) (hv : v ∈ u.attempt) := s.idle h.note P
    ((P.spent unspent).2 (by rw [← busy_eq P, busy]; simpa using d₄)) hu hv
  -- the marks
  obtain ⟨back, e₃, hback⟩ := vmut _ _ ham
  obtain ⟨back₁, e₄, hback₁⟩ := vmut _ _ hnm
  have v₁ := hback ({ · with used := true })
  have v₂ := hback₁ ({ · with busy := true })
  generalize hv₁ : back { am with used := true } = A at v₁
  generalize hv₂ : back₁ { nm with busy := true } = B at v₂
  have ham' : A.val[t.val]? = some { am with used := true } := by rw [v₁, List.getElem?_modify, ham]; simp
  obtain ⟨m₁, l₁⟩ := h.base.marks.used (x' := { x with attempts := A }) v₁ rfl
  obtain ⟨m₂, l₂⟩ := m₁.mark (x' := { x with nonces := B, attempts := A }) (t := t.val) (l₁.length.1 ▸ lt) _root_.id
    (fun _ => true) (by rw [v₂]; simp [nonceAt, ham']) rfl
  have lk := l₁.trans l₂
  have m₃ : Marks { x with nonces := B, attempts := A } ((N.upd p fun y => y.use t.val).party p) := by
    rw [upd_party]
    exact ⟨m₂.1, by simpa using h.base.marks.2.1, m₂.2.2⟩
  have h₂ := h.marked (N' := N.upd p fun y => y.use t.val) lk m₃ rfl rfl (.refl st none)
    (by rw [upd_party, use_session, h.note])
  have site := P.sited.like h.base.marks m₃ lk lt
  have cap : x.batches.val.length ≤ 2 ^ 20 := h.base.marks.length.2.2 ▸ s.counts.2.2
  obtain ⟨⟨b₂, y₂⟩, e₅, h₃, same, ⟨e₀', bh⟩, hbh, hB, hsid⟩ := WP.spec_imp_exists (session_batch_mid R h₂ cap ham' site)
  obtain ⟨held, e₆, hA, hnum⟩ := WP.spec_imp_exists (held_mid R h₂.base t (lk.length.1 ▸ lt) site)
  have zr : IsRoles z.roles n.roles := by
    have := P.roles.2.1
    rwa [show m.roles = z.roles from Option.some.inj (P.roles.1.symm.trans (by rw [roles, d₀, yr]))] at this
  obtain ⟨hK, hpk⟩ := h₃.holdsKey (r := r) (i := 1) zr P.roles.2.2.2
  have lka : (N.upd p fun y => y.use t.val).linkAt O.mac p t.val = N.linkAt O.mac p t.val :=
    linkAt_upd _ _ _ _ _ (by simp)
  simp only [upd_party, use_id, lka] at hB hsid hnum
  have msg : bytes y₂.formatted.val = z.msg := h₃.session.notes.1
  obtain ⟨r₂, e₇, G⟩ := WP.spec_imp_exists ((steps (K.at r n) (N.linkAt O.mac p t.val) R.mac).answer y₂.key bh held
    y₂.formatted.deref i.body.deref hK hB hA (by rw [deref_val, ← bytes_length, msg]; exact short))
  simp only [deref_val, hsid, hnum, msg] at G
  simp only [e₀, e₃, e₄, bind_tc_ok, hv₁, hv₂, vget _ _ ham', e₅, e₆, vget _ _ hbh, e₇,
    Std.uncurry_apply_pair] at head
  have fl : ∀ u ∈ z.steps, ∀ v ∈ u.attempt,
      v < ({ x with nonces := B, attempts := A } : nunatak.party.Party).attempts.val.length := fun u hu v hv =>
    lk.length.1 ▸ sound_in h s u hu v hv
  generalize hs : step2 (K.at r n) (N.linkAt O.mac p t.val) _ z.msg (bytes i.body.val) = res at E T G tag
  rcases r₂ with ⟨state, message⟩ | e <;> rcases res with e' | ⟨ch, b'⟩ <;> simp only [Gives] at G
  · obtain ⟨g₁, g₂, g₃⟩ := G
    obtain ⟨k₁, k₂⟩ := step2_ok hs
    have ml : message.val.length = 3904 := by rw [← bytes_length, g₁, k₂]
    have cnt : y₂.steps.val.length = z.steps.length := h₃.session.steps.length_eq
    have few : z.steps.length ≤ 2 ^ 27 := by
      have a₁ := (s.session z h.note).2.2.2.1
      have a₂ := List.countP_le_length (p := (·.used)) (l := (N.party p).attempts)
      have := s.counts; omega
    obtain ⟨v₃, e₈, h₈⟩ := vpush y₂.steps (.Answered t state) (small w (by omega))
    obtain ⟨v₄, e₉, h₉⟩ := WP.spec_imp_exists (make_item_spec nunatak.party.ANSWER y.steps.len message.deref
      (by rw [deref_val, ml]; exact (small w (by norm_num)).le))
    obtain ⟨out', e₁₀, h₁₀⟩ := vpush out v₄ (small w (by omega))
    simp only [e₈, wiped_new, wiped_read, e₉, e₁₀, bind_tc_ok, Std.uncurry_apply_pair] at head
    dsimp only at E T
    refine ⟨_, _, _, _, _, head, sem_bind_ok _ _ _ E, by simp, ⟨lk, rfl⟩, ⟨rfl, by simpa using ha⟩,
      ⟨⟨z.msg, z.width, z.roles, z.steps ++ [.answered t.val
        (header ((N.party p).id t.val).1 ((N.party p).id t.val).2 z.msg ++ bytes i.body.val ++ b')], z.released⟩, ?_, ?_⟩, T, ?_⟩
    · let r' : Protocol.AttemptRec etaMac := { r with
        message := update r.message 1 (some z.msg), challenge := update r.challenge 1 (some ch),
        sent2 := some (message2 K r n ch) }
      let n' := n.serve 1 (some (N.names.attempt ((N.party p).id t.val)))
      have kp := Keeps.put (r' := r') (k' := n') P.find
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ [(z.msg, none)] (some _) fun x => (x rfl).elim
      refine h₃.keep (.refl _) (by simp only [upd_party, seal_party, heard_party] at m₃ ⊢; exact m₃) (by simp) (by simp) kp
        (by simp [Note.onSteps, Note.inSession, h.note]) rfl ⟨rfl, rfl, rfl⟩
        h₃.session.notes.2.2.2.1 ?_
      rw [h₈]
      refine List.rel_append (h₃.steps_keep (.refl _) (by simp only [upd_party, seal_party, heard_party] at m₃ ⊢; exact m₃)
        (by simp) kp fun u hu v hv e => ?_) (.cons (.inr ⟨t.val, rfl, (r', n'), ?_, rfl, ⟨?_, ?_, ?_⟩, ch, by simp [r'], ?_⟩) .nil)
      · simp only [upd_names, upd_party, use_id, Option.some.injEq] at e
        exact idle hu hv (by rw [s.attempt_inj (h.base.marks.length.1 ▸ lt) ((s.session z h.note).2.2.2.2 u hu v hv).1 e])
      · simp only [upd_names, seal_names, heard_names, upd_party, seal_party, heard_party, onSteps_id, use_id]
        exact find_put (r' := r') P.find rfl
      · simpa [g₃.1] using hsid
      · rw [g₃.2, hpk]
      · simp only [List.length_append, header_length, k₁, k₂, ← hsid, bytes_length]
        have := bh.sid.property
        simp only [UScalar.ofNatCore_val_eq] at this ⊢
        scalar_tac
      · exact IsAnswered.same (r := r) (k := n) (r' := r') (k' := n') ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ g₂
    · intro u hu v hv
      rcases List.mem_append.1 hu with hu | hu
      · exact fl u hu v hv
      · obtain rfl := List.mem_singleton.1 hu
        cases hv; exact lk.length.1 ▸ lt
    · refine ⟨?_, by simp, by simp [item_length, k₂]⟩
      rw [h₁₀, List.map_append, List.map_singleton, h₉, deref_val, g₁, vec_len_val, h.session.steps.length_eq]
      unfold nunatak.party.ANSWER; rfl
  · subst G
    obtain rfl := tag e rfl
    simp only [if_true] at E T
    obtain ⟨x', e₈, F⟩ := drop_after (x₀ := x) (N₀ := N) (out := out) (e := .Tag) (k := k) (a := a) t h₃ ⟨lk, rfl⟩ (lk.ranges rg)
      (lk.length.1 ▸ lt) fl (by simpa using ha) (by simp) ⟨by simp, rfl⟩ (by simp)
      ((Keeps.put (r' := { r with message := update r.message 1 (some z.msg) }) (k' := n.spend 1) P.find
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ _ none fun _ => rfl).trans (.endSession _ p none)) T
    simp only [e₈, bind_tc_ok, Std.uncurry_apply_pair] at head
    exact ⟨_, _, _, _, _, head, sem_bind_error _ _ _ E, F⟩

end Refine.Nunatak.Second
