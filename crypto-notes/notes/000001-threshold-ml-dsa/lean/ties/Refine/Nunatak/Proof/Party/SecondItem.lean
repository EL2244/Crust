import Refine.Nunatak.Proof.Party.SecondAnswer
/-! # One item of E₁'s message at E₂ -/
noncomputable section
namespace Refine.Nunatak.Second
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {k : ℕ} {a : nunatak.party.Approval}

theorem skipOf_ok {L : Link} {log b w : Bytes} (e : skipOf L log b = .ok w) : w.length = 32 := by
  unfold skipOf at e
  split at e; · cases e
  split at e; · cases e
  cases e; simp
theorem step4_ok {S : Setting} {L : Link} {log b : Bytes} {ch pass w} (e : step4 S L log ch b = .ok (pass, w)) :
    w.length ≤ 7004 := by
  unfold step4 at e
  split at e; · cases e
  split at e; · cases e
  split at e; · cases e
  split at e; · cases e
  dsimp only at e
  split at e <;> cases e
  · simp
  · simp [body4]
theorem kind_eq (u v : U8) : u = v ↔ u.val = v.val := UScalar.eq_equiv ..

/-- An item other than a start on an answered attempt, once its step is taken and its batch built. -/
theorem answered_after [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (i : nunatak.party.Item)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) (ho : out.val.length ≤ 2 ^ 41)
    (kind : i.kind ≠ nunatak.party.START) {t : Usize} {state log y₁}
    (e₁ : nunatak.party.take_step y i.pos = ok (.Ok (.Answered t state), y₁))
    (h₁ : Mid O K p x y₁ { z with steps := z.steps.set i.pos.val .done } (N.upd p (·.onSteps (·.set i.pos.val .done))) st)
    (hu : z.steps[i.pos.val]? = some (.answered t.val log))
    (rel : StepRel K p x N st z.msg (.Answered t state) (.answered t.val log)) :
    ∃ r x' y' a' out' o, nunatak.party.Party.cosign_item x y a i out = ok (r, x', y', a', out') ∧
      sem (alone K) (cosignItem O.mac c p k (itemOf i)) N st = pure o ∧ After O K p k x a out N o r x' y' a' out' := by
  obtain ⟨m, r, n, ch, P, role, took, hc, live, free⟩ := answered_placed s h.note hu
  obtain ⟨⟨u, v⟩, -⟩ | ⟨t', ht', ⟨r', n'⟩, f', -, ⟨at₁, at₂, at₃⟩, ch', hc', A⟩ := rel
  cases ht'
  obtain ⟨rfl, rfl⟩ : r = r' ∧ n = n' := by simpa [P.find] using f'
  obtain rfl : ch = ch' := Option.some.inj (hc.symm.trans hc')
  have k0 : (itemOf i).kind ≠ 0 := fun e => kind ((kind_eq _ _).2 (by unfold nunatak.party.START; exact e))
  have E := cosignItem_eq (alone K) O.mac c (K := K) (c' := peer n 1) (k := k) (i := itemOf i) k0
    (by simp only [Note.steps, h.note, Option.elim]; exact hu) rfl P.find role took hc live free (by rw [peer_at]; decide)
    (fun x e => alone_step K e P.find) (fun _ _ => .inl ((peer_at 1 1).2 rfl)) fun _ _ _ => by
      rw [received, if_pos ((peer_at 1 1).2 rfl)]
  have T := answeredOut_settled (K := K) (c' := peer n 1) (k := k) (i := itemOf i) O.mac c ch s h.note hu P
  have rg := h.base.ranges s
  have fl₀ := sound_in h s
  have lt : t.val < x.attempts.val.length := fl₀ _ (List.mem_of_getElem? hu) _ rfl
  have fl : ∀ u ∈ z.steps.set i.pos.val .done, ∀ v ∈ u.attempt, v < x.attempts.val.length := fun u hu v hv => by
    rcases List.mem_or_eq_of_mem_set hu with hu | rfl
    exacts [fl₀ u hu v hv, by cases hv]
  obtain ⟨am, ham⟩ : ∃ am, x.attempts.val[t.val]? = some am := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨nm, hnm⟩ : ∃ nm, x.nonces.val[am.nonce.val]? = some nm :=
    ⟨_, List.getElem?_eq_getElem (rg am (List.mem_of_getElem? ham)).2⟩
  have na : nonceAt x t.val = am.nonce.val := by simp [nonceAt, ham]
  have cap : x.batches.val.length ≤ 2 ^ 20 := h.base.marks.length.2.2 ▸ s.counts.2.2
  obtain ⟨⟨b₂, y₂⟩, e₂, h₂, -, ⟨e₀, bh⟩, hbh, hB, hsid⟩ := WP.spec_imp_exists
    (session_batch_mid R h₁ cap ham (P.sited.like h.base.marks h₁.base.marks (.refl x) lt))
  have zr : IsRoles z.roles n.roles := by
    have := P.roles.2.1
    rwa [show m.roles = z.roles from Option.some.inj
      (P.roles.1.symm.trans ((s.session z h.note).2.2.2.2 _ (List.mem_of_getElem? hu) _ rfl).2.2.1)] at this
  obtain ⟨hK, hpk⟩ := h₂.holdsKey (r := r) (i := 1) zr P.roles.2.2.2
  have mt : Matches state.at y₂.key bh := by
    refine ⟨?_, at₂.trans (by rw [hpk])⟩
    simp only [upd_party, onSteps_id] at hsid
    exact Std.Array.ext _ _ (bytes_injective (at₁.trans hsid.symm))
  have lg : bytes state.at.log.bytes.val = log := A.1.1
  have short : log.length < 2 ^ 30 + 2 ^ 16 := by have := h.session.notes.2.2.2.2; omega
  have rel₁ := released_eq (a := a) (k := k) h₂ ha
  have ha₁ : ((N.upd p (·.onSteps (·.set i.pos.val .done))).approvals p)[k]? =
    some (noted a) := ha
  have nm₁ : (N.upd p (·.onSteps (·.set i.pos.val .done))).names = N.names := rfl
  rw [show (itemOf i).pos = i.pos.val from rfl] at E T
  generalize N.upd p (·.onSteps (·.set i.pos.val .done)) = N₁ at *
  generalize hz₁ : ({ z with steps := z.steps.set i.pos.val .done } : Session) = z₁ at *
  replace fl : ∀ u ∈ z₁.steps, ∀ v ∈ u.attempt, v < x.attempts.val.length := hz₁ ▸ fl
  have St := steps (K.at r n) (N₁.linkAt O.mac p t.val) R.mac
  have kp (r' : Protocol.AttemptRec etaMac) (n' more) (a : SameR r r') (b : SameN n n') (d : r'.challenge = r.challenge) :
      Keeps st (st.put (N.names.attempt ((N.party p).id t.val)) r' n' more) none := Keeps.put P.find a b more none fun _ => d
  have head : nunatak.party.Party.cosign_item x y a i out = nunatak.party.Party.cosign_item x y a i out := rfl
  conv at head =>
    rhs
    rw [nunatak.party.Party.cosign_item, if_neg kind]
    simp only [e₁, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, vget _ _ ham, e₂,
      vget _ _ hbh]
  unfold answeredOut at E T
  rw [show (itemOf i).kind = i.kind.val from rfl, show (itemOf i).body = bytes i.body.val from rfl,
    show (itemOf i).pos = i.pos.val from rfl] at E T
  obtain ⟨back, e₃, hback⟩ := vmut _ _ hnm
  have v₁ := hback ({ · with busy := false })
  generalize hv₁ : back { nm with busy := false } = B at v₁
  by_cases d₂ : i.kind = nunatak.party.CLOSE
  · have d₂' : i.kind.val = 2 := by rw [d₂]; unfold nunatak.party.CLOSE; rfl
    rw [if_pos d₂] at head
    rw [if_pos d₂'] at E T
    obtain ⟨r₁, e₄, G⟩ := WP.spec_imp_exists (St.close y₂.key bh state i.body.deref hB.link)
    rw [ifMatches, if_pos mt, lg, deref_val] at G
    unfold closeOut at E T
    generalize notice (N₁.linkAt O.mac p t.val) "close" log (bytes i.body.val) = res at E T G
    rcases r₁ with _ | e <;> rcases res with e' | _ <;> simp only [Gives] at G
    · simp only [e₄, e₃, bind_tc_ok, Std.uncurry_apply_pair, hv₁] at head
      obtain ⟨m₁, l₁⟩ := h₂.base.marks.mark (x' := { x with nonces := B }) lt _root_.id (fun _ => false)
        (by rw [v₁, na]; rfl) rfl
      exact ⟨_, _, _, _, _, _, head, E, by simpa using nm₁, ⟨l₁, rfl⟩, ⟨rfl, by simpa using ha₁⟩,
        ⟨z₁, h₂.marked l₁ (by simp only [upd_party, flag_party]; exact m₁) (by simp) (by simp)
          (kp _ _ _ (.refl r) ⟨rfl, rfl, rfl⟩ rfl) (by simpa [Note.free] using h₂.note), fl⟩, T, by simp [Gives]⟩
    · subst G
      obtain ⟨x', e₅, F⟩ := drop_after (x₀ := x) (N₀ := N) (out := out) (e := e) (N' := N₁.upd p (·.drop t.val)) t h₂
        ⟨.refl x, rfl⟩ rg lt fl ha₁ (by simp) ⟨rfl, nm₁⟩ rfl (.refl st none) T
      simp only [e₄, e₅, bind_tc_ok, Std.uncurry_apply_pair] at head
      exact ⟨_, _, _, _, _, _, head, E, F⟩
  have d₂' : ¬ i.kind.val = 2 := fun e => d₂ ((kind_eq _ _).2 (by unfold nunatak.party.CLOSE; exact e))
  rw [if_neg d₂] at head
  rw [if_neg d₂'] at E T
  by_cases d₁ : i.kind = nunatak.party.OPEN
  swap
  · have d₁' : i.kind.val ≠ 1 := fun e => d₁ ((kind_eq _ _).2 (by unfold nunatak.party.OPEN; exact e))
    rw [if_pos (by simpa using d₁)] at head
    rw [if_pos d₁'] at E T
    obtain ⟨x', e₅, F⟩ := drop_after (x₀ := x) (N₀ := N) (out := out) (e := .Malformed) (N' := N₁.upd p (·.drop t.val)) t h₂
      ⟨.refl x, rfl⟩ rg lt fl ha₁ (by simp) ⟨rfl, nm₁⟩ rfl (.refl st none) T
    simp only [e₅, bind_tc_ok, Std.uncurry_apply_pair] at head
    exact ⟨_, _, _, _, _, _, head, E, F⟩
  have d₁' : ¬ i.kind.val ≠ 1 := not_not.2 (by rw [d₁]; unfold nunatak.party.OPEN; rfl)
  rw [if_neg (by simp [d₁])] at head
  rw [if_neg d₁'] at E T
  have spent : (N₁.party p).spent t.val = nm.spent := (Marked.mark h₂.base.marks.1 ham hnm).1
  simp only [vget _ _ hnm, bind_tc_ok] at head
  by_cases d₀ : nm.spent = true
  · rw [if_pos d₀] at head
    rw [if_pos (spent ▸ d₀)] at E T
    obtain ⟨x', e₅, F⟩ := drop_after (x₀ := x) (N₀ := N) (out := out) (e := .Used) (N' := N₁.upd p (·.drop t.val)) t h₂
      ⟨.refl x, rfl⟩ rg lt fl ha₁ (by simp) ⟨rfl, nm₁⟩ rfl (.refl st none) T
    simp only [e₅, bind_tc_ok, Std.uncurry_apply_pair] at head
    exact ⟨_, _, _, _, _, _, head, E, F⟩
  rw [if_neg d₀] at head
  rw [if_neg (spent ▸ d₀)] at E T
  obtain ⟨back₁, e₄, hback₁⟩ := vmut B am.nonce (a := { nm with busy := false }) (by
    rw [v₁, List.getElem?_modify, hnm]; simp)
  have v₂ := hback₁ ({ · with spent := true })
  generalize hv₂ : back₁ { ({ nm with busy := false } : nunatak.party.NonceMark) with spent := true } = D at v₂
  obtain ⟨m₁, l₁⟩ := h₂.base.marks.drop (x' := { x with nonces := D }) lt
    (by rw [v₂, v₁, dropIn, na, List.modify_modify_eq]; rfl) rfl
  have h₃ := h₂.marked (N' := N₁.upd p (·.drop t.val)) l₁ (by rw [upd_party]; exact m₁) rfl rfl (.refl st none)
    (by rw [upd_party]; exact h₂.note)
  simp only [e₃, e₄, bind_tc_ok, Std.uncurry_apply_pair, hv₁, hv₂] at head
  have fail (e : Abort) (N' : Notes) (st' : MState) (a₁ : N'.party p = (N₁.party p).drop t.val) (a₂ : N'.names = N₁.names)
      (a₃ : N'.link = N₁.link) (a₄ : N'.approvals = N₁.approvals) (kp : Keeps st st' none)
      (T : Ends p (N'.party p) N.names st') := drop_after (x₀ := x) (N₀ := N) (out := out) (e := e) (N' := N') (k := k)
    (a := a) t h₃ ⟨l₁, rfl⟩ (l₁.ranges rg) lt fl (a₄ ▸ ha₁) (by rw [a₁, upd_party, drop_drop]) ⟨a₂, nm₁⟩ a₃ kp T
  have send (kind : U8) (msg : alloc.vec.Vec U8) (l : msg.val.length ≤ 7004) : ∃ v out',
      nunatak.party.make_item kind i.pos msg.deref = ok v ∧ alloc.vec.Vec.push out v = ok out' ∧
      out'.val.map (bytes ·.val) = out.val.map (bytes ·.val) ++ [item (byte kind) i.pos.val (bytes msg.val)] := by
    obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (make_item_spec kind i.pos msg.deref
      (by rw [deref_val]; exact (small w (by omega)).le))
    obtain ⟨out', e', h'⟩ := vpush out v (small w (by omega))
    exact ⟨v, out', e, e', by rw [h', List.map_append, List.map_singleton, hv, deref_val]⟩
  by_cases d₃ : (y₂.released || a.released) = true
  · rw [if_pos d₃] at head
    rw [if_pos (rel₁ ▸ d₃)] at E T
    obtain ⟨r₁, e₅, G⟩ := WP.spec_imp_exists (St.skip y₂.key bh state i.body.deref hB.link (by rw [← bytes_length, lg]; exact short))
    rw [ifMatches, if_pos mt, lg, deref_val] at G
    unfold skipOut at E T
    generalize hs : skipOf (N₁.linkAt O.mac p t.val) log (bytes i.body.val) = res at E T G
    rcases r₁ with msg | e <;> rcases res with e' | b' <;> simp only [Gives] at G
    · subst G
      have l := skipOf_ok hs
      obtain ⟨v, out', e₆, e₇, h₇⟩ := send nunatak.party.SKIP msg (by rw [bytes_length] at l; omega)
      simp only [e₅, wiped_new, wiped_read, e₆, e₇, bind_tc_ok] at head
      refine ⟨_, _, _, _, _, _, head, E, by simpa using nm₁, ⟨l₁, rfl⟩, ⟨rfl, by simpa using ha₁⟩,
        ⟨z₁, h₃.marked (.refl _) (by simpa using m₁) (by simp) (by simp)
          (kp _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl) (by simpa using h₃.note), fl⟩, T, ?_, by simp,
        by simp [item_length, l]⟩
      rw [h₇]; unfold nunatak.party.SKIP; rfl
    · subst G
      obtain ⟨x', e₆, F⟩ := fail e (N₁.upd p (·.drop t.val)) st (by simp) rfl rfl rfl (.refl st none) T
      simp only [e₅, e₆, bind_tc_ok, Std.uncurry_apply_pair] at head
      exact ⟨_, _, _, _, _, _, head, E, F⟩
  rw [if_neg d₃] at head
  rw [if_neg (rel₁ ▸ d₃)] at E T
  obtain ⟨r₁, e₅, G⟩ := WP.spec_imp_exists (St.test y₂.key bh state i.body.deref log ch hK hB A short)
  rw [ifMatches, if_pos mt, deref_val] at G
  unfold testOut at E T
  dsimp only at E T
  generalize hs : step4 (K.at r n) (N₁.linkAt O.mac p t.val) log ch (bytes i.body.val) = res at E T G
  rcases r₁ with ⟨pass, msg⟩ | e <;> rcases res with e' | ⟨pass', b'⟩ <;> simp only [Gives] at G
  · obtain ⟨rfl, rfl⟩ := G
    have l := step4_ok hs
    cases pass
    · obtain ⟨v, out', e₆, e₇, h₇⟩ := send nunatak.party.REJECT msg (by rwa [bytes_length] at l)
      simp only [e₅, wiped_new, wiped_read, e₆, e₇, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false] at head E T
      refine ⟨_, _, _, _, _, _, head, E, by simpa using nm₁, ⟨l₁, rfl⟩, ⟨rfl, by simpa using ha₁⟩,
        ⟨z₁, h₃.marked (.refl _) (by simpa using m₁) (by simp) (by simp)
          (kp _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl) (by simpa using h₃.note), fl⟩, T, ?_, by simp,
        by simp only [List.mem_singleton, forall_eq, item_length]; omega⟩
      rw [h₇]; unfold nunatak.party.REJECT; rfl
    · obtain ⟨v, out', e₆, e₇, h₇⟩ := send nunatak.party.RELEASE msg (by rwa [bytes_length] at l)
      simp only [e₅, wiped_new, wiped_read, e₆, e₇, bind_tc_ok, Std.uncurry_apply_pair, if_true] at head E T
      have m₂ : Marks { x with nonces := D } (((N₁.party p).drop t.val).inSession ({ · with released := true })) := m₁
      have kp' := kp { r with sent4 := some (message4 K r n ch ((read3 (bytes i.body.val)).getD 0)) }
        ((n.spend 1).serve 1 none) (entry (peer n 1) K n r z.msg) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl
      refine ⟨_, _, _, _, _, _, head, E, by simpa using nm₁, ⟨l₁, rfl⟩, ⟨rfl, ?_⟩,
        ⟨{ z₁ with released := true }, h₃.keep (.refl _) (by simpa using m₂) (by simp) (by simp) kp'
          (by have := h₃.note; simp only [upd_party] at this; simp [Note.inSession, this]) rfl ⟨rfl, rfl, rfl⟩ rfl
          (h₃.steps_keep (.refl _) (by simpa using m₂) (by simp) kp' fun _ _ _ _ => by simp), fl⟩, T, ?_, by simp,
        by simp only [List.mem_singleton, forall_eq, item_length]; omega⟩
      · simp only [seal_approvals, releasing, update_self, heard_approvals, upd_approvals, List.getElem?_modify, ha₁]
        simp [noted]
      · rw [h₇]; unfold nunatak.party.RELEASE; rfl
  · subst G
    obtain ⟨x', e₆, F⟩ := fail e _ _ (by simp [drop_drop]) (by simp) (by simp) (by simp)
      (by dsimp only; split; exacts [.endSession st p none, .refl st none]) T
    simp only [e₅, e₆, bind_tc_ok, Std.uncurry_apply_pair] at head
    exact ⟨_, _, _, _, _, _, head, E, F⟩

theorem cosign_item_after [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (i : nunatak.party.Item)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) (ho : out.val.length ≤ 2 ^ 41) :
    ∃ r x' y' a' out' o, nunatak.party.Party.cosign_item x y a i out = ok (r, x', y', a', out') ∧
      sem (alone K) (cosignItem O.mac c p k (itemOf i)) N st = pure o ∧ After O K p k x a out N o r x' y' a' out' := by
  by_cases kind : i.kind = nunatak.party.START
  · obtain ⟨r, x', y', out', o, e, E, F⟩ := answer_item_after w R c i out h s ha ho
    refine ⟨r, x', y', a, out', o, ?_, (cosignItem_start _ _ _ (by
      rw [show (itemOf i).kind = i.kind.val from rfl, kind]; unfold nunatak.party.START; rfl)).trans E, F⟩
    rw [nunatak.party.Party.cosign_item, if_pos kind]
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  have k0 : (itemOf i).kind ≠ 0 := fun e => kind ((kind_eq _ _).2 (by unfold nunatak.party.START; exact e))
  have len := h.session.steps.length_eq
  obtain ⟨⟨r₁, y₁⟩, e₁, f₁⟩ := WP.spec_imp_exists (take_step_spec y i.pos)
  by_cases lp : i.pos.val < y.steps.val.length
  swap
  · simp only [lp, dif_neg, not_false_eq_true] at f₁
    obtain ⟨rfl, rfl⟩ := f₁
    refine ⟨_, _, _, _, _, _, ?_, cosignItem_absent _ _ _ k0 (by
      simp only [Note.steps, h.note, Option.elim]; exact List.getElem?_eq_none (len ▸ Nat.le_of_not_lt lp)), .refused h s ha⟩
    rw [nunatak.party.Party.cosign_item, if_neg kind]
    simp only [e₁, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_eq]
  simp only [lp, dif_pos] at f₁
  obtain ⟨rfl, f₂, f₃⟩ := f₁
  have h₁ := h.take f₂ f₃
  have lz : i.pos.val < z.steps.length := len ▸ lp
  have rel : StepRel K p x N st z.msg y.steps.val[i.pos.val] z.steps[i.pos.val] :=
    (List.forall₂_iff_get.1 h.session.steps).2 _ lp lz
  have hu : z.steps[i.pos.val]? = some z.steps[i.pos.val] := List.getElem?_eq_getElem lz
  generalize y.steps.val[i.pos.val] = v at e₁ rel
  generalize z.steps[i.pos.val] = u at hu rel
  have at' := rel.attempt
  have fl₀ := sound_in h s
  have fl : ∀ u ∈ z.steps.set i.pos.val .done, ∀ v ∈ u.attempt, v < x.attempts.val.length := fun u hu v hv => by
    rcases List.mem_or_eq_of_mem_set hu with hu | rfl
    exacts [fl₀ u hu v hv, by cases hv]
  have other (d : ∀ t log, u ≠ .answered t log) := cosignItem_other (alone K) O.mac c (N := N) (st := st) (p := p) (k := k)
    (i := itemOf i) k0 (by simp only [Note.steps, h.note, Option.elim]; exact hu) d
  have wrong (t : Usize) (ht : u.attempt = some t.val) (d : ∀ t log, u ≠ .answered t log)
      (e : nunatak.party.Party.cosign_item x y a i out = (do
        let (e, x') ← nunatak.party.Party.drop_nonce x t .Order
        ok (.Err e, x', y₁, a, out))) :
      ∃ r x' y' a' out' o, nunatak.party.Party.cosign_item x y a i out = ok (r, x', y', a', out') ∧
        sem (alone K) (cosignItem O.mac c p k (itemOf i)) N st = pure o ∧ After O K p k x a out N o r x' y' a' out' := by
    obtain ⟨x', e₂, F⟩ := drop_after (x₀ := x) (N₀ := N) (out := out) (e := .Order) (k := k) (a := a)
      (N' := N.upd p fun y => (y.onSteps (·.set i.pos.val .done)).dropStage u) t h₁ ⟨.refl x, rfl⟩ (h.base.ranges s)
      (fl₀ u (List.mem_of_getElem? hu) _ ht) fl ha (by simp [Note.dropStage, ht]) ⟨rfl, rfl⟩ rfl (.refl st none)
      (by rw [upd_party]; exact other_ends s h.note hu)
    exact ⟨_, _, _, _, _, _, by simp only [e, e₂, bind_tc_ok, Std.uncurry_apply_pair], other d, F⟩
  cases v with
  | Answered t state =>
    cases u with
    | answered t' log => cases at'; exact answered_after w R c i out h s ha ho kind e₁ h₁ hu rel
    | _ => obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, _, H⟩ := rel; exact H.elim
  | Started t state =>
    refine wrong t at'.symm (fun _ _ e => ?_) (by
      rw [nunatak.party.Party.cosign_item, if_neg kind]
      simp only [e₁, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        nunatak.party.Party.drop_step])
    subst e; obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, _, H⟩ := rel; exact H.elim
  | Opened t state =>
    refine wrong t at'.symm (fun _ _ e => ?_) (by
      rw [nunatak.party.Party.cosign_item, if_neg kind]
      simp only [e₁, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        nunatak.party.Party.drop_step])
    subst e; obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, _, H⟩ := rel; exact H.elim
  | Done =>
    obtain rfl : u = .done := by cases u <;> first | rfl | cases at'
    refine ⟨.Err .Order, x, y₁, a, out, _, ?_, other (fun _ _ e => by cases e), rfl, ⟨.refl x, rfl⟩, ⟨rfl, ha⟩, ⟨_, h₁, fl⟩,
      (by simp only [Settled, upd_party]; exact other_ends s h.note hu), rfl⟩
    rw [nunatak.party.Party.cosign_item, if_neg kind]
    simp only [e₁, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      nunatak.party.Party.drop_step]

end Refine.Nunatak.Second
