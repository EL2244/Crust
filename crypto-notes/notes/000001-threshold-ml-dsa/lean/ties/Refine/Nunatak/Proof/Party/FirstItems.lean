import Refine.Nunatak.Proof.Party.FirstStart
/-! # E₁ takes the items of E₂'s reply -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {y y' y₁ : nunatak.party.Signing} {z z' : Session}
  {N N' : Notes} {st st' : MState} {pos : ℕ} {u : Stage}
/-- After an item: the party is related to the outcome's notes and state, and these are fine. -/
def Went (O : Oracles) (K : Keys) (p : Party) (x x' : nunatak.party.Party) (y' : nunatak.party.Signing) {α : Type}
    (o : Outcome α) : Prop := Like x x' ∧ Fine p o ∧ ∃ z', Mid O K p x' y' z' o.1.2 o.2
theorem Went.after {α β : Type} {o : Outcome α} (h : Went O K p x x' y' o) (f : α → Except Abort β) :
    Went O K p x x' y' (o.after f) := ⟨h.1, h.2.1.after f, h.2.2⟩
/-- The marks of one nonce move, and the steps stay. -/
theorem Mid.remark (h : Mid O K p x y z N st) (l : Like x x') {f : Note → Note} {N₁ : Notes} (a : N₁.party p = N.party p)
    (b : N₁.names = N.names) (c : N₁.link = N.link) (m : Marks x' (f (N.party p))) (s : (f (N.party p)).session = some z)
    (kp : Keeps st st' none) : Mid O K p x' y z (N₁.upd p f) st' :=
  have m' : Marks x' ((N₁.upd p f).party p) := by rw [upd_party, a]; exact m
  h.keep l m' b c kp (by rw [upd_party, a]; exact s) rfl ⟨rfl, rfl, rfl⟩ h.session.notes.2.2.2.1
    (h.steps_keep l m' b kp fun _ _ _ _ => by simp)
theorem Mid.renote (h : Mid O K p x y z N st) {N₁ : Notes} (a : N₁.party p = N.party p) (b : N₁.names = N.names)
    (c : N₁.link = N.link) (kp : Keeps st st' none) : Mid O K p x y z N₁ st' :=
  have m' : Marks x (N₁.party p) := a ▸ h.base.marks
  h.keep (.refl x) m' b c kp (a ▸ h.note) rfl ⟨rfl, rfl, rfl⟩ h.session.notes.2.2.2.1
    (h.steps_keep (.refl x) m' b kp fun _ _ _ _ => by simp)
/-- A failed step drops its nonce. -/
theorem drop_mid (h : Mid O K p x y z N st) (rg : Ranges x) (t : Usize) (lt : t.val < x.attempts.val.length) (e : Abort)
    {N₁ : Notes} (a : N₁.party p = N.party p) (b : N₁.names = N.names) (c : N₁.link = N.link) (kp : Keeps st st' none) :
    nunatak.party.Party.drop_nonce x t e ⦃ e' x' => e' = e ∧ Like x x' ∧ Mid O K p x' y z (N₁.upd p (·.drop t.val)) st' ⦄ :=
  WP.spec_mono (drop_nonce_spec x t e rg lt) fun _ ⟨u, v, w⟩ =>
    have := h.base.marks.drop lt v w
    ⟨u, this.2, h.remark this.2 a b c this.1 h.note kp⟩
theorem Marks.spent {n : Note} (h : Marks x n) {t : ℕ} (lt : t < x.attempts.val.length)
    (ln : x.attempts.val[t].nonce.val < x.nonces.val.length) : n.spent t = x.nonces.val[x.attempts.val[t].nonce.val].spent := by
  have e : n.nonces = _ := (congrArg (·.2.1) h.1).symm
  simp [Note.spent, h.get (List.getElem?_eq_getElem lt), e, marks, ln]
theorem keeps_if (c : Prop) [Decidable c] (st : MState) (p : Party) : Keeps st (if c then st.endSession p else st) none := by
  split
  exacts [.endSession st p none, .refl st none]
/-- What a taken step gives: its attempt, placed in the model, where the party is E₁. -/
theorem Mid.stepAt (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) {s} (hs : y.steps.val[pos]? = some s)
    (hu : z.steps[pos]? = some u) {t : ℕ} (ht : u.attempt = some t) : ∃ m r k i, Placed p (N.party p) N.names st t m r k i ∧
      t < x.attempts.val.length ∧ IsRoles z.roles k.roles ∧ Flies p u z.msg (N.names.attempt ((N.party p).id t)) r k ∧
      HasStep K s u z.msg ((N.party p).id t).1 x.public.tr r k := by
  obtain ⟨l, -, roles, -⟩ := (S.session z h.note).2.2.2.2 u (List.mem_of_getElem? hu) t ht
  obtain ⟨m, r, k, i, P⟩ := S.placed l
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  refine ⟨m, r, k, i, P, h.base.marks.length.1 ▸ l, Option.some.inj (P.roles.1.symm.trans roles) ▸ P.roles.2.1,
    (S.flight h.note (List.getElem_mem b) ht P).1, ?_⟩
  rcases (List.forall₂_iff_get.1 h.session.steps).2 pos a b with ⟨-, e⟩ | ⟨t', ht', ⟨r', k'⟩, f, H⟩
  · simp only [List.get_eq_getElem] at e; rw [e] at ht; cases ht
  · obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    obtain ⟨rfl, rfl⟩ : r' = r ∧ k' = k := by simpa [P.find, eq_comm] using f
    exact H
theorem step3_length {S L log msg b o v} (h : step3 S L log msg b = .ok (o, v)) : b.length = 3904 ∧ v.length ≤ 8155 := by
  simp only [step3] at h
  split_ifs at h with a <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> exact ⟨not_not.1 a, by simp [← h.2]⟩

variable [nunatak.Ext] {c : Corruption} {m : NonceNote} {r : Protocol.AttemptRec etaMac} {k : Protocol.NonceRec}
/-- The key and the batch for a step of E₁ on attempt t, once its step is taken. -/
theorem ready_first (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) {z₁}
    (h₁ : Mid O K p x y₁ z₁ (N.taken p pos) st) (roles : IsRoles z₁.roles k.roles) (t : Usize)
    (lt : t.val < x.attempts.val.length) (P : Placed p (N.party p) N.names st t.val m r k 0) :
    nunatak.party.Party.session_batch x y₁ x.attempts.val[t.val].batch ⦃ b y₂ => Mid O K p x y₂ z₁ (N.taken p pos) st ∧
      y₂.steps = y₁.steps ∧ HoldsKey 0 (K.at r k) y₂.key ∧ y₂.key.pk = x.public ∧ ∃ (l : b.val < y₂.batches.val.length),
        HoldsBatch 0 (K.at r k) ((N.taken p pos).linkAt O.mac p t.val) y₂.batches.val[b.val].2 ∧
        bytes y₂.batches.val[b.val].2.sid.val = ((N.party p).id t.val).1 ⦄ := by
  have s : Sited p ((N.taken p pos).party p) (N.taken p pos).names st t.val r k 0 :=
    P.sited.like h.base.marks h₁.base.marks (.refl x) lt
  refine WP.spec_mono (session_batch_mid R h₁ (S.caps h.base.marks).1 (List.getElem?_eq_getElem lt) s)
    fun _ ⟨h₂, e, w, hw, a, b⟩ => ?_
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hw
  obtain ⟨c, d⟩ := h₂.holdsKey roles P.roles.2.2.2
  exact ⟨h₂, by rw [← e], c, d, l, a, by simpa using b⟩
theorem matches_of {a : nunatak.online.Attempt} {key : nunatak.online.KeyHeld} {b : nunatak.online.BatchHeld} {sid}
    (e : bytes a.sid.val = sid) (e' : a.tr = x.public.tr) (pk : key.pk = x.public) (s : bytes b.sid.val = sid) :
    Matches a key b := ⟨Std.Array.ext _ _ (bytes_injective (e.trans s.symm)), pk ▸ e'⟩

theorem open_item_spec (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st)
    (pos t : Usize) (state : nunatak.online.Started) {log : Bytes} (hs : y.steps.val[pos.val]? = some (.Started t state))
    (hu : z.steps[pos.val]? = some (.started t.val log))
    (h₁ : Mid O K p x y₁ { z with steps := z.steps.set pos.val .done } (N.taken p pos.val) st) (body : Slice U8) {out l}
    (made : Made out l) (len : l.length < 2 ^ 42) (opened : Bool) :
    nunatak.party.Party.open_item x y₁ pos t state body out opened ⦃ res x' y' out' opened' => ∃ o,
      sem (alone K) (openItem O.mac c p pos.val t.val log (bytes body.val)) (N.taken p pos.val) st = pure o ∧
      Went O K p x x' y' o ∧ Gives res o.1.1 fun _ v => Made out' (l ++ [v.1]) ∧ opened' = (opened || v.2) ⦄ := by
  obtain ⟨m, r, k, i, P, lt, roles, F, -, ⟨sid, tr, short⟩, H⟩ := h.stepAt S hs hu rfl
  obtain rfl : i = 0 := signer_unique P.roles.2.2.2 F.1
  have A : Answers (alone K) (peer k 0) K p (N.taken p pos.val) st t.val r k 0 :=
    .alone (by simpa using P.find) P.roles.2.2.2
  have E := fun u => openItem_eq (mac := O.mac) (c := c) (pos := pos.val) (log := log) (x := bytes body.val) A F.2.1
    (by simpa using F.2.2.1) F.2.2.2 u fun _ _ => received_peer 0 _ _
  have fine := openOut_fine (mac := O.mac) (c := c) (c' := peer k 0) (K := K) (x := bytes body.val) S h.note hu P
  have rg := h.base.ranges S
  have room := room64 w
  have lo := made.length
  have lz := h.session.notes.2.2.2.2
  unfold nunatak.party.Party.open_item
  simp only [wiped_new, wiped_read, bind_tc_ok]
  step as ⟨a, ea⟩
  subst ea
  step with ready_first R h S h₁ roles t lt P as ⟨b, y₂, h₂, ys, hk, pk, lb, hb, bs⟩
  step as ⟨a, ea⟩
  have ra := (rg a (ea ▸ List.getElem_mem _)).2
  step as ⟨n₀, en⟩
  have sp : ((N.taken p pos.val).party p).spent t.val = n₀.spent := by rw [h₁.base.marks.spent lt (ea ▸ ra), en]; simp only [ea]
  split
  · rename_i gone
    step with drop_mid h₂ rg t lt .Used (N₁ := N.taken p pos.val) rfl rfl rfl (.refl st none) as ⟨e'', x', ee', like, h₃⟩
    exact ⟨_, openItem_spent (sp.trans gone), ⟨like, spent_fine S h.note hu rfl _, _, h₃⟩, ee'⟩
  rename_i live
  replace E := E (sp.trans (by simpa using live))
  step as ⟨e₀, bh, ee⟩
  rw [← ee] at hb bs
  have mt := matches_of sid tr pk bs
  step with (steps (K.at r k) _ R.mac).open y₂.key bh state body log z.msg hk hb H (by omega) as ⟨res, g⟩
  rw [ifMatches, if_pos mt] at g
  have na : nonceAt x t.val = a.nonce.val := by rw [nonceAt_eq x lt, ea]
  unfold openOut at E fine
  generalize e3 : step3 (K.at r k) ((N.taken p pos.val).linkAt O.mac p t.val) log z.msg (bytes body.val) = s3 at E fine g
  obtain e | ⟨_ | ⟨ch, hi⟩, v⟩ := s3 <;> obtain (_ | _) | e' := res <;> simp only [Gives] at g
  · subst g
    step with drop_mid h₂ rg t lt e' (N₁ := if (bytes body.val).length = 3904 ∧
      ((N.taken p pos.val).linkAt O.mac p t.val).Sealed "2" log (bytes body.val) then
        (N.taken p pos.val).flag c p t.val "2" (log ++ (bytes body.val).take 3872) else N.taken p pos.val)
      (by split <;> simp) (by split <;> simp) (by split <;> simp) (keeps_if (e' = .Tag) st p) as ⟨e'', x', ee', like, h₃⟩
    exact ⟨_, E, ⟨like, fine, _, h₃⟩, ee'⟩
  · rename_i close
    have lc : close.val.length ≤ 8155 := by have := (step3_length e3).2; rwa [← g, bytes_length] at this
    step with vec_change x.nonces a.nonce ra as ⟨nm, back, _, e₁⟩
    step with make_item_spec _ pos close.deref (by rw [deref_val]; omega) as ⟨item', ei⟩
    have li : item'.val.length < 2 ^ 14 := by have := congrArg List.length ei; simp [item] at this; omega
    step with alloc.vec.Vec.push_spec out item' (by omega) as ⟨out', eo⟩
    obtain ⟨m₁, like⟩ := h₂.base.marks.mark (x' := { x with nonces := back { nm with busy := false } }) lt id (fun _ => false)
      (by rw [e₁ ({ · with busy := false }), na]; rfl) rfl
    refine ⟨_, E, ⟨like, fine, { z with steps := z.steps.set pos.val .done }, ?_⟩, ?_, by simp⟩
    · apply h₂.remark like (f := (·.free t.val)) (m := m₁) (s := h₂.note)
      case kp => exact Keeps.put A.find (r' := { r with closed := true }) (k' := k.serve 0 none) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ _ _ fun _ => rfl
      all_goals simp
    · have := made.push eo li
      rwa [ei, deref_val, g, show byte nunatak.party.CLOSE = 2 by unfold nunatak.party.CLOSE; rfl] at this
  · rename_i next msg
    obtain ⟨g, ho, mo⟩ := g
    have lc : msg.val.length ≤ 8155 := by have := (step3_length e3).2; rwa [← g, bytes_length] at this
    have lp : pos.val < y₂.steps.val.length := by
      have := h₂.session.steps.length_eq
      have := (List.getElem?_eq_some_iff.1 hu).1
      simp only [List.length_set] at *; omega
    step with vec_change x.nonces a.nonce ra as ⟨nm, back, _, e₁⟩
    replace e₁ := e₁ ({ · with spent := true })
    generalize back _ = v₁ at *
    have lv : a.nonce.val < v₁.val.length := by rw [e₁]; simpa using ra
    step with vec_change v₁ a.nonce lv as ⟨nm', back', _, e₂⟩
    replace e₂ := e₂ ({ · with busy := false })
    step with vec_change y₂.steps pos lp as ⟨s, back'', _, e₃⟩
    replace e₃ := e₃ fun _ => .Opened t next
    step with make_item_spec _ pos msg.deref (by rw [deref_val]; omega) as ⟨item', ei⟩
    have li : item'.val.length < 2 ^ 14 := by have := congrArg List.length ei; simp [item] at this; omega
    step with alloc.vec.Vec.push_spec out item' (by omega) as ⟨out', eo⟩
    obtain ⟨m₁, like⟩ := h₂.base.marks.drop (x' := { x with nonces := back' { nm' with busy := false } }) lt
      (by rw [e₂, e₁, List.modify_modify_eq, dropIn, na]; rfl) rfl
    refine ⟨_, E, ⟨like, fine, { z with steps := z.steps.set pos.val (.opened t.val (log ++ bytes body.val ++ v) hi) }, ?_⟩,
      ?_, by simp⟩
    · have kp := Keeps.put A.find (r' := { r with
          challenge := update r.challenge 0 (some ch), topHeard := some hi,
          sent3 := some ((K.at r k).v ch.2.2 0, proverTag r ch.2.2 0) }) (k' := k.spend 0)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
        (if (peer k 0).role k.roles = 2 then entry (peer k 0) K k r z.msg else []) (some _) fun e => (e rfl).elim
      refine (fun (N' : Notes) (m₄ : Marks _ (N'.party p)) (names : N'.names = N.names) (link : N'.link = N.link)
        (id' : (N'.party p).id t.val = (N.party p).id t.val) (note : (N'.party p).session =
          some { z with steps := z.steps.set pos.val (.opened t.val (log ++ bytes body.val ++ v) hi) }) =>
          (?_ : Mid O K p _ _ _ N' _)) _
        (by simp only [upd_party, seal_party, flag_party] at m₁ ⊢; exact m₁) (by simp) (by simp) (by simp)
        (by simp [Note.onSteps, Note.inSession, Note.drop, h.note])
      refine h₂.keep like m₄ names link kp note rfl ⟨rfl, rfl, rfl⟩ h₂.session.notes.2.2.2.1 ?_
      show List.Forall₂ _ (back'' (.Opened t next)).val (z.steps.set _ _)
      rw [e₃, show z.steps.set pos.val (.opened t.val (log ++ bytes body.val ++ v) hi) =
        (z.steps.set pos.val .done).set pos.val (.opened t.val (log ++ bytes body.val ++ v) hi) by rw [List.set_set], show y₂.steps.val.modify pos.val (fun _ => .Opened t next) =
        y₂.steps.val.set pos.val (.Opened t next) from (List.set_eq_modify _ _ _).symm]
      refine forall₂_set (h₂.steps_keep like m₄ names kp
        fun w hw t' ht' e => ?_) _ (.inr ⟨t.val, rfl, ?_⟩)
      · obtain ⟨-, -, once, -, fl⟩ := S.session z h.note
        rcases mem_set_other once hu rfl hw with rfl | ⟨a₁, a₂⟩
        · cases ht'
        · simp only [upd_party, upd_names, Option.some.injEq] at e
          exact a₂ (S.attempt_inj (h.base.marks.length.1 ▸ lt) (fl w a₁ t' ht').1 e ▸ ht')
      · rw [names, id']
        simp only [upd_party, upd_names, onSteps_id]
        refine ⟨_, find_put P.find rfl, rfl, ⟨by rw [mo.1, bs], by rw [mo.2, pk], ?_⟩, ch, by simp, ?_⟩
        · have := step3_length e3
          simp only [List.length_append]; omega
        · apply IsOpened.same (x := ho)
          exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
    · have := made.push eo li
      rwa [ei, deref_val, g, show byte nunatak.party.OPEN = 1 by unfold nunatak.party.OPEN; rfl] at this

/-- Step 5 on a release or a reject, up to the test of the item's kind. -/
theorem finish_part (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) (t : Usize)
    (state : nunatak.online.Opened) {log hi} (hs : y.steps.val[pos]? = some (.Opened t state))
    (hu : z.steps[pos]? = some (.opened t.val log hi))
    (h₁ : Mid O K p x y₁ { z with steps := z.steps.set pos .done } (N.taken p pos) st) (body : Slice U8) {β : Type}
    (f : nunatak.party.Signing → core.result.Result (Option (alloc.vec.Vec U8)) Abort → Result β) (post : β → Prop)
    (yes : ∀ y₂ g o, sem (alone K) (finishItem O.mac c p t.val log hi (bytes body.val)) (N.taken p pos) st = pure o →
      Went O K p x x y₂ o → o.1.1 = .ok (g.map (bytes ·.val)) → f y₂ (.Ok g) ⦃ post ⦄)
    (no : ∀ y₂ e o, sem (alone K) (finishItem O.mac c p t.val log hi (bytes body.val)) (N.taken p pos) st = pure o →
      o.1.1 = .error e → nunatak.party.Party.drop_nonce x t e ⦃ e' x' => e' = e ∧ Went O K p x x' y₂ o ⦄ →
      f y₂ (.Err e) ⦃ post ⦄) :
    (do let a ← x.attempts.index_usize t
        let (b, y₂) ← nunatak.party.Party.session_batch x y₁ a.batch
        let (_, bh) ← y₂.batches.index_usize b
        let r ← nunatak.online.finish y₂.key bh state body
        f y₂ r) ⦃ post ⦄ := by
  obtain ⟨m, r, k, i, P, lt, roles, F, -, ⟨sid, tr, short⟩, ch, hc, H⟩ := h.stepAt S hs hu rfl
  obtain rfl : i = 0 := signer_unique P.roles.2.2.2 F.1
  have A : Answers (alone K) (peer k 0) K p (N.taken p pos) st t.val r k 0 := .alone (by simpa using P.find) P.roles.2.2.2
  have E := finishItem_eq (mac := O.mac) (c := c) (log := log) (x := bytes body.val) A F.2.1 hc F.2.2.2.1
    (by simpa using F.2.2.2.2.1) F.2.2.2.2.2 (fun _ _ _ => received_peer 0 _ _) fun _ _ _ _ _ => received_peer 0 _ _
  have fine := finishOut_fine (mac := O.mac) (c := c) (K := K) (x := bytes body.val) (msg := z.msg) (ch := ch) S h.note hu P
  have lz := h.session.notes.2.2.2.2
  step as ⟨a, ea⟩
  subst ea
  step with ready_first R h S h₁ roles t lt P as ⟨b, y₂, h₂, ys, hk, pk, lb, hb, bs⟩
  step as ⟨e₀, bh, ee⟩
  rw [← ee] at hb bs
  step with (steps (K.at r k) _ R.mac).finish y₂.key bh state body log z.msg ch hi hk hb H (by omega) as ⟨res, g⟩
  rw [ifMatches, if_pos (matches_of sid tr pk bs)] at g
  unfold finishOut at E fine
  generalize step5 (K.at r k) ((N.taken p pos).linkAt O.mac p t.val) log z.msg ch hi (bytes body.val) = s5 at E fine g
  obtain e | v := s5 <;> obtain g' | e' := res <;> simp only [Gives] at g
  · subst g
    refine no y₂ e' _ E rfl (WP.spec_mono (drop_mid h₂ (h.base.ranges S) t lt e' ?_ ?_ ?_ (keeps_if _ st p))
      fun _ ⟨a, b, c⟩ => ⟨a, b, fine, _, c⟩) <;> split <;> simp
  · refine yes y₂ g' _ E ⟨.refl x, fine, _, h₂.renote (by simp) (by simp) (by simp) ?_⟩ (by rw [g])
    exact Keeps.put A.find (k' := k.serve 0 none) (.refl r) ⟨rfl, rfl, rfl⟩ _ _ fun _ => rfl
theorem skipped_part (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) (t : Usize)
    (state : nunatak.online.Opened) {log hi} (hs : y.steps.val[pos]? = some (.Opened t state))
    (hu : z.steps[pos]? = some (.opened t.val log hi))
    (h₁ : Mid O K p x y₁ { z with steps := z.steps.set pos .done } (N.taken p pos) st) (body : Slice U8) {β : Type}
    (f : nunatak.party.Signing → core.result.Result Unit Abort → Result β) (post : β → Prop)
    (yes : ∀ y₂ o, sem (alone K) (do receive O.mac c p t.val "skip" 32 log (bytes body.val)
                                     let _ ← ask (.step5 (← index p t.val) none)) (N.taken p pos) st = pure o →
      Went O K p x x y₂ o → o.1.1 = .ok () → f y₂ (.Ok ()) ⦃ post ⦄)
    (no : ∀ y₂ e o, sem (alone K) (do receive O.mac c p t.val "skip" 32 log (bytes body.val)
                                      let _ ← ask (.step5 (← index p t.val) none)) (N.taken p pos) st = pure o →
      o.1.1 = .error e → nunatak.party.Party.drop_nonce x t e ⦃ e' x' => e' = e ∧ Went O K p x x' y₂ o ⦄ →
      f y₂ (.Err e) ⦃ post ⦄) :
    (do let a ← x.attempts.index_usize t
        let (b, y₂) ← nunatak.party.Party.session_batch x y₁ a.batch
        let (_, bh) ← y₂.batches.index_usize b
        let r ← nunatak.online.skipped y₂.key bh state body
        f y₂ r) ⦃ post ⦄ := by
  obtain ⟨m, r, k, i, P, lt, roles, F, -, ⟨sid, tr, short⟩, ch, hc, H⟩ := h.stepAt S hs hu rfl
  obtain rfl : i = 0 := signer_unique P.roles.2.2.2 F.1
  have A : Answers (alone K) (peer k 0) K p (N.taken p pos) st t.val r k 0 := .alone (by simpa using P.find) P.roles.2.2.2
  have E := skipped_eq (mac := O.mac) (c := c) (log := log) (x := bytes body.val) A F.2.1 hc F.2.2.2.1
    (by simpa using F.2.2.2.2.1) F.2.2.2.2.2 fun _ => received_peer 0 _ _
  have fine := skippedOut_fine (mac := O.mac) (c := c) (x := bytes body.val) S h.note hu P
  step as ⟨a, ea⟩
  subst ea
  step with ready_first R h S h₁ roles t lt P as ⟨b, y₂, h₂, ys, hk, pk, lb, hb, bs⟩
  step as ⟨e₀, bh, ee⟩
  rw [← ee] at hb bs
  step with (steps (K.at r k) _ R.mac).skipped y₂.key bh state body hb.link as ⟨res, g⟩
  rw [ifMatches, if_pos (matches_of sid tr pk bs), H.1.1] at g
  unfold skippedOut at E fine
  generalize notice ((N.taken p pos).linkAt O.mac p t.val) "skip" log (bytes body.val) = s5 at E fine g
  obtain e | v := s5 <;> obtain g' | e' := res <;> simp only [Gives] at g
  · subst g
    exact no y₂ e' _ E rfl (WP.spec_mono (drop_mid h₂ (h.base.ranges S) t lt e' rfl rfl rfl (.refl st none))
      fun _ ⟨a, b, c⟩ => ⟨a, b, fine, _, c⟩)
  · refine yes y₂ _ E ⟨.refl x, fine, _, h₂.renote (by simp) (by simp) (by simp) ?_⟩ rfl
    exact Keeps.put A.find (k' := k.serve 0 none) (.refl r) ⟨rfl, rfl, rfl⟩ _ _ fun _ => rfl
/-- An item of a kind that does not fit its step drops the step. -/
theorem wrong_part (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) {s} (hs : y.steps.val[pos]? = some s)
    (hu : z.steps[pos]? = some u) (h₁ : Mid O K p x y₁ { z with steps := z.steps.set pos .done } (N.taken p pos) st)
    {α : Type} : nunatak.party.Party.drop_step x s .Order ⦃ e x' => e = .Order ∧
      Went O K p x x' y₁ (α := α) ((.error .Order, (N.taken p pos).upd p (·.dropStage u)), st) ⦄ := by
  have a : Step.attempt s = u.attempt := by
    obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact StepRel.attempt ((List.forall₂_iff_get.1 h.session.steps).2 pos a b)
  have lt : ∀ t ∈ u.attempt, t < x.attempts.val.length := fun t ht =>
    h.base.marks.length.1 ▸ ((S.session z h.note).2.2.2.2 u (List.mem_of_getElem? hu) t ht).1
  refine WP.spec_mono (drop_step_spec x s .Order (h.base.ranges S) (a ▸ lt)) fun ⟨e, x'⟩ ⟨e₁, e₂, e₃⟩ => ⟨e₁, ?_⟩
  have m : Marks x' (((N.taken p pos).party p).dropStage u) ∧ Like x x' := by
    rw [a] at e₂; unfold Note.dropStage
    cases o : u.attempt with
    | none =>
      obtain rfl : x' = x := by rw [← e₃]; simp only [o, Option.elim] at e₂; rw [← vec_ext e₂]
      exact ⟨h₁.base.marks, .refl _⟩
    | some t => rw [o] at e₂; exact h₁.base.marks.drop (lt t o) e₂ e₃
  exact ⟨m.2, taken_ends S h.note hu rfl rfl, _,
    h₁.remark (f := (·.dropStage u)) m.2 rfl rfl rfl m.1 (by unfold Note.dropStage; cases u.attempt <;> exact h₁.note) (.refl st none)⟩

/-- What an item adds to the items to send, to the flag and to the signature. -/
def Added (out' : alloc.vec.Vec (alloc.vec.Vec U8)) (l : List Bytes) (opened opened' : Bool)
    (sig sig' : Option (alloc.vec.Vec U8)) (v : List Bytes × Bool × Option Bytes) : Prop :=
  Made out' (l ++ v.1) ∧ v.1.length ≤ 1 ∧ opened' = (opened || v.2.1) ∧
    sig'.map (bytes ·.val) = v.2.2.or (sig.map (bytes ·.val))
theorem signing_item_spec (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st)
    (it : nunatak.party.Item) {out l} (made : Made out l) (len : l.length < 2 ^ 42) (opened : Bool) (sig) :
    nunatak.party.Party.signing_item x y it out opened sig ⦃ res x' y' out' opened' sig' => ∃ o,
      sem (alone K) (signingItem O.mac c p (itemOf it)) N st = pure o ∧ Went O K p x x' y' o ∧
      Gives res o.1.1 fun _ v => Added out' l opened opened' sig sig' v ⦄ := by
  have steps : (N.party p).steps = z.steps := by simp [Note.steps, h.note]
  have same := h.session.steps.length_eq
  unfold nunatak.party.Party.signing_item
  step as ⟨r₀, y₁, e⟩
  split at e
  swap
  · obtain ⟨rfl, rfl⟩ := e
    simp only [res_branch_err, res_back, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, signingItem_none (by rw [steps]; exact List.getElem?_eq_none (by simp [itemOf]; omega)),
      ⟨.refl x, ⟨S.ends, S.ranged⟩, z, h⟩, rfl⟩
  rename_i lp
  obtain ⟨rfl, e₁, e₂⟩ := e
  have h₁ := h.take e₁ e₂
  have hs := List.getElem?_eq_getElem lp
  have hu := List.getElem?_eq_getElem (same ▸ lp : it.pos.val < z.steps.length)
  have rel := (List.forall₂_iff_get.1 h.session.steps).2 _ lp (same ▸ lp)
  simp only [List.get_eq_getElem] at rel
  generalize y.steps.val[it.pos.val] = s at hs rel
  generalize z.steps[it.pos.val] = u at hu rel
  have hu' : (N.party p).steps[(itemOf it).pos]? = some u := steps ▸ hu
  have wrong (k : ¬ Fitting it.kind.val u) : (do
      let (a, x₁) ← nunatak.party.Party.drop_step x s .Order
      ok (core.result.Result.Err a, x₁, y₁, out, opened, sig)) ⦃ res x' y' out' opened' sig' => ∃ o,
        sem (alone K) (signingItem O.mac c p (itemOf it)) N st = pure o ∧ Went O K p x x' y' o ∧
        Gives (α := Unit) res o.1.1 fun _ v => Added out' l opened opened' sig sig' v ⦄ := by
    step with wrong_part h S hs hu h₁ (α := List Bytes × Bool × Option Bytes) as ⟨a, x₁, ea, went⟩
    exact ⟨_, signingItem_wrong hu' k, went, ea⟩
  have shape : (∃ t st log, s = .Started t st ∧ u = .started t.val log) ∨ (∃ t st log hi, s = .Opened t st ∧ u = .opened t.val log hi) ∨
      (∃ t st t' log, s = .Answered t st ∧ u = .answered t' log) ∨ s = .Done ∧ u = .done := by
    rcases rel with e | ⟨t, -, r, -, H⟩
    · exact .inr (.inr (.inr e))
    · cases s <;> cases u <;> simp only [HasStep] at H
      · exact .inl ⟨_, _, _, rfl, by rw [H.1]⟩
      · exact .inr (.inl ⟨_, _, _, _, rfl, by rw [H.1]⟩)
      · exact .inr (.inr (.inl ⟨_, _, _, _, rfl, rfl⟩))
  simp only [res_branch_ok, bind_tc_ok]
  have rel4 : ¬ 4#u8 = nunatak.party.REJECT := by unfold nunatak.party.REJECT; decide
  have rel5 : ¬ 5#u8 = nunatak.party.RELEASE := by unfold nunatak.party.RELEASE; decide
  have is4 : 4#u8 = nunatak.party.RELEASE := by unfold nunatak.party.RELEASE; rfl
  have is5 : 5#u8 = nunatak.party.REJECT := by unfold nunatak.party.REJECT; rfl
  split
  · rename_i kd
    have kind : it.kind.val = 3 := by rw [kd]; rfl
    rcases shape with ⟨t, state, log, rfl, rfl⟩ | ⟨t, state, log, hi, rfl, rfl⟩ | ⟨t, state, t', log, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · step with open_item_spec (c := c) w R h S it.pos t state hs hu h₁ it.body.deref made len opened
        as ⟨res, x', y', out', opened', o, E, went, g⟩
      refine ⟨_, signingItem_open hu' kind (by simpa [itemOf] using E), went.after _, ?_⟩
      obtain ⟨⟨_ | v, _⟩, _⟩ := o <;> cases res <;> simp only [Gives] at g
      exacts [g, ⟨g.1, le_rfl, g.2, rfl⟩]
    all_goals exact wrong (by simp [kind, Fitting])
  · rename_i kd
    have kind : it.kind.val = 4 := by rw [kd]; rfl
    rcases shape with ⟨t, state, log, rfl, rfl⟩ | ⟨t, state, log, hi, rfl, rfl⟩ | ⟨t, state, t', log, rfl, rfl⟩ | ⟨rfl, rfl⟩
    any_goals exact wrong (by simp [kind, Fitting])
    refine finish_part (c := c) R h S t state hs hu h₁ it.body.deref _ _ (fun y₂ g o E went e => ?_) fun y₂ e o E ee d => ?_
    · simp only [if_pos is4, if_neg rel4]
      cases g with
      | none => exact WP.spec_ok _ |>.2 ⟨_, signingItem_release hu' kind (by simpa [itemOf] using E), went.after _,
          by simp [Outcome.after, e, Except.bind, Gives]⟩
      | some g => exact WP.spec_ok _ |>.2 ⟨_, signingItem_release hu' kind (by simpa [itemOf] using E), went.after _,
          by simpa [Outcome.after, e, Except.bind, Gives, Added] using made⟩
    · step with d as ⟨a, x₁, ea, went⟩
      exact ⟨_, signingItem_release hu' kind (by simpa [itemOf] using E), went.after _,
        by simp [Outcome.after, ee, Except.bind, Gives, ea]⟩
  · rename_i kd
    have kind : it.kind.val = 5 := by rw [kd]; rfl
    rcases shape with ⟨t, state, log, rfl, rfl⟩ | ⟨t, state, log, hi, rfl, rfl⟩ | ⟨t, state, t', log, rfl, rfl⟩ | ⟨rfl, rfl⟩
    any_goals exact wrong (by simp [kind, Fitting])
    refine finish_part (c := c) R h S t state hs hu h₁ it.body.deref _ _ (fun y₂ g o E went e => ?_) fun y₂ e o E ee d => ?_
    · simp only [if_neg rel5, if_pos is5]
      cases g with
      | none => exact WP.spec_ok _ |>.2 ⟨_, signingItem_reject hu' kind (by simpa [itemOf] using E), went.after _,
          by simpa [Outcome.after, e, Except.bind, Gives, Added] using made⟩
      | some g => exact WP.spec_ok _ |>.2 ⟨_, signingItem_reject hu' kind (by simpa [itemOf] using E), went.after _,
          by simp [Outcome.after, e, Except.bind, Gives]⟩
    · step with d as ⟨a, x₁, ea, went⟩
      exact ⟨_, signingItem_reject hu' kind (by simpa [itemOf] using E), went.after _,
        by simp [Outcome.after, ee, Except.bind, Gives, ea]⟩
  · rename_i kd
    have kind : it.kind.val = 6 := by rw [kd]; rfl
    rcases shape with ⟨t, state, log, rfl, rfl⟩ | ⟨t, state, log, hi, rfl, rfl⟩ | ⟨t, state, t', log, rfl, rfl⟩ | ⟨rfl, rfl⟩
    any_goals exact wrong (by simp [kind, Fitting])
    refine skipped_part (c := c) R h S t state hs hu h₁ it.body.deref _ _ (fun y₂ o E went e => ?_) fun y₂ e o E ee d => ?_
    · exact WP.spec_ok _ |>.2 ⟨_, signingItem_skip hu' kind (by simpa [itemOf] using E), went.after _,
        by simpa [Outcome.after, e, Except.bind, Gives, Added] using made⟩
    · step with d as ⟨a, x₁, ea, went⟩
      exact ⟨_, signingItem_skip hu' kind (by simpa [itemOf] using E), went.after _,
        by simp [Outcome.after, ee, Except.bind, Gives, ea]⟩
  · rename_i n3 n4 n5 n6
    have ne (k : U8) (e : it.kind = k → False) : it.kind.val ≠ k.val := fun x => e (UScalar.eq_of_val_eq x)
    refine wrong ?_
    have a := ne _ n3; have b := ne _ n4; have d := ne _ n5; have e := ne _ n6
    cases u <;> simp only [Fitting, not_false_eq_true, not_or]
    exacts [a, ⟨b, d, e⟩]

end Refine.Nunatak
