import MoulinCores.Proof.Wire.Ends.Message

/-! # The last board of the first kind reads only what the ideal steps show -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer Reader
open Relay (Known All Frame Learnt Plain bind_same both withG half echoed plain_runs late_runs ask_run idle_half idle_echoed Gives)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)

/-- The shown values, as notes of the second kind. -/
def plain (M : Notes R) : Wire.Notes R := { arc := M.arc, low := M.low, mask := M.mask }
theorem plain_learn (M : Notes R) (x : Call p) (r : x.Reply) : (plain M).learn x r = plain (M.learn x r) ∧
    (M.learn x r).who = M.who ∧ (M.learn x r).sent = M.sent ∧ (M.learn x r).set = M.set := by
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | some r => cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩
/-- The verdicts that were asked for. -/
def Asked (W : Desk R) (B : Book p) : Prop := ∃ F ⊆ W.tested, B.asked = F ∧ B.tests = #F ∧
  ∀ a ∈ F, ∃ r, W.book.At a.1 r ∧ ∀ l ∈ r.honest C, (a, l) ∈ W.answered
/-- The board, the notes of the translator and the book of the ideal steps follow one desk. -/
structure Bound (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (Bd : Record R) (L M : Notes R) (B : Book p) : Prop where
  book : W.book = Relay.blank B
  who : L.who = M.who
  sent : L.sent = M.sent
  set : L.set = M.set
  held : Held C N W V y
  follows : Follows key W V y Bd L.who
  known : Known C key W.book V M.arc M.low M.mask
  sure : ∀ a j v, j ∉ C' → Bd.checked a j = some v → a ∈ W.book.rounded ∧ v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal
  shown : ∀ a j v, j ∉ C' → W.book.releases a j = some v → a ∈ W.book.rounded ∧ v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal
  agreed : ∀ a r v, W.book.At a.1 r → All C W.book (p.signers r.crew) (.release a v) → v.mask = V.masked key a v → B.agreed a = some v
  asked : Asked C W B
def Rel (s : Left R) (t : Right R) : Prop :=
  t.1.1 = s.1.1 ∧ t.2.1 = s.2.2.1 ∧ t.2.2.2 = s.1.2.1 ∧ Bound C C' N key s.1.1 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 t.1.2 t.2.2.1

variable {panel C C' N key} {W W' : Desk R} {V V' : Vault p} {y y' : Name → p.Party → Vec 5 Fq} {Bd : Record R} {L M : Notes R} {B B' : Book p}
  {round : Option Name} {sends : Option (p.Party × Label R)} {test : Option (Name × p.Party × View)}
theorem Moved.frame (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round sends test) :
    Frame key W.book V W'.book V' (sends.map fun m => (m.1, down m.2)) := Relay.frame k.kept mv.stays.still mv.change
theorem Bound.asked' (t : Bound C C' N key W V y Bd L M B) (mv : Moved C N W V y W' V' y' round sends test)
    (e : B'.asked = B.asked ∧ B'.tests = B.tests) : Asked C W' B' := by
  obtain ⟨F, a, b, c, d⟩ := t.asked
  refine ⟨F, fun x hx => ?_, e.1.trans b, e.2.trans c, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := (t.held.kept.tested.1 x).1 (a hx)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hj
    exact (mv.held.kept.tested.1 x).2 ⟨j, by rw [show (base W').book.releases x j = _ from Follows.still mv (l := .release x v) hv]; simp⟩
  · obtain ⟨r, u, w⟩ := d x hx
    exact ⟨r, mv.stays.still.requests _ _ u, fun l hl => mv.same.2.1 ▸ w l hl⟩
theorem Bound.sure' (t : Bound C C' N key W V y Bd L M B) (mv : Moved C N W V y W' V' y' round sends test) (a j v) (n : j ∉ C')
    (h : Bd.checked a j = some v) : a ∈ W'.book.rounded ∧ v.top = (V'.tries a).arc ∧ v.low = V'.low key a v.chal := by
  obtain ⟨x, z, u⟩ := t.sure a j v n h
  have e := (mv.stays.still.tries a x).1
  exact ⟨(mv.change.rounded a).2 (.inl x), by rw [e, z], by rw [Relay.low_congr e, u]⟩
/-- A signer outside `C⁺` opens on true values alone. -/
theorem Bound.shown' (t : Bound C C' N key W V y Bd L M B) (mv : Moved C N W V y W' V' y' round sends test)
    (new : ∀ j a v, sends = some (j, .open a v) → Bd.checked a j = some v) (a j v) (n : j ∉ C') (h : W'.book.releases a j = some v) :
    a ∈ W'.book.rounded ∧ v.top = (V'.tries a).arc ∧ v.low = V'.low key a v.chal := by
  rcases (mv.change.sent j (.release a v)).1 h with o | o
  · obtain ⟨x, z, u⟩ := t.shown a j v n o
    have e := (mv.stays.still.tries a x).1
    exact ⟨(mv.change.rounded a).2 (.inl x), by rw [e, z], by rw [Relay.low_congr e, u]⟩
  · obtain ⟨⟨j', l⟩, u₁, u₂⟩ := Option.map_eq_some_iff.1 o
    obtain ⟨rfl, u₃⟩ := Prod.mk.inj u₂
    exact t.sure' mv a j' v n (new j' a v (by rw [u₁, down_inj (l := l) (l' := .open a v) (mv.before j' l u₁).1 trivial u₃]))
theorem Bound.agreed' (ok : p.Ok) (hC : #C ≤ p.f) (t : Bound C C' N key W V y Bd L M B) (mv : Moved C N W V y W' V' y' round sends test)
    (ag : Agrees B B') {a r v} (hne : ∀ j, sends ≠ some (j, .open a v)) (hr : W'.book.At a.1 r)
    (h : All C W'.book (p.signers r.crew) (.release a v)) (e : v.mask = V'.masked key a v) : B'.agreed a = some v := by
  have f := mv.frame (key := key) t.held
  obtain ⟨x, z, -⟩ := f.back (l := .release a v) (exists_honest ok hC r) (fun i _ u => by
    obtain ⟨⟨j, l⟩, u₁, u₂⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨u₂, u₃⟩ := Prod.mk.inj u₂
    exact hne j (by rw [u₁, down_inj (l := l) (l' := .open a v) (mv.before j l u₁).1 trivial u₃])) hr h
  obtain ⟨i, hi⟩ := exists_honest ok hC r
  have hs := t.held.sound
  have o := (hs.releases a i v (z i hi)).1.2.2.1 p.last (Nat.lt_succ_self _)
  rw [← masked_cut, f.masked a i _ o, masked_cut] at e
  rcases ag a with u | ⟨j, w, u⟩
  · rw [u]; exact t.agreed a r v x z e
  · have u' : W.book.phase j a = some (.releasing, w) := by rw [t.book]; exact u
    obtain ⟨pa, -, no, -⟩ := hs.phase j a _ _ u'
    exact nomatch no.symm.trans (z j (hs.honest (n := a.1) x (by simp [pa])))

variable (ok : p.Ok) (hC : #C ≤ p.f) (T : Tb R) {x : Call p} (named : ℕ → Named R) (pool : ℕ) (reply : Tag R)
  (kept : Name → p.Party → Tag R)
include ok hC
/-- A step with no message. -/
theorem rest_quiet (t : Bound C C' N key W V y Bd L M B) {r r' m : x.Reply}
    (hb : (W.note named pool (Relay.blank B') x r).1.book = Relay.blank B')
    (mv : Moved C N W V y (W.note named pool (Relay.blank B') x r).1 V' (noiseAfter V V' y x) (rounds x r)
      (W.note named pool (Relay.blank B') x r).2 (testing (Relay.blank B') x r))
    (hr : (if Call.Late x then m else r') = r) (none : (W.note named pool (Relay.blank B') x r).2 = none)
    (learn : plain (M.learn x r') = plain M) (e : B'.asked = B.asked ∧ B'.tests = B.tests) (ag : Agrees B B') :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C C' N key a.2 b.2) 1 0
      ((lawWith (below g panel C C') (restL key W V y x named pool reply ((r, Relay.blank B'), V')) ((Bd, L, kept), T, ())).map
        fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (above g C N key) (restR panel C C' W M x named pool reply r' (m, Relay.blank B')) (T, B', V')).map
        fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨-, s₁, s₂, s₃⟩ := plain_learn M x r'
  simp only [restL, restR, hr, none, toSend, Option.bind_none]
  rw [none] at mv
  generalize (W.note named pool (Relay.blank B') x r).1 = W', noiseAfter V V' y x = y', M.learn x r' = M', rounds x r = round,
    testing (Relay.blank B') x r = test at *
  have kn : Known C key W'.book V' M'.arc M'.low M'.mask := by
    rw [show M'.arc = M.arc from congrArg Wire.Notes.arc learn, show M'.low = M.low from congrArg Wire.Notes.low learn,
      show M'.mask = M.mask from congrArg Wire.Notes.mask learn]
    exact t.known.quiet ok hC (mv.frame t.held) (fun _ _ _ => nofun) fun _ _ _ _ => nofun
  have ag' (a r v) := t.agreed' ok hC mv ag (a := a) (r := r) (v := v) fun _ => nofun
  rcases test with _ | ⟨a, j, v⟩
  · have l : lawWith (below g panel C C') (fixing key W' V' round) ((Bd, L, kept), T, ()) =
        .pure ((), (afterFix key W' V' Bd round, L, kept), T, ()) := by
      cases round with
      | none => rfl
      | some a => exact below_fix g panel C C' a _ (Bd, L, kept) (t.follows.unfixed mv rfl) _
    have ck : (afterFix key W' V' Bd round).checked = Bd.checked := by cases round <;> rfl
    simp only [lawWith_seq, l, PMF.pure_bind, posting, faking, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, hb, t.who.trans s₁.symm, t.sent.trans s₂.symm, t.set.trans s₃.symm, mv.held, t.follows.quiet t.held mv, kn,
      fun a j v n h => t.sure' mv a j v n (ck ▸ h), t.shown' mv nofun, ag', t.asked' mv e⟩
  · obtain ⟨rfl, -, al, next⟩ := t.follows.tests (panel := panel) t.held mv reply
    obtain ⟨-, -, ph, v₀, ph₀, e₁, e₂⟩ := mv.test a j v rfl
    have o : W'.book.opens a p.last j = some v₀ := Follows.still mv (l := .stage a p.last v₀) (t.held.sound.phase j a _ _ ph₀).2.2.2.1
    obtain ⟨same, sure⟩ := check_eq (panel := panel) (C' := C') (t := reply) ok mv.held (t.follows.quiet t.held mv) o e₁ e₂
      (t.who.trans s₁.symm) (t.sent.trans s₂.symm) kn
    simp only [fixing, pure_bind, posting, faking, lawWith_map, below_test g panel C C' a j v reply Bd L kept al, lawWith_pure, PMF.pure_map,
      ← hb]
    rw [show (∃ v₀ J, Bd.last a j = some v₀ ∧ Bd.jobs (.stage a p.last v₀) = some J ∧
      (J.notes L (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v reply) = _ from propext same]
    refine .pure ⟨rfl, rfl, rfl, rfl, hb, t.who.trans s₁.symm, t.sent.trans s₂.symm, t.set.trans s₃.symm, mv.held.check .., next _, kn,
      fun a' j' v' n h => ?_, (t.shown' mv nofun :), ag', (t.asked' mv e :)⟩
    simp only [Record.note] at h
    split_ifs at h with c
    · by_cases z : a' = a ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := z
        simp only [update_self] at h; cases h
        obtain ⟨pa, ⟨q, tr⟩, -⟩ := t.held.sound.phase j' a' _ _ ph₀
        exact ⟨(mv.change.rounded _).2 (.inl ((t.held.sound.passed j' _ pa).2 _ q tr)), sure c n⟩
      · refine t.sure' mv a' j' v' n ?_
        by_cases u : a' = a
        · subst u; rwa [update_self, update_of_ne fun w => z ⟨rfl, w⟩] at h
        · rwa [update_of_ne u] at h
    · exact t.sure' mv a' j' v' n h

/-- A step with a message. -/
theorem rest_send (sub : C ⊆ C') (card : #C' = p.f) (t : Bound C C' N key W V y Bd L M B) (hx : Call.Late x) {r r' : x.Reply}
    (hb : (W.note named pool (Relay.blank B') x r).1.book = Relay.blank B')
    (mv : Moved C N W V y (W.note named pool (Relay.blank B') x r).1 V (noiseAfter V V y x) (rounds x r)
      (W.note named pool (Relay.blank B') x r).2 (testing (Relay.blank B') x r))
    {j l q} (sends : (W.note named pool (Relay.blank B') x r).2 = some (j, l)) (hq : B.At l.attempt.1 q)
    (learnt : Learnt C key V B' q.crew j (plain M) (plain (M.learn x r')) (Call.Agreed x r') (down l))
    (e : B'.asked = B.asked ∧ B'.tests = B.tests) (ag : Agrees B B') :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C C' N key a.2 b.2) 1 0
      ((lawWith (below g panel C C') (restL key W V y x named pool reply ((r, Relay.blank B'), V)) ((Bd, L, kept), T, ())).map
        fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (above g C N key) (restR panel C C' W M x named pool reply r' (r, Relay.blank B')) (T, B', V)).map
        fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨-, s₁, s₂, s₃⟩ := plain_learn M x r'
  replace hq : W.book.At l.attempt.1 q := by rw [t.book]; exact hq
  have ts : toSend (Relay.blank B') (some (j, l)) = some ((j, l), q) := toSend_some (hb ▸ mv.stays.still.requests _ _ hq)
  simp only [restL, restR, if_pos hx, sends, ts, posting, faking, fake_eq, Functor.map_map]
  rw [sends] at mv
  generalize (W.note named pool (Relay.blank B') x r).1 = W', noiseAfter V V y x = y', M.learn x r' = M', Call.Agreed x r' = P,
    rounds x r = round, testing (Relay.blank B') x r = test at *
  have f := mv.frame (key := key) t.held
  obtain ⟨rfl, q', hq', al, next⟩ := t.follows.send (panel := panel) t.held mv
  obtain rfl := (mv.stays.still.requests _ _ hq).unique hq'
  obtain ⟨bk, bf⟩ := mv.before j l rfl
  have allB (O l) : All C W'.book O l ↔ All C B' O l := by rw [hb]; rfl
  have now : Sent W'.book j (down l) := (mv.change.sent ..).2 (.inr rfl)
  obtain ⟨ro, hj, -⟩ := mv.held.sender now hq'
  have known : Known C key W'.book V M'.arc M'.low M'.mask := by
    show Known C key W'.book V (plain M').arc (plain M').low (plain M').mask
    cases l with
    | top a m => obtain ⟨w, z, h₁, -, h₂⟩ := learnt; rw [z]; exact t.known.top ok hC f hq' ro h₁ fun h => h₂ ((allB ..).1 h)
    | stage a s v =>
      rw [show plain M' = _ from learnt]
      have := t.known.stage ok hC f hq' (mem_sdiff.1 hj).2 (mv.change.once j _ rfl)
      rw [hb] at this ⊢; exact this
    | «open» a v => rw [learnt.1]; exact t.known.quiet ok hC f (fun _ _ _ => nofun) fun _ _ _ _ => nofun
    | answer => exact bk.elim
  have all (O) : (O \ C).erase j ⊆ M'.who l → All C W'.book O (down l) := fun h i hi => (mv.change.sent i _).2 <| by
    by_cases u : i = j
    · exact .inr (by rw [u]; rfl)
    · exact .inl ((t.follows.sent l i bk).1 (t.who ▸ s₁ ▸ h (mem_erase.2 ⟨u, hi⟩)))
  have msg := msg_eq (panel := panel) (C' := C') (M := L) ok hC mv.held now hq' (t.who.trans s₁.symm) (t.sent.trans s₂.symm) known all
    fun a m u i hi h => by
      subst u
      obtain ⟨w, z, -, h₁, -⟩ := learnt
      have u := h₁ i hi ((allB ..).1 h)
      rw [show M'.arc = _ from congrArg Wire.Notes.arc z]
      show update M.arc a _ a i = _
      rw [update_self]
      split_ifs with z
      · exact (t.known.part a i).elim (fun s => by rw [show (plain M).arc a i = _ from s, ← u, z]) (·.2)
      · exact u
  have shown := t.shown' mv fun j' a v u => by cases u; exact al.2.2.2.2.2.2.1
  have agreed (a r v) (hr : W'.book.At a.1 r) (h : All C W'.book (p.signers r.crew) (.release a v)) (z : v.mask = V.masked key a v) :
      B'.agreed a = some v := by
    by_cases c : l = .open a v
    · subst c
      obtain rfl := hr.unique hq'
      obtain ⟨i, hi, n⟩ := exists_mem_notMem_of_card_lt_card (s := C') (t := p.signers r.crew) (by
        rw [card, ok.sizes.2.2]; exact ok.sizes.1)
      obtain ⟨-, u₁, u₂⟩ := shown a i v n (h i (mem_sdiff.2 ⟨hi, fun z => n (sub z)⟩))
      exact learnt.2.2 (learnt.2.1.2 ⟨(allB ..).1 h, u₁, u₂, z⟩)
    · exact t.agreed' ok hC mv ag (fun _ u => c (by cases u; rfl)) hr h z
  have ck (o) : (Bd.note (.send j l (jobOf key W' V y' q l)) o).checked = Bd.checked := by
    cases l <;> simp only [Record.note] <;> (try split_ifs) <;> rfl
  have af (J M x ξ o) : afterSend panel C C' J M x ξ o j l = .pure M := by cases l <;> first | rfl | exact bk.elim
  obtain ⟨n₁, n₂, n₃⟩ := notes_same (jobOf key W' V y' q l) L l
  simp only [fixing, pure_bind, lawWith_map]
  rw [below_send g panel C C' j l _ Bd L kept al, msg, jobOf_crew, jobOf_nonce, above, lawWith_draws]
  simp only [af, PMF.pure_map, PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_bind, comp_def, PMF.pure_bind]
  refine bind_same _ fun d _ => .pure ⟨rfl, rfl, rfl, rfl, hb, ?_, ?_, n₃.trans (t.set.trans s₃.symm), mv.held, ?_, known,
    fun a j v n h => t.sure' mv a j v n (ck _ ▸ h), shown, agreed, t.asked' mv e⟩
  · simp only [noted, n₁, s₁, t.who]
  · simp only [noted, n₂, s₂, t.sent]
  · simp only [noted, n₁]; exact next _

omit ok hC in
theorem ends_same (M : Notes R) (c m x ξ a v e j z w) : let M' := M.ends panel C C' c m x ξ a v e j z w
    M'.who = M.who ∧ M'.sent = M.sent ∧ M'.arc = M.arc ∧ M'.low = M.low ∧ M'.mask = M.mask := by
  cases z with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some z => simp only [Notes.ends]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
omit ok hC in
theorem ends_set {L M : Notes R} (h₁ : L.sent = M.sent) (h₂ : L.set = M.set) (c m x ξ a v e j z w) :
    (L.ends panel C C' c m x ξ a v e j z w).set = (M.ends panel C C' c m x ξ a v e j z w).set := by
  cases z with
  | none => simp only [Notes.ends, h₂]
  | some z =>
    have o : L.opening panel C C' c m x a v = M.opening panel C C' c m x a v := by simp only [Notes.opening, h₁]
    simp only [Notes.ends]
    rw [o]
    split_ifs <;> simp only [Notes.unlock, h₁, h₂]

/-- An answer. -/
theorem answer_step (t : Bound C C' N key W V y Bd L M B) (a j) (e : Twin R) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C C' N key a.2 b.2) 1 0 (hostL g panel C C' N key (.inr (.answer a j e)) ((W, V, y), (Bd, L, kept), T, ()))
      (hostR g panel C C' N key (.inr (.answer a j e)) ((W, M), T, B, V)) := by
  simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay]
  rcases h : W.book.releases a j with _ | v
  · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  rcases hq : W.book.requests[a.1]? with _ | q
  · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  dsimp only
  by_cases hn : (a, j) ∈ W.answered
  · simp only [if_pos hn, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  obtain ⟨al, next⟩ := t.follows.answer (panel := panel) t.held e h hq hn rfl
  have now : Sent W.book j (down (R := R) (.answer a v e)) := h
  obtain ⟨ro, hj, -⟩ := t.held.sender now hq
  have sg := t.held.signers now hq
  have all (O) : (O \ C).erase j ⊆ M.who (.answer a v e) → All C W.book O (.release a v) := fun c i hi => by
    by_cases u : i = j
    · rw [u]; exact h
    · exact (t.follows.answers a v e i (t.who ▸ c (mem_erase.2 ⟨u, hi⟩))).2
  have msg := msg_eq (panel := panel) (C' := C') (M := L) ok hC t.held now hq t.who t.sent t.known all nofun
  obtain ⟨n₁, n₂, n₃⟩ := notes_same (jobOf key W V y q (.answer a v e)) L (.answer a v e)
  simp only [if_neg hn, fake_eq, bind_map_left, lawWith_map, lawWith_seq]
  rw [below_send g panel C C' j _ _ Bd L kept al, msg, above, lawWith_draws]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, jobOf_crew, jobOf_nonce, job_named (l := .answer a v e) trivial, Label.attempt, Label.kit]
  refine bind_same _ fun d _ => ?_
  generalize hL : noted ((jobOf key W V y q (.answer a v e)).notes L (.answer a v e)) j (.answer a v e) d.1.2.1 = L'
  have w₁ : L'.who = (noted M j (.answer a v e) d.1.2.1).who := by rw [← hL]; simp only [noted, n₁, t.who]
  have w₂ : L'.sent = (noted M j (.answer a v e) d.1.2.1).sent := by rw [← hL]; simp only [noted, n₂, t.sent]
  have w₃ : L'.set = (noted M j (.answer a v e) d.1.2.1).set := by rw [← hL]; exact n₃.trans t.set
  have fl : Follows key (answered W a j) V y (Bd.note (.send j (.answer a v e) (jobOf key W V y q (.answer a v e))) d.1.1) L'.who := by
    rw [← hL]; simp only [noted, n₁]; exact next _
  have full (c : p.signers (W.crew q (.answer a v e)) \ C ⊆ (noted M j (.answer a v e) d.1.2.1).who (.answer a v e)) :
      (p.signers q.crew \ C).erase j ⊆ M.who (.answer a v e) := fun i hi => by
    have := c (sg ▸ mem_of_mem_erase hi)
    simp only [noted, update_self, mem_insert] at this
    exact this.resolve_left (ne_of_mem_erase hi)
  obtain ⟨F, sub, a₁, a₂, a₃⟩ := t.asked
  have a₄ (b) (hb : b ∈ F) : ∃ r, W.book.At b.1 r ∧ ∀ l ∈ r.honest C, (b, l) ∈ (answered W a j).answered :=
    (a₃ b hb).imp fun _ u => ⟨u.1, fun l hl => .inr (u.2 l hl)⟩
  simp only [comp_apply, afterSend, jobOf_crew, w₁, job_named (l := .answer a v e) trivial, Label.attempt, Label.kit]
  by_cases c : p.signers (W.crew q (.answer a v e)) \ C ⊆ (noted M j (.answer a v e) d.1.2.1).who (.answer a v e)
  · have al' := all _ (full c)
    rw [opens_eq ok hC t.held h hq t.sent t.known al']
    split_ifs with o
    · have fresh : a ∉ F := fun u => by
        obtain ⟨r₀, u₁, u₂⟩ := a₃ a u
        obtain rfl := Book.At.unique (B := W.book) hq u₁
        exact hn (u₂ j hj)
      have mem : a ∈ W.tested := (t.held.kept.tested.1 a).2 ⟨j, by rw [show (base W).book.releases a j = _ from h]; simp⟩
      have room : B.tests < N.tests := by
        have := card_le_card (insert_subset mem sub)
        rw [card_insert_of_notMem fresh] at this
        have : #W.tested ≤ N.tests := t.held.kept.tested.2
        omega
      have hk : B.key ≠ none := by
        have : W.book.key ≠ none := t.held.kept.active j a.1 (by rw [show (base W).book.status j a.1 = _ from now.passed t.held.sound]; simp)
        rwa [t.book] at this
      have ag := t.agreed a q v hq al' (o.2.1.trans (t.known.released ok hC t.held.sound hq al').2.2)
      have run := ask_run g C N key hk (show B.At a.1 q from by have := hq; rwa [t.book] at this) ag (by rw [a₁]; exact fresh) room V
      simp only [lawWith_seq, lawWith_map, PMF.map_bind]
      erw [above_call g C N key]
      rw [run]
      simp only [PMF.pure_map, PMF.pure_bind, lawWith_sample, PMF.map_comp, lawWith_pure, Option.join_some, job_verdict t.held h hq,
        PMF.bind_map, ← PMF.bind_pure_comp, PMF.bind_bind, comp_def]
      refine bind_same _ fun w _ => .pure ⟨rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨b₁, b₂, -⟩ := ends_same (panel := panel) (C' := C') L' _ _ _ _ a v e _ _ w
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := ends_same (panel := panel) (C' := C') (noted M j (.answer a v e) d.1.2.1) _ _ _ _ a v e _ _ w
      refine ⟨t.book, b₁.trans (w₁.trans c₁.symm), b₂.trans (w₂.trans c₂.symm), ends_set w₂ w₃ .., t.held.answered .., b₁ ▸ fl,
        by rw [c₃, c₄, c₅]; exact t.known, t.sure, t.shown, t.agreed, insert a F, insert_subset mem sub, ?_, ?_, fun b hb => ?_⟩
      · rw [coe_insert, ← a₁]
      · rw [card_insert_of_notMem fresh, ← a₂]
      · rcases mem_insert.1 hb with rfl | hb
        · refine ⟨q, hq, fun i hi => ?_⟩
          by_cases u : i = j
          · exact .inl (by rw [u])
          · exact .inr (t.follows.answers _ v e i (t.who ▸ full c (mem_erase.2 ⟨u, hi⟩))).1
        · exact a₄ b hb
    · simp only [lawWith_seq, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, rfl, rfl, t.book, w₁, w₂, w₃, t.held.answered .., fl, t.known, t.sure, t.shown, t.agreed, F, sub, a₁, a₂, a₄⟩
  · rw [if_neg fun z => c z.1, if_neg fun z => c z.1]
    simp only [lawWith_seq, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact .pure ⟨rfl, rfl, rfl, rfl, t.book, w₁, w₂, w₃, t.held.answered .., fl, t.known, t.sure, t.shown, t.agreed, F, sub, a₁, a₂, a₄⟩

omit ok hC in
theorem plain_facts (hx : Plain x) (r : x.Reply) : Call.Late x = false ∧ (W.note named pool B x r).2 = none ∧ M.learn x r = M := by
  cases x with
  | act n x => cases x <;> first | exact hx.elim | (cases r <;> exact ⟨rfl, rfl, rfl⟩)
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- Each move keeps the relation. -/
theorem step (sub : C ⊆ C') (card : #C' = p.f) (z : Bytes ⊕ Move R) (s : Left R) (u : Right R) (h : Rel C C' N key s u) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C C' N key a.2 b.2) 1 0 (hostL g panel C C' N key z s) (hostR g panel C C' N key z u) := by
  obtain ⟨⟨W, V, y⟩, ⟨Bd, L, kept⟩, T, ⟨⟩⟩ := s
  obtain ⟨⟨W', M⟩, T', B, V'⟩ := u
  obtain ⟨rfl, rfl, rfl, t⟩ : W' = W ∧ T' = T ∧ V' = V ∧ Bound C C' N key W V y Bd L M B := h
  rcases z with z | z | ⟨x, named, pool, reply⟩ | ⟨j, z, named⟩ | ⟨a, j, e⟩
  · simp only [hostL, hostR, under, outerHost, relayHost, lawWith_map]
    erw [below_post, above_hash]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  · simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay, post, lawWith_map, lawWith_call, below, hostOf, lockBoard, board,
      Record.Allows, if_true, t.set]
    cases M.set z with
    | some v => simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
    | none =>
      simp only [Option.elim, look, lawWith_map, lawWith_call, above, both, PMF.map_comp]
      exact ((Coupled.refl _).mono (fun a b e => by subst e; exact ⟨rfl, rfl, rfl, rfl, t⟩) le_rfl le_rfl).map
  · by_cases hx : W'.Admits N x
    · have goes := (t.held.step (key := key) ok hC x hx named pool).support (withG g (half key))
        (fun z V r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) fun _ _ => rfl
      have sa := (facts (C := C) (N := N) (B := W'.book) x).support (withG g (half key)) V'
      have ag := (agreed_stays (C := C) (N := N) (B := B) x).support (withG g (Vault.answer key)) V'
      rw [hostL_call g panel C C' N key named pool reply hx, hostR_call g panel C C' N key named pool reply hx]
      rw [t.book] at goes ⊢
      rcases Relay.plain_or_late (admits_base hx) with hp | hl
      · obtain ⟨e, rest⟩ := plain_runs g C N key B V' x hp
        rw [e] at goes ⊢
        rw [PMF.bind_map]
        refine bind_same _ fun o ho => ?_
        obtain ⟨a, b, m, c⟩ := rest o ho
        obtain ⟨late, none, learn⟩ := plain_facts (W := W') (B := Relay.blank o.1.2) (M := M) named pool hp o.1.1
        rw [c, PMF.pure_bind]
        have st := goes _ ((PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)
        exact rest_quiet g ok hC T' named pool reply kept t st.1 st.2 (by simp [late]) none (by rw [learn]) ⟨a, b⟩ (ag o ho)
      · obtain ⟨r, r', B', runs, rest⟩ := late_runs g C N key B V' x hl (plain M)
        have h₁ := runs.idle _ _ _ (idle_half key V')
        have h₂ := runs.idle _ _ _ (idle_echoed x r')
        have h₃ := runs.true
        rw [Gives] at h₁ h₂ h₃
        rw [h₁] at goes
        have sa' := sa ((r, Relay.blank B'), V') (by rw [t.book, h₁]; exact (PMF.mem_support_pure_iff ..).2 rfl)
        rw [h₃] at ag
        have st := goes _ ((PMF.mem_support_pure_iff ..).2 rfl)
        have bn := base_note W' named pool sa'.2
        have ag' := ag _ ((PMF.mem_support_pure_iff ..).2 rfl)
        rw [h₁, h₃, PMF.pure_bind, PMF.pure_bind, h₂, PMF.pure_bind]
        rcases rest (base W') (fun i => (named i).holds) (fun _ _ => (0, default, 0)) with ⟨none, learn⟩ | ⟨j, l, q, sends, hq, learnt⟩
        · rw [bn] at none
          exact rest_quiet g ok hC T' named pool reply kept t st.1 st.2 (if_pos hl) (Option.map_eq_none_iff.1 none)
            ((plain_learn M x r').1.symm.trans learn) runs.asked ag'
        · rw [bn] at sends
          obtain ⟨⟨j', l'⟩, s₁, s₂⟩ := Option.map_eq_some_iff.1 sends
          obtain ⟨rfl, rfl⟩ : j' = j ∧ down l' = l := Prod.mk.inj s₂
          rw [(plain_learn M x r').1] at learnt
          exact rest_send g ok hC T' named pool reply kept sub card t hl st.1 st.2 s₁ (down_attempt l' ▸ hq) learnt runs.asked ag'
    · simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay, if_neg hx, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  · simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay]
    by_cases h : ∃ c, W'.Deposits panel C j z c
    · obtain ⟨k', al, next⟩ := t.follows.give (key := key) t.held named h.choose_spec
      simp only [dif_pos h, if_pos h, post, lawWith_map, lawWith_call, below, under, hostOf, lockBoard, board, if_pos al, deposit, look, above, both,
        PMF.map_comp]
      exact ((Coupled.refl _).mono (fun a b e => by
        subst e
        exact ⟨rfl, rfl, rfl, rfl, t.book, t.who, t.sent, t.set, k', next (a.1 j j), t.known, t.sure, t.shown, t.agreed, t.asked⟩) le_rfl le_rfl).map
    · simp only [dif_neg h, if_neg h, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  · exact answer_step g ok hC T' kept t a j e

end MoulinCores.Wire.First.Ends
