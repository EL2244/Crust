import MoulinMajority.Proof.CallLateForm
import MoulinMajority.Proof.CallLateRule
import MoulinMajority.WithoutKeyFile.Proof.GateDoor
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {K : Party G → Party G → ℕ} {key : KeyInfo × List Bytes} {t : Task G} {i : Party G} {n : ℕ × ℕ}
  {φ : β → Option ReadyBatch} {Fr : Road.St G → Prop} {fr : List ℕ} {S : Finset (Party G)}

def Closed (S : Finset (Party G)) (l : Link G) (K : Party G → Party G → ℕ) (φ : β → Option ReadyBatch) (R : (Party G → OutputShares) → Prop) (Fr : Road.St G → Prop) (m : ByteBlame.CoordRuns G)
    (z : Road.St G) : Finding G ⊕ Option β × Link G × (Party G → ℕ) → Prop
  | .inl y => Right l.task y m S
  | .inr (b, l', c) => ∃ o, R o ∧ Lined l.task o ∧ Fr z ∧ ∀ b' ∈ b, l'.task = l.task ∧ l'.party = l.party ∧ 17 ≤ l'.n ∧ l'.attempts = l.attempts ∧
      (l.attempts = 0 → l'.live = l.live) ∧ ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Idle l' K j (o j) (c j) (φ b') z
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g)
include F ok law
omit law in
theorem last_rule {l : Link G} {b : Option β} {v x c e R q m z} (bt : Batch l.task) (ov : Over l.task S) (big : 17 ≤ l.n)
    (door : Door k g S key l K v x false false c e R True Fr q m z)
    (done : ∀ o, R o → Lined l.task o → ∀ b' ∈ b, ∀ j ∈ l.task.parties \ G.corrupt, (q j).run (oras g) = .done (φ b')) :
    Gives k g (Road.lastReply (S.sort (· ≤ ·)) b l v x c) m z fun y m' z' => Road.Bad g key z' ∨ Le m m' ∧ Closed S l K φ R Fr m' z' y := by
  refine Gives.bind (Gives.mono door fun y m' z' ⟨le, _, _, o, said, ho, hd, raw, good⟩ => Gives.pure ((good (.inl trivial)).imp_right
    fun ⟨ln, fz⟩ => ⟨le, ?_⟩))
  split_ifs
  · refine ⟨nofun, pairs_right (fits := fun _ _ => True) ok bt ov hd fun j hj d e => ?_, ⟨List.nodup_nil, nofun⟩, nofun⟩
    rcases (raw j hj).2 with h | h | ⟨l', e', x, h1, ⟨a, -, -, -, -, h2⟩, h3, -⟩
    · cases h.1.symm.trans e
    · exact .inl (e ▸ h.1)
    refine .inr ?_
    cases x
    case sent b =>
      obtain ⟨-, p, w, e''⟩ := h3
      cases e.symm.trans e''
      exact (F.parses G g _ l' l' b p ok.1 (h1.like.t ▸ bt) rfl rfl rfl (h1.like.t ▸ h1.seat ▸ (mem_sdiff.1 hj).1) w).2
    case complaint => revert h2; cases (q j).run (oras g) <;> exact fun h => nomatch h.1
    all_goals cases e.symm.trans h3.2; simp
  · refine ⟨o, ho, ln, fz, fun b' hb => ⟨rfl, rfl, big, rfl, fun _ => rfl, fun j hj => ?_⟩⟩
    obtain ⟨mem, h | h | ⟨l', e', x, h1, ⟨a, a1, a2, a3, a4, h2⟩, h3, -⟩⟩ := raw j hj
    · exact ⟨(h.2.2 trivial).1, (h.2.2 trivial).2.any⟩
    · obtain ⟨⟨_, -, e⟩, u⟩ := h
      exact ⟨mem (by rw [e]; rfl), (u trivial).any⟩
    · rw [done o ho ln b' hb j hj] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact ⟨mem (by rw [h3.2]; rfl), idle_of ⟨_, e', h3.1, ⟨⟨h1.like.t, h1.like.parts, h1.like.rid, h1.like.dg, h1.like.nu, h1.like.audited,
        h1.like.n, h1.like.start, h1.like.tries⟩, h1.seat, h1.keys, h1.at'⟩, a, a1, a2, a3, a4, .inr h2⟩⟩

theorem late_rule (bt : Batch t) (k0 : t.slots = 0) (ov : Over t S) (hi : i ∈ t.parties) (keeps : Road.Keeps k g fr Fr) (p : PostCommit G β) :
    ∀ {l : Link G} {v x new opens c due e R sure q m z}, Good k g z → l.task = t → l.party = i → 17 ≤ l.n → Road.Counts l e n → Road.Paired t K z →
    Door k g S key l K v x new opens c e R sure Fr q m z → Head g t p q e → (∀ o, R o → Lined t o → Akin t (oras g) i o n φ p q due e) →
    ((new = false ∧ opens = false ∧ sure) ∨ ∃ s f, p.run (oras g) = .send s f) → (due.isSome → e = 2 ∨ e = 18) → fr ⊆ m.1 →
    (∀ z, Fr z → ∀ x ∈ fr, ∀ l' ∈ z.1.links[x]?, l'.attempts ≠ l.attempts) →
    Gives k g (ByteBlame.coordAfterCommit (S.sort (· ≤ ·)) p l v x new opens c due) m z fun y m' z' => Road.Bad g key z' ∨ Le m m' ∧ Closed S l K φ R Fr m' z' y := by
  induction p with
  | done b =>
    rintro l v x new opens c due e R sure q m z hz rfl rfl big - - door - akin (⟨rfl, rfl, u⟩ | ⟨s, f, e⟩) - - -
    · rw [Road.late_done]; exact last_rule F ok bt ov big (eq_true u ▸ door) fun o h h' b' hb => by cases hb; exact akin o h h'
    · cases e
  | fail =>
    rintro l v x new opens c due e R sure q m z hz rfl rfl big - - door - akin (⟨rfl, rfl, u⟩ | ⟨s, f, e⟩) - - -
    · rw [Road.late_fail]; exact last_rule F ok bt ov big (eq_true u ▸ door) fun _ _ _ => nofun
    · cases e
  | ask y f ih =>
    intro l v x new opens c due e R sure q m z hz ht hs big cnt pair door head akin first hd sub far
    rw [ByteBlame.coordAfterCommit]
    refine (yields_oracles F ok law hz (noDraw_serve' ..)).then ?_
    rw [eval_serve]
    exact ih _ hz ht hs big cnt pair door head akin first hd sub far
  | send s f ih =>
    rintro l v x new opens c due e R sure q m z hz rfl rfl big cnt pair door head akin - hdue sub far
    rw [Road.late_fly]
    refine Gives.bind (Gives.mono door fun y m₁ z₁ ⟨le, g₁, gr, o, said, ho, hd, raw, good⟩ => ?_)
    generalize (if new then y.2 else c) = c' at raw good ⊢
    obtain ⟨gv, head⟩ := head s f rfl
    let l₁ := lively l s
    have cnt₁ : Road.Counts l₁ e n := cnt.like (lively_like l s)
    have went (j) (hj : j ∈ l.task.parties \ G.corrupt) (u : Went g l K e j (o j) (c' j) (q j) (said j) z₁) : ∃ l' E s' f' p,
        (q j).run (oras g) = .send s' f' ∧ Beside l₁ K j l' E ∧ (l'.live = l₁.live ∧ l'.picks = picksOf s.step) ∧ l'.fields = l₁.fields ∧
        Sat j l.task (o j) E (.send s' f') (.sent (s'.body (o j))) (lt z₁.2) ∧ z₁.1.links[c' j]? = some (putLink l' (s'.body (o j))) ∧
        Wrote g (sh z₁.2) l' (s'.body (o j)) p ∧ said j = some (Road.flat p) ∧ parts l₁ j (Road.flat p) = some p ∧ (Road.flat p).length ≠ 1 := by
      obtain ⟨l', E, x, h1, h2, h3, h4⟩ := u
      obtain ⟨s', f', e1, e2⟩ := head j hj
      obtain ⟨u1, u2⟩ := h4 _ _ e1
      rw [e1] at h2
      obtain rfl : x = .sent (s'.body (o j)) := h2.choose_spec.2.2.2.2.1
      obtain ⟨v1, p, v2, v3⟩ := h3
      have lk : Like l₁ l' := (lively_like l s).symm.trans h1.like
      have lv : l'.live = l₁.live := by rw [u1.1]; unfold liveAt; rw [e2]; rfl
      have fe := fields_like lk cnt₁ lv fun h5 => u2 h5 fun y h => by have := gv y (e2 ▸ h); omega
      have := F.parses G g _ l₁ l' _ p ok.1 bt lk.t lk.n fe (h1.seat ▸ (mem_sdiff.1 hj).1) v2
      exact ⟨l', E, s', f', p, e1, ⟨lk, h1.seat, h1.keys, h1.at'⟩, ⟨lv, e2 ▸ u1.2⟩, fe, h2, v1, v2, v3, h1.seat ▸ this.1, this.2⟩
    unfold flown
    simp only [pointsAt_eq]
    refine ite_gives (fun _ => Gives.pure (.inr ⟨le, taken_right (l := l₁) ok bt ov hd fun j hj => (raw j hj).2.imp (fun u => ⟨u.1, u.2.1⟩)
      (Or.imp (·.1) fun u => ?_)⟩)) fun h0 => ?_
    · obtain ⟨_, _, _, _, p, -, -, -, -, -, -, -, u1, u2, u3⟩ := went j hj u
      exact ⟨_, u1, u3, by rw [Fits, u2]; rfl⟩
    have on (j) (hj : j ∈ l.task.parties \ G.corrupt) := (((raw j hj).2.resolve_left fun h => (taken_honest (l := l₁) hd h0 hj).2.1 h.1).resolve_left
      fun h => (taken_honest (l := l₁) hd h0 hj).2.2 h.1)
    rcases good (.inr on) with bad | ⟨ln, fz⟩
    · exact Gives.bad F ok law g₁ bad fun _ _ _ h => .inl h
    obtain ⟨he, e5, sp, ls, -, s', f', h', rest⟩ := akin o ho ln
    have : Nonempty (Link G) := ⟨l⟩
    have : Nonempty (Outgoing G OutputShares) := ⟨s⟩
    have : Nonempty (PostCommit G (Option ReadyBatch)) := ⟨.fail⟩
    choose! L E s₁ f₁ P w1 w2 w3 w4 w5 w6 w7 w8 w9 _ using fun j hj => went j hj (on j hj)
    have same (j) (hj : j ∈ l.task.parties \ G.corrupt) : s₁ j = s' j ∧ f₁ j = f' j := PartySteps.send.inj ((w1 j hj).symm.trans (h' j hj).1)
    have hM (j) (hj : j ∈ l.task.parties \ G.corrupt) : wordsOf l₁ y.1 j = P j := by
      simp [wordsOf, (taken_honest (l := l₁) hd h0 hj).1, w8 j hj, w9 j hj]
    have fit' := fitted_words h0
    generalize wordsOf l₁ y.1 = M at hM fit' ⊢
    let points := pointsOf l₁ M (s.spread ∨ s.echo = ∅)
    let bb (j : Party G) : Message G := if j ∈ l.task.parties \ G.corrupt then (s' j).body (o j) else { toCoordinator := points j, entry := fun _ => points j }
    have hb (j) (hj : j ∈ l.task.parties \ G.corrupt) : bb j = (s' j).body (o j) := if_pos hj
    obtain ⟨due', fits, next'⟩ := rest bb hb
    have mem (j) (hj : j ∈ l.task.parties \ G.corrupt) : (L j).party ∈ (L j).task.parties := by
      rw [(w2 j hj).like.t, (w2 j hj).seat]; exact (mem_sdiff.1 hj).1
    have pts (j) (hj : j ∈ l.task.parties \ G.corrupt) := F.points G g _ (L j) _ _ ok.1 ((w2 j hj).like.t ▸ bt) (mem j hj) (w7 j hj)
    have other (j) (hj : j ∉ l.task.parties \ G.corrupt) : shownAt s bb j = points j := by simp only [shownAt, bb, if_neg hj, ite_self]
    have kinds := fields_kind (l := l₁) bt k0 cnt₁ he
    by_cases k5 : e = 5
    · obtain ⟨-, w, k2⟩ := (kinds.resolve_left fun h => by omega).resolve_left fun h => h.2.1 k5
      have em := e5.2 k5
      obtain rfl : due = none := Option.not_isSome_iff_eq_none.1 fun h => by have := hdue h; omega
      rw [if_neg (by simp), if_pos (.inr em)]
      rcases e' : fit G.point l₁.task.parties l₁.task.f points with _ | f₀
      · refine Gives.pure (.inr ⟨le, nofun, nofun, ⟨List.nodup_nil, nofun⟩, fun x hx => ?_⟩)
        cases hx
        simp only [Option.isSome_some, if_true, Task.after_plain k0]
        rw [Task.partyList, sort_toFinset]
        obtain ⟨A, hA⟩ := fit_isSome.1 (fits (.inr em))
        refine ⟨fit_isSome.2 ⟨fun m => cut (Form.span w) (A m), fun j hj => ?_⟩, e'⟩
        have := (pts j hj).2.1 w (by rw [w4 j hj, k2, (w2 j hj).like.t])
        rw [pointsOf, if_pos (.inr em), hM j hj, this, (same j hj).1, ← hb j hj]
        exact (congrArg _ ((if_pos (.inr em)).symm.trans (hA j hj))).trans (map_curve (cutL _) ..)
      · exact ite_gives (fun _ => Gives.pure (.inr ⟨le, o, ho, ln, fz, nofun⟩)) fun h => absurd em h
    have ne : s.echo ≠ ∅ := fun h => k5 (e5.1 h)
    have ⟨op, shown, kind⟩ : (∀ j ∈ l.task.parties \ G.corrupt, (putLink (L j) ((s₁ j).body (o j))).isOpen) ∧ shownAt s bb = points ∧
        ((s.spread ∧ (∃ name y, l₁.fields = [.batched name y]) ∧ ∀ j, (bb j).toCoordinator = (M j).toCoordinator) ∨ (¬ s.spread ∧
          (∃ name f, l₁.fields = [.echo name l₁.task.partyList l₁.task.partyList f []]) ∧ ∀ j, (bb j).entry j = pointsOf l₁ M False j)) := by
      rcases kinds with ⟨k1, name, w, k2, k3⟩ | ⟨k1, -, name, w, k2⟩ | ⟨k1, -⟩
      · have u := sp.2 k1
        have shown : shownAt s bb = points := funext fun j => by
          by_cases hj : j ∈ l.task.parties \ G.corrupt
          swap
          · exact other j hj
          rw [shownAt, if_pos (.inl u), hb j hj, ← (h' j hj).2.2.2 u]
          simp only [points, pointsOf, u, true_or, if_true, hM j hj]
          rw [(pts j hj).1 _ _ ((w4 j hj).trans k2), k3, (same j hj).1]
        exact ⟨fun j hj => by simp [putLink, w4 j hj, k2], shown,
          .inl ⟨u, ⟨_, _, k2⟩, fun j => by simpa [shownAt, points, pointsOf, u] using congrFun shown j⟩⟩
      · have u' : ¬ s.spread := fun h => k1 (sp.1 h)
        have u : ¬ (s.spread ∨ s.echo = ∅) := fun h => h.elim u' ne
        have op (j) (hj : j ∈ l.task.parties \ G.corrupt) : (putLink (L j) ((s₁ j).body (o j))).isOpen := by
          have : (L j).party ∈ l₁.task.partyList := (w2 j hj).like.t ▸ mem_olds.2 (mem j hj)
          simp [putLink, w4 j hj, k2, this]
        have shown : shownAt s bb = points := funext fun j => by
          by_cases hj : j ∈ l.task.parties \ G.corrupt
          swap
          · exact other j hj
          have fl : (L j).fields = [.echo name (L j).task.partyList (L j).task.partyList w []] := by rw [w4 j hj, k2, (w2 j hj).like.t]
          obtain ⟨a, a1, -⟩ := w5 j hj
          have := entry_cut g₁ (w6 j hj) (op j hj) (w2 j hj).at' a1 (mem j hj) fl
          have p3 := (pts j hj).2.2 _ _ _ fl
          rw [(w2 j hj).like.t, (w2 j hj).seat] at p3
          rw [shownAt, if_neg u, hb j hj, ← (same j hj).1]
          simp only [points, pointsOf, u, if_false, hM j hj]
          rw [p3]
          exact ((w2 j hj).seat ▸ this).symm
        exact ⟨op, shown, .inr ⟨u', ⟨_, _, k2⟩, fun j => by simpa [shownAt, points, pointsOf, u', ne] using congrFun shown j⟩⟩
      · exact absurd k1 k5
    refine ite_gives (fun _ => Gives.pure (.inr ⟨le, fun j hj => ?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩)) fun _ => ?_
    · obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
      obtain ⟨d', hd', hn⟩ := of_decide_eq_true hn
      exact ⟨(mem_sort _).2 (ov.1 (mem_olds.1 hj)), by_contra fun hc => hn ((congrFun shown j).symm.trans (due' j (mem_sdiff.2 ⟨mem_olds.1 hj, hc⟩) d' hd'))⟩
    have te : tested l.task s bb = if s.lists ∨ s.echo = ∅ then fit G.point l.task.parties l.task.f points else some 0 := by rw [tested, shown]
    change Gives k g (Option.elim (if s.lists ∨ s.echo = ∅ then fit G.point l.task.parties l.task.f points else some 0) _ _) _ _ _
    rw [← te]
    rcases e' : tested l.task s bb with _ | f₀
    · refine Gives.pure (.inr ⟨le, nofun, nofun, ⟨List.nodup_nil, nofun⟩, fun x hx => ?_⟩)
      cases hx
      rw [te] at e'
      split_ifs at e' with hl
      simp only [Option.isSome_some, if_true, Task.after_plain k0]
      rw [Task.partyList, sort_toFinset]
      exact ⟨by have := fits hl; rwa [shown] at this, e'⟩
    refine ite_gives (fun h => absurd h ne) fun _ => (taking_yields F ok law g₁ (l := l₁) bt _).then ?_
    have got : (if s.spread then fun j => codeword l₁.task.f (points j) (G.point l₁.party) else
        (heardAs g l₁ (cutOf l₁ (ByteBlame.formReply l₁ M [])) (ByteBlame.formReply l₁ M []).common noWires).list) = gotBy l.task s bb l.party := by
      funext j; unfold gotBy
      rcases kind with ⟨u, -, u'⟩ | ⟨u, ⟨_, _, h⟩, u'⟩
      · simp only [u, if_true, u', points, pointsOf, true_or]; rfl
      · obtain ⟨cs, all⟩ := F.cuts G g l₁ M [] 0 ok.1 bt fit' ⟨by simp [h], by simp [h], by simp [h]⟩
        obtain ⟨ps, c0, -, -, -, c5, -⟩ := all l₁ rfl rfl rfl hi
        simp only [u, if_false, u', cutOf, c0, Option.getD_some, c5 _ _ _ _ h rfl, Bool.false_eq_true]; rfl
    dsimp only
    rw [got]
    have ak := next' f₀ (heardAs g l₁ (cutOf l₁ (ByteBlame.formReply l₁ M [])) (ByteBlame.formReply l₁ M []).common noWires) e' ne
    have door₂ := door_next (key := key) (L := fun j => putLink (L j) ((s₁ j).body (o j))) (E := E) (s' := s') (k' := f') (e := e) (K := K)
      (τ := (List.range l₁.live).countP fun n => (f₀ 0 n).1 = 1) (m := m₁) (c := c') F ok law g₁ (l := l₁) bt k0 ov.1 hi big fit'
      ⟨fun j hj => ⟨(w2 j hj).seat, ?_, w4 j hj, hM j hj ▸ wrote_put (w7 j hj)⟩, fun _ j hj j' hj' d => ?_,
        fun j hj j' hj' => (w3 j hj).2.trans (w3 j' hj').2.symm⟩ kind (fun j hj => ?_) ln keeps
      (fun x hx => ⟨le.1 (sub hx), fun j hj e => far _ fz x hx (putLink (L j) ((s₁ j).body (o j))) (e ▸ w6 j hj) (w2 j hj).like.tries⟩) fz fun h4 => ?_
    · refine (ih _ _ (e := e + 1) g₁ ?_ ?_ ?_ ?_ (pair.grown gr) door₂ (akin_head ak) (fun _ h _ => h ▸ ak) (.inl ⟨rfl, rfl, trivial⟩)
        (fun h => ?_) (List.Subset.trans sub le.1) far).mono fun y' m' z' h => h.imp_right fun h => ⟨le.trans h.1, ?_⟩
      · rfl
      · rfl
      · exact Nat.le_succ_of_le big
      · refine cnt.imp (fun h => ⟨h.1, congrArg (· + 1) h.2.1, by omega, h.2.2.2⟩) fun h => ⟨h.1, ?_, by omega, h.2.2.2⟩
        show e + 1 + l.start = l.n + 1
        omega
      · split_ifs at h with u
        · have := sp.1 u; omega
        · cases h
      · rcases y' with y' | ⟨b, l', c''⟩
        · exact h.2
        · obtain ⟨_, rfl, u1, u2, u3⟩ := h.2
          refine ⟨_, ho, u1, u2, fun b' hb' => ?_⟩
          obtain ⟨v1, v2, v3, v4, v5, v6⟩ := u3 b' hb'
          refine ⟨v1, v2, v3, v4, fun h0 => (v5 h0).trans ?_, v6⟩
          show liveAt s l.live = l.live
          unfold liveAt; split
          · have := gv _ ‹_›; rcases cnt with h | h
            exacts [by omega, absurd h0 h.1]
          · rfl
    · have u := (w2 j hj).like; exact ⟨u.t, u.parts, u.rid, u.dg, u.nu, u.audited, u.n, u.start, u.tries⟩
    · obtain ⟨x, u1, u2⟩ := (pair.grown gr) j hj j' hj' d
      exact ⟨x, by rw [← u1, ← (w2 j hj).keys]; rfl, by rw [← u2, ← (w2 j' hj').keys]; rfl⟩
    · have u := w2 j hj
      refine ⟨(raw j hj).1 (by rw [w8 j hj]; rfl), w6 j hj, op j hj, ⟨⟨u.like.t, u.like.parts, u.like.rid, u.like.dg, u.like.nu,
        u.like.audited, u.like.n, u.like.start, u.like.tries⟩, u.seat, u.keys, u.at'⟩, (w3 j hj).1, ?_, hb j hj, ?_, hb j hj ▸ (h' j hj).2.1⟩
      · rw [hb j hj, ← (same j hj).1]; rfl
      · rw [hb j hj, ← (same j hj).1, ← (same j hj).2]; exact w5 j hj
    · have u : ¬ s.spread := fun h => by have := sp.1 h; omega
      rw [te, if_pos (.inl (ls h4))] at e'
      refine ⟨u, ?_⟩
      rw [fit_agrees (y := points) fun j hj => by
        rw [gotBy, if_neg u, if_pos hj, ← shown, shownAt, if_neg fun h => h.elim u ne], show fit G.point l₁.task.parties l₁.task.f points = _ from e']
      rfl
end MoulinMajority.WithoutKeyFile.Gate
