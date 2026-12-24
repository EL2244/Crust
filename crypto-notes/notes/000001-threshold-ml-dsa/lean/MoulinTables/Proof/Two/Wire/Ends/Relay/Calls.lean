import MoulinTables.Proof.Two.Wire.Ends.Relay.Send

/-! # The relation between the two sides, and the calls that pass on -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The sums of Commit. -/
def sumsOf (μ : Vec 5 Fq) (y : p.Party → Pair) (a : Name) : Vec 5 Fq × Vec 6 Fq :=
  (fun i => ∑ j ∈ p.wide a i \ C, ((y j).1 i : Fq) - μ i, fun i => ∑ j ∈ p.narrow a i \ C, ((y j).2 i : Fq) + key.1.2.app μ i)
/-- The board, the notes of the translator and the book of the ideal steps follow one desk. -/
structure Tied (s : State R) (Bd : Board R) (M : Notes R) (B : Book p) : Prop where
  inv : Inv C g key s Bd
  book : ∃ ρ, s.desk.book = swap B ρ
  ideal : Ideal C C' B
  alike : Alike Bd.toNotes M
  known : Known g key B s.vault M.toss rest
  sums : ∀ a ∈ B.committed, .attempt a ∈ B.made ∧ M.sums a = sumsOf C key (s.vault.attempts a).mask (s.noise a) a
  passed : M.passed ⊆ B.passed
  quiet : Quiet C M
  marked : Marked g key Bd B s.vault
def Rel (s : Left R) (t : Right R) : Prop :=
  t.1.1 = s.1.desk ∧ t.2.1 = s.2.2.1 ∧ t.2.2.2 = s.1.vault ∧ Tied g C C' key s.1 s.2.1 t.1.2 t.2.2.1

/-- Notes the coin that a reply shows. -/
def learn (M : Notes R) : (x : Call p) → x.Reply → Notes R
  | .list _ l, r => (r.bind id).elim M fun κ => { M with toss := update M.toss l.coin κ }
  | _, _ => M
theorem relay_call {W : Desk R} {x} (hx : W.Admits x) (named M) : relay C C' Q (.call x named) (W, M) = pass (.inr x) >>= fun r' =>
    copy (keyIn x r') (Book.step C C' Q x W.book) >>= fun o => let r := if Late x then o.1 else r'; let n := W.note named o.2 x r
      n.2.elim (pure ((r, none), n.1, learn M x r')) fun m => copy none (n.1.picks m.2) >>= fun cs =>
        (fun u => ((r, some ⟨m.2, u.1⟩), n.1, u.2)) <$> relaySend C C' (n.1.setting cs) (learn M x r') m.1 m.2 := by
  rw [relay, if_pos hx]
  refine congrArg _ (funext fun r' => congrArg _ (funext fun ⟨r, B⟩ => ?_))
  cases x
  all_goals
    simp only [Late, learn, Bool.false_eq_true, if_false, if_true]
    rcases (W.note named B _ _).2 with _ | ⟨j, l⟩
    · rfl
    · simp only [Option.elim_some, relaySend, tail, _root_.map_bind, Functor.map_map]
      refine congrArg _ (funext fun cs => ?_)
      cases l <;> simp only [bind_assoc, pure_bind, map_eq_pure_bind] <;> rfl
theorem note_book (W : Desk R) (named B x r) : (W.note named B x r).1.book = B := by cases x <;> first | rfl | (cases r <;> rfl)
theorem learn_alike {M M' : Notes R} (m : Alike M M') (x r) : Alike M (learn M' x r) ∧ (learn M' x r).sums = M'.sums := by
  unfold learn; split
  · next r => cases r.bind id <;> exact ⟨⟨m.who, m.sent, m.points, m.passed, m.set, m.answers⟩, rfl⟩
  · exact ⟨m, rfl⟩

variable {g C C' Q key} (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {s : State R} {Bd : Board R} {M : Notes R} {B B' : Book p} {V' : Vault p}
  (t : Tied g C C' key s Bd M B)
include t
theorem Tied.keyed : ∀ k ∈ B.key, k = key.pub := by obtain ⟨ρ, e⟩ := t.book; have := t.inv.1.keyed; rwa [e] at this
theorem Tied.kept {x r} (go : Goes g key (Vault.answer key) C C' Q B s.vault x r B' V') (hx : ∀ a u, x ≠ .commit a u) {M' : Notes R} (e : M'.sums = M.sums) :
    ∀ a ∈ B'.committed, .attempt a ∈ B'.made ∧ M'.sums a = sumsOf C key (V'.attempts a).mask (s.noise a) a := fun a h => by
  obtain ⟨f₁, f₂, -, f₃, -⟩ := goes_keeps go
  obtain ⟨u, w⟩ := t.sums a (f₃ hx ▸ h)
  exact ⟨f₁ u, by rw [e, w, f₂.attempts a u]⟩
/-- An attempt that a message claims is live in a complete list. -/
theorem Tied.claims {W : Desk R} {j v cs a} (h : Ideal C C' B') (st : Stay B B') (k : Keeps' B s.vault V') (pk : Picked g key V' v cs)
    (ag : (v.list.signers \ C).erase j ⊆ Bd.who (.step v) → B'.Agreed C v) (f : Formed v.list) (made : ∀ y, Names v.list y → y ∈ B.made) :
    ((v.list.signers \ C).erase j ⊆ Bd.who (.step v) → ∃ r, B'.records v.list.coin = some r ∧ r.list = v.list) ∧
    (Bd.Claims C (listJob key W V' v.list cs) j v a →
      ∃ r i, B'.records v.list.coin = some r ∧ r.list = v.list ∧ At v.list a i ∧ LiveAt g key V' v.list i) := by
  have one (e) := h.2.complete v.list f fun k u => (h.2.called k _ (ag e k u)).2.1
  refine ⟨one, fun ⟨c, w, I, d, i, hi, lv, e⟩ => ?_⟩
  obtain ⟨r, a₁, a₂⟩ := c.elim (fun c => let ⟨r, b, c⟩ := t.marked.opened _ c; let ⟨r', d, e⟩ := st _ r b; ⟨r', d, e.trans c⟩) one
  refine ⟨r, i, a₁, a₂, ?_⟩
  rcases d with ⟨rfl, rfl⟩ | ⟨d, wl⟩
  · obtain ⟨x, hx, -⟩ := picked_at pk hi
    exact ⟨⟨x, hx, (attemptAt_at hx).symm.trans e⟩, ((job_live pk hi.le).1 lv).2⟩
  · obtain ⟨b, pw⟩ := (t.inv.2.jobs (.step w)).2 I d
    obtain ⟨x, hx, -⟩ := picked_at pw hi
    rw [b] at lv
    rw [← wl] at made ⊢
    exact ⟨⟨x, hx, (attemptAt_at hx).symm.trans e⟩, ((job_live pw hi.le).1 lv).2.keeps made k⟩
include ok hC hf
/-- The message that an admitted call sends. -/
theorem Tied.send {x r r' named ρ j l cs} (go : Goes g key (Vault.answer key) C C' Q B s.vault x r B' V') (sp : Shape x r r')
    (hn : (s.desk.note named (swap B' ρ) x r').2 = some (j, l)) {W : Desk R} (pk : ∀ v, l = .step v → Picked g key V' v cs)
    (al : Fresh C Bd j (jobOf key W V' s.noise cs l) l → Bd.Allows C (.send j l (jobOf key W V' s.noise cs l))) (T) :
    let J := jobOf key W V' s.noise cs l
    Fresh C Bd j J l ∧ (∀ N B'', Stay B' B'' → Marked g key (Bd.note C N j l J) B'' V') ∧ Coupled (Sent g C C' key B' V' (learn M x r) j l) 1 0
      (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C Bd.toNotes l) j l) j l) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) (learn M x r) j l) (T, B', V')) := by
  have h' := goes_ideal ok hC hf t.ideal go
  obtain ⟨f₁, f₂, f₃, -, f₄⟩ := goes_keeps go
  obtain ⟨ρ₀, e₀⟩ := t.book
  have fl := t.inv.2; have kp := t.inv.1
  have wl (i u) : i ∈ M.who (.list u) ↔ ({ list := u } : View p) ∈ B.called i := by rw [← t.alike.who, fl.lists, e₀]; rfl
  have ws (i u) : i ∈ Bd.who (.step u) ↔ u.steps ≠ [] ∧ u ∈ B.called i := by rw [fl.steps, e₀]; rfl
  cases x with
  | list i u =>
    obtain ⟨r', rfl⟩ : ∃ a, r' = some a := by cases r' with | none => cases hn | some a => exact ⟨a, rfl⟩
    cases hn
    have ag : (jobOf key W V' s.noise cs (.list u)).setting.named (.coin u.coin) = (W.setting cs).named (.coin u.coin) := if_pos (.inl rfl)
    have mk (st : Stay B B') (N B'') (st' : Stay B' B'') : Marked g key (Bd.note C N j (.list u) (jobOf key W V' s.noise cs (.list u))) B'' V' :=
      let m := t.marked.frame t.known (st.trans st') f₂; ⟨m.opened, m.claimed⟩
    have ps : M.passed ⊆ B'.passed := f₄ (fun _ e => by cases e) ▸ t.passed
    cases go with
    | refused => cases sp.1 rfl
    | list a b =>
      refine ⟨trivial, mk (.same rfl), send_plain (fun _ e => by cases e) (fun _ e => by cases e) t.alike
        (msg_list C C' ag ⟨t.alike.who, t.alike.sent, t.alike.points, t.alike.passed, t.alike.set, t.alike.answers⟩ fun e => (b fun k hk => ?_).elim) h'
        (t.known.quiet rfl f₁ f₂) ps t.quiet T⟩
      exact (send_called ..).2 ((Classical.em (k = j)).symm.imp (fun n => (wl ..).1 (e (mem_erase.2 ⟨n, hk⟩))) fun e => ⟨e, rfl⟩)
    | complete a b c =>
      obtain rfl := (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 c)).1
      have al := (learn_alike t.alike (.list j u) (some (some (s.vault.coins u.coin)))).1
      have kn := t.known.complete ok hC hf t.ideal a b (u.msg :: B.signed)
      exact ⟨trivial, mk kn.2, send_plain (fun _ e => by cases e) (fun _ e => by cases e) al
        (msg_list C C' ag ⟨al.who, al.sent, al.points, al.passed, al.set, al.answers⟩ fun _ => (update_self ..).trans (by simp only [learn, Option.bind, id, Option.elim, update_self]; rfl)) h' kn.1
        ps t.quiet T⟩
  | step i n toss more =>
    obtain ⟨r', rfl⟩ : ∃ a, r' = some a := by cases r' with | none => cases hn | some a => exact ⟨a, rfl⟩
    have ps : M.passed ⊆ B'.passed := f₄ (fun _ e => by cases e) ▸ t.passed
    have main {o} (ho : B.lists i n = some o) (hd : Steps o more) (e : B'.lists = (answered B i n o toss more).lists)
        (ec : B'.called = (answered B i n o toss more).called) (st : Stay B B') {e'} (kn : Known g key B' V' M.toss e')
        (fin : ∀ v, v = next o toss more → Picked g key V' v cs → v.steps.sum ≤ v.list.positions.length →
          ((v.list.signers \ C).erase i ⊆ M.who (.step v) → V'.coins v.list.coin = M.toss v.list.coin) → i ∈ v.list.signers \ C ∧ i ∉ M.who (.step v) →
          ((v.list.signers \ C).erase i ⊆ M.who (.step v) → B'.Agreed C v) → let J := listJob key W V' v.list cs
          Coupled (Sent g C C' key B' V' M i (.step v)) 1 0
            (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C Bd.toNotes (.step v)) i (.step v)) i (.step v)) (T, ()))
            (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) M i (.step v)) (T, B', V'))) :
        let J := jobOf key W V' s.noise cs l
        Fresh C Bd j J l ∧ (∀ N B'', Stay B' B'' → Marked g key (Bd.note C N j l J) B'' V') ∧ Coupled (Sent g C C' key B' V' M j l) 1 0
          (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C Bd.toNotes l) j l) j l) (T, ()))
          (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) M j l) (T, B', V')) := by
      replace hn : (B'.lists i n).map _ = _ := hn
      rw [e, send_lists, if_pos ⟨rfl, rfl⟩] at hn
      obtain ⟨e₁, rfl⟩ : j = i ∧ l = .step (next o toss more) := by cases hn; exact ⟨rfl, rfl⟩
      subst j
      obtain ⟨oi, oj⟩ := t.ideal.1.lists _ n o ho
      obtain ⟨oc, os, -⟩ := t.ideal.2.opened _ n o ho
      have fo := (t.ideal.1.joined _ _ oj).2
      set v := next o toss more with hv
      have ag (u : (v.list.signers \ C).erase i ⊆ Bd.who (.step v)) : B'.Agreed C v := fun k hk => by
        rw [ec]; exact (send_called ..).2 ((Classical.em (k = i)).symm.imp (fun n => ((ws ..).1 (u (mem_erase.2 ⟨n, hk⟩))).2) fun e => ⟨e, rfl⟩)
      have made (y) (hy : Names v.list y) : y ∈ B.made := by
        have := (kp.marks i y ((kp.called i o.view (by rw [e₀]; exact oc)).2.2.1 y hy)).2.1; rwa [e₀] at this
      have cl (a) := t.claims (W := W) (a := a) h' st f₂ (pk v rfl) ag fo made
      have mk := t.marked.frame t.known st f₂
      have fr : Fresh C Bd i (listJob key W V' v.list cs) (.step v) := fun a c => (Classical.em _).imp_right fun u => by
        obtain ⟨l', u⟩ := Option.ne_none_iff_exists'.1 u
        obtain ⟨r₁, i₁, a₁, a₂, a₃, a₄⟩ := (cl a).2 c
        obtain ⟨r₂, i₂, b₁, b₂, b₃, b₄⟩ := mk.claimed a l' u
        rw [u, ← b₂, ← a₂, live_once h'.1 kn a₁ b₁ (a₂ ▸ a₃) (b₂ ▸ b₃) (a₂ ▸ a₄) (b₂ ▸ b₄)]
      refine ⟨fr, fun N B'' st' => Marked.frame (B := B') ⟨fun l' u => ?_, fun a l' u => ?_⟩ kn st' (.grown (.refl _)),
        fin v rfl (pk v rfl) (by have := hd.1; simp only [hv, next, List.sum_append, List.sum_singleton, ← os]; exact this) (fun u => ?_)
          ⟨mem_sdiff.2 ⟨(t.ideal.2.called _ _ oc).1, (al fr).1⟩, t.alike.who ▸ (al fr).2.1⟩ fun u => ag (t.alike.who ▸ u)⟩
      · replace u : l' ∈ ite _ _ _ := u
        split_ifs at u with w
        · exact u.elim (fun u => u ▸ (cl 0).1 w.2) (mk.opened l')
        · exact mk.opened l' u
      · replace u : ite _ _ _ = some l' := u
        split_ifs at u with w
        · exact Option.some.inj u ▸ (cl a).2 w
        · exact mk.claimed a l' u
      · obtain ⟨r, a, b⟩ := (cl 0).1 (t.alike.who ▸ u)
        have := (kn _ r a).toss
        rw [b] at this; exact this.1.symm.trans this.2.symm
    cases go with
    | refused | shut => cases sp
    | @step _ _ _ _ o _ chals ho hd gr hc pk' no =>
      have kn := t.known.quiet (B' := answered B i n o toss more) rfl f₁ f₂
      refine main ho hd rfl rfl (.same rfl) kn fun v hv pk sh tv hj ag => send_idle pk sh t.alike tv t.quiet hj ps h' kn (fun e => ?_) T
      obtain ⟨oi, oj⟩ := t.ideal.1.lists _ n o ho
      subst hv
      obtain ⟨r, a, b⟩ := h'.2.complete _ (t.ideal.1.joined _ _ oj).2 fun k u => (h'.2.called k _ (ag e.1 k u)).2.1
      exact no r (oi ▸ a) ⟨ag e.1, e.2.trans (by rw [(kn _ r a).toss.1, b]; rfl)⟩
    | @ready _ _ _ _ o _ r chals ho hd gr hc pk' hr ha ht =>
      have kn := t.known.ready t.ideal ho hd gr hc pk' hr ha ht
      obtain ⟨rl, rm⟩ := t.ideal.2.aligned t.ideal.1 ho toss more hr ha ht
      obtain ⟨oi, oj⟩ := t.ideal.1.lists _ n o ho
      obtain ⟨oc, os, -⟩ := t.ideal.2.opened _ n o ho
      have hk : B.key ≠ none := by have := (kp.marks i _ ((kp.called i o.view (by rw [e₀]; exact oc)).2.2.1 _ (.inl rfl))).2.2.2.2; rwa [e₀] at this
      refine main ho hd rfl rfl (.note hr rfl rfl) kn fun v hv pk sh tv hj ag => ?_
      subst hv
      refine send_walk pk sh t.alike tv t.quiet hj ps ok hC hf h' hk ?_ (fun k hk => ?_)
        ⟨_, (note_records ..).trans (if_pos oi), rl, ht.symm, by simp [next, rm, hc, os]⟩ (t.ideal.1.joined _ _ oj).2.short T
      · rwa [show (next o toss more).list.coin = n from oi, show sent (next o toss more) = o.sent by simp [sent, next, os]]
      · rw [← t.alike.who, ws]
        exact ⟨by simp [next], ((send_called ..).1 (ha k (mem_of_mem_erase hk))).resolve_right fun e => ne_of_mem_erase hk e.1⟩
  | hold => cases hn
  | _ => first | cases hn | (cases r' <;> cases hn)

end MoulinTables.Two.Wire.Ends.Relay
