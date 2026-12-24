import RimeEarned.Witness.SignClaims
import RimeEarned.Witness.Plays
import RimeCapped.Witness.Honest
import RimeCapped.Witness.Wins
/-! # The honest run with earned responses -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Common RimeCapped Row RimeCapped.Wit
variable {ρ : Row} {α β : Type} {pr : Price} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {y : Pair}
  {S S' : Fin ρ.T → Both ρ}

variable (pr O i a y) in
/-- The caller's code p can give v and take all parties from S to S'. The game holds the party i, whose piece is y. -/
def Teamed (p : Team D α) (S : Fin ρ.T → Both ρ) (v : α) (S' : Fin ρ.T → Both ρ) : Prop :=
  ∃ s s', Can O.rel ((p s).serve (party pr D i a y) (S i)) ((v, s'), S' i) ∧ ∀ l ≠ i, s l = S l ∧ s' l = S' l
theorem Teamed.pure {b v : α} (c : Teamed pr O i a y (pure b) S v S') : v = b ∧ S' = S := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨⟨rfl, rfl⟩, e'⟩ : (v = b ∧ s' = s) ∧ S' i = S i := by simpa using (show ((v, s'), S' i) = ((b, s), S i) from c)
  exact ⟨rfl, funext fun l => if h : l = i then h ▸ e' else (e l h).2.symm.trans (e l h).1⟩
theorem Teamed.bind {p : Team D α} {f : α → Team D β} {v} (c : Teamed pr O i a y (p >>= f) S v S') :
    ∃ b T, Teamed pr O i a y p S b T ∧ Teamed pr O i a y (f b) T v S' := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨⟨⟨b, t⟩, u⟩, c, c'⟩ := can_bind.1 (serve_seq (party pr D i a y) (p s) (fun r => f r.1 r.2) (S i) ▸ c)
  exact ⟨b, update t i u, ⟨s, t, by rwa [update_self], fun l h => ⟨(e l h).1, (update_of_ne h ..).symm⟩⟩,
    t, s', by rwa [update_self], fun l h => ⟨(update_of_ne h ..).symm, (e l h).2⟩⟩
theorem Teamed.lift {p : Lead D α} {b v} (k : Reads (passing_host (pr := pr) (i := i) (a := a) (x := y) O) p b)
    (c : Teamed pr O i a y (liftM (sentBy D true p : Asks D α)) S v S') : v = b ∧ S' = S := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq (party pr D i a y) (sentBy D true p) (fun r => Pure.pure (r, s)) (S i) ▸ c)
  obtain ⟨rfl, e'⟩ := k.eq _ _ (serve_sentBy p _ ▸ c)
  exact Teamed.pure (b := u.1) ⟨s, s', e' ▸ c', e⟩
theorem Teamed.send {m : Request ρ Bool} {l v} (c : Teamed pr O i a y (fun s => if l = i then (·, s) <$> call m else
    (fun r => (r.1, update s l r.2)) <$> sentBy D true (byCode D (party pr D l a (x l) m (s l)))) S v S') :
    Can O.free.rel (party pr D l a (update x i y l) m (S l)) (v, S' l) ∧ ∀ k ≠ l, S' k = S k := by
  obtain ⟨s, s', c, e⟩ := c
  split_ifs at c with h
  · subst h
    simp only [serve_map, serve_call, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    rw [update_self, e']
    exact ⟨c.free, fun k h => (e k h).2.symm.trans (e k h).1⟩
  · simp only [serve_map, serve_sentBy, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    obtain ⟨c, e''⟩ := (passing_host O).byCode c
    rw [update_of_ne h, ← (e l h).1, ← (e l h).2, update_self]
    refine ⟨c, fun k hk => if h' : k = i then h' ▸ e'.trans e''.symm else ?_⟩
    rw [← (e k h').2, update_of_ne hk, (e k h').1]
theorem Teamed.turn {m : Request ρ Bool} {v} (c : Teamed pr O i a y (turn pr D i a x m) S v S') :
    ∀ l, Can O.free.rel (party pr D l a (update x i y l) m (S l)) (v l, S' l) := by
  suffices h : ∀ n (e : Fin n → Fin ρ.T), Injective e → ∀ S v, Teamed pr O i a y (each n fun k s => if e k = i then (·, s) <$> call m else
      (fun r => (r.1, update s (e k) r.2)) <$> sentBy D true (byCode D (party pr D (e k) a (x (e k)) m (s (e k))))) S v S' →
      (∀ k, Can O.free.rel (party pr D (e k) a (update x i y (e k)) m (S (e k))) (v k, S' (e k))) ∧ ∀ l, (∀ k, l ≠ e k) → S' l = S l from
    (h _ id injective_id S v c).1
  intro n e inj S v c
  induction n generalizing S with
  | zero => exact ⟨fun k => k.elim0, fun l _ => congrFun c.pure.2 l⟩
  | succ n ih =>
    obtain ⟨b, T, c₁, c⟩ := c.bind
    obtain ⟨w, T', c₂, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    have ne (k : Fin n) : e k.succ ≠ e 0 := inj.ne (Fin.succ_ne_zero k)
    obtain ⟨p₁, f₁⟩ := c₁.send
    obtain ⟨p₂, f₂⟩ := ih (fun k => e k.succ) (inj.comp (Fin.succ_injective n)) T w c₂
    refine ⟨Fin.cases ?_ fun k => f₁ _ (ne k) ▸ p₂ k, fun l h => (f₂ l fun k => h _).trans (f₁ l (h 0))⟩
    rw [f₂ _ fun k => (ne k).symm]; exact p₁
theorem Teamed.obind {p : OptionT (Team D) α} {f : α → OptionT (Team D) β} {o} (c : Teamed pr O i a y (p >>= f).run S o S') :
    ∃ b T, Teamed pr O i a y p.run S b T ∧ (b = none → o = none ∧ S' = T) ∧ ∀ v, b = some v → Teamed pr O i a y (f v).run T o S' := by
  rw [OptionT.run_bind] at c
  obtain ⟨_ | b, T, c, c'⟩ := Teamed.bind (p := p.run) c
  · exact ⟨_, _, c, fun _ => c'.pure, nofun⟩
  · exact ⟨_, _, c, nofun, fun _ e => Option.some.inj e ▸ c'⟩
theorem Teamed.nbind {b : Option α} {f : α → OptionT (Team D) β} {o v} (e : b = some v) (c : Teamed pr O i a y (need b >>= f).run S o S') :
    Teamed pr O i a y (f v).run S o S' := by
  obtain ⟨_, T, c, -, k⟩ := c.obind
  exact c.pure.2 ▸ k v (c.pure.1.trans e)
theorem Teamed.lbind {p : Team D α} {f : α → OptionT (Team D) β} {o} (c : Teamed pr O i a y (liftM p >>= f).run S o S') :
    ∃ b T, Teamed pr O i a y p S b T ∧ Teamed pr O i a y (f b).run T o S' := by
  obtain ⟨_, T, d, -, k⟩ := c.obind
  obtain ⟨u, T', d', e⟩ := Teamed.bind (p := p) (f := fun a => Pure.pure (some a)) d
  exact ⟨u, T', d', e.pure.2 ▸ k u e.pure.1⟩
theorem Teamed.read {p : Lead D α} {b} {f : α → OptionT (Team D) β} {o} (k : Reads (passing_host (pr := pr) (i := i) (a := a) (x := y) O) p b)
    (c : Teamed pr O i a y (liftM (sentBy D true p : Asks D α) >>= f).run S o S') : Teamed pr O i a y (f b).run S o S' := by
  obtain ⟨u, T, d, c'⟩ := Teamed.lbind (p := liftM (sentBy D true p : Asks D α)) c
  obtain ⟨rfl, rfl⟩ := d.lift k
  exact c'
/-- A round whose replies all come. -/
theorem Teamed.all [Inhabited α] {p : Team D (Fin ρ.T → Option α)} {f : (Fin ρ.T → α) → OptionT (Team D) β} {o}
    (c : Teamed pr O i a y (all D p >>= f).run S o S') :
    ∃ v T, Teamed pr O i a y p S v T ∧ ∀ w : Fin ρ.T → α, (v = fun l => some (w l)) → Teamed pr O i a y (f w).run T o S' := by
  rw [Wit.all, bind_assoc] at c
  obtain ⟨v, T, d, c'⟩ := c.lbind
  exact ⟨v, T, d, fun w e => c'.nbind (every_eq_some.2 e)⟩
/-- A request of the base that (E0) lets pass at all parties. -/
theorem Teamed.same (hO : O.free = O) {m : Move ρ} {v} {r : Fin ρ.T → m.Reply D × State ρ} (c : Teamed pr O i a y (Wit.turn pr D i a x (.base true m)) S v S')
    (t : ∀ l, turned D (S l).2 true m = none) (k : ∀ l, Is O.rel (step D l a (update x i y l) m (S l).1) (r l)) :
    v = (fun l => (r l).1) ∧ S' = fun l => ((r l).2, after pr D (S l).2 true m (r l).1) :=
  have h l := Goes.step (pr := pr) (m := m) (v := v l) (u' := S' l) (by rw [Goes, serve_call]; exact hO ▸ c.turn l) (t l) (k l)
  ⟨funext fun l => (h l).1, funext fun l => (h l).2⟩

variable {t : Vec 6 Fq} {gid : Dig} {n cr ω : ℕ} {σ : ℕ → Finset (Fin ρ.K)} {msg : Bytes}
/-- The state of the party l after Commit and Open of one more session. -/
def grown (pr : Price) (B : Begun O a.2 gid) (l : Fin ρ.T) (u : Both ρ) : Both ρ :=
  ({ u.1 with
    sessions := u.1.sessions ++ [.opened ⟨B.committed l, u.1.books.next, B.list, B.S, O.C (.view gid B.list B.S)⟩]
    books := (u.1.books.opened ρ.ns).drawn ρ.K }, (u.2.born true).earn pr true)
theorem Teamed.opens (hO : O.free = O) (L : ∀ l tk, O.commit l a.2 gid tk ≠ none) (M : ∀ l, Mid t gid n cr σ (S l)) {o}
    (c : Teamed pr O i a y (opens pr D i a x n).run S o S') :
    ∃ B : Begun O a.2 gid, o = some (B.list, B.S, B.sd) ∧ S' = fun l => grown pr B l (S l) := by
  obtain ⟨v, T, c₁, c⟩ := Teamed.all c
  have g l := Goes.call (pr := pr) (m := .commit) (v := v l) (u' := T l) (by rw [Goes, serve_call]; exact hO ▸ c₁.turn l) rfl
  choose _ tk _ e using fun l => can_answer_commit (x := update x i y l) (M l).gid (g l).1
  choose u hu using fun l => Option.ne_none_iff_exists'.1 (L l (tk l))
  obtain ⟨B, hB, e'⟩ := begun_of (c := fun l => (u l).1) fun l => by rw [hu]; rfl
  have hv : v = fun l => some ((B.list l).1, (B.list l).2, B.sent l) := funext fun l => by
    rw [show v l = _ from congrArg (·.1) (e l), hB, congrFun e' l]; rfl
  obtain rfl : T = fun l => ({ (S l).1 with sessions := (S l).1.sessions ++ [.committed (B.committed l)] }, (S l).2.born true) := funext fun l =>
    Prod.ext (by rw [show (T l).1 = _ from congrArg (·.2) (e l), hB]; rfl) (by rw [(g l).2, hv]; rfl)
  obtain ⟨v', T', c₂, c⟩ := Teamed.all (c _ hv)
  obtain ⟨rfl, rfl⟩ := c₂.same hO (fun l => if_pos (owns_last (n := n) (by simp [Purse.born, (M l).owner, List.replicate_succ'])))
    fun l => is_step_open (u := B.committed l) (by exact (M l).gid) (getD_last (M l).len _) B.S rfl
  obtain ⟨rfl, rfl⟩ := (c B.sd rfl).pure
  exact ⟨B, rfl, funext fun l => by simp only [set_last (M l).len]; rfl⟩
theorem Mid.grown {u : Both ρ} (M : Mid t gid n cr σ u) (B : Begun O a.2 gid) (l) : Mid t gid (n + 1) (min pr.C (cr + ρ.K)) σ (grown pr B l u) :=
  ⟨M.key, M.gid, by simp [Wit.grown, M.len], by simp [Wit.grown, Purse.earn, Purse.born, M.owner, List.replicate_succ'],
    by simp [Wit.grown, Purse.earn, Purse.born, M.credit], M.sent⟩
/-- What further sessions leave as it is. -/
def Keeps (n : ℕ) (u u' : Both ρ) : Prop := u'.1.sessions.getD 0 .gone = u.1.sessions.getD 0 .gone ∧ u'.1.approved = u.1.approved ∧ u'.1.flagged = u.1.flagged ∧
  u'.1.books.res = u.1.books.res ∧ u'.1.books.att = u.1.books.att + n * ρ.K ∧ u'.2.copies = u.2.copies
theorem Teamed.refill (hO : O.free = O) (L : ∀ l tk, O.commit l a.2 gid tk ≠ none) (M : ∀ l, Mid t gid 1 (min pr.C (1 * ρ.K)) σ (S l)) {o}
    (c : Teamed pr O i a y (refill pr D i a x n).run S o S') : o = some () ∧ ∀ l, Mid t gid (n + 1) (min pr.C ((n + 1) * ρ.K)) σ (S' l) ∧ Keeps n (S l) (S' l) := by
  induction n generalizing o S' with
  | zero => obtain ⟨rfl, rfl⟩ := c.pure; exact ⟨rfl, fun l => ⟨M l, rfl, rfl, rfl, rfl, by simp, rfl⟩⟩
  | succ n ih =>
    obtain ⟨b, T, c₁, -, c⟩ := c.obind
    obtain ⟨rfl, k⟩ := ih c₁
    obtain ⟨b, T', c₂, -, c⟩ := (c () rfl).obind
    obtain ⟨B, rfl, rfl⟩ := c₂.opens hO L fun l => (k l).1
    obtain ⟨rfl, rfl⟩ := (c _ rfl).pure
    refine ⟨rfl, fun l => ⟨earn_step pr.C ρ.K (n + 1) ▸ (k l).1.grown B l, ?_⟩⟩
    obtain ⟨m, k1, k2, k3, k4, k5, k6⟩ := k l
    refine ⟨Eq.trans ?_ k1, k2, k3, k4, ?_, k6⟩
    · simp only [grown, List.getD_eq_getElem?_getD, List.getElem?_append_left (show 0 < (T l).1.sessions.length by rw [m.len]; omega)]
    · show (T l).1.books.att + ρ.K = _
      rw [k5, Nat.succ_mul, Nat.add_assoc]
/-- The owner of a flagged state with credit enough gets its first response. -/
theorem responds {u u' : Both ρ} {first ready j r v} (M : Mid t gid (n + 1) cr (fun _ => ∅) u) (fl : u.1.sessions.getD 0 .gone = .flagged first ready)
    (hv : ready j = some v) (k : pr.D ≤ cr) (cap : 1 ≤ pr.cap) (c : Can O.rel (party pr D i a y (.respond true 0 [j]) u) (r, u')) :
    r = .sent [v.y.1 + scale v.c (whole y).1] ∧ u'.1 = { u.1 with books := u.1.books.answered (first + j) v.I v.c } ∧ u'.2.copies = u.2.copies := by
  obtain ⟨s, P⟩ := u
  have short : ¬ P.Short pr true [j] := by rw [← M.credit] at k; simpa [Purse.Short] using k
  have sent : P.sent = fun _ => ∅ := M.sent
  rw [party, if_neg (not_not.2 (owns_of M.owner n.succ_pos)), if_neg short] at c
  obtain ⟨_, d, e⟩ := can_map.1 c
  obtain rfl := (is_take O fl (o := some ([v.y.1 + scale v.c (whole y).1], { s with books := s.books.answered (first + j) v.I v.c }))
    (.sbind (if_pos ⟨⟨by simp, by simp, by simpa [sent] using cap, by simp [sent]⟩, by simp [hv]⟩) (by
      simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
      exact Is.obind (p := give D y first ready j s) (u := fun z => some ([z.1], z.2))
        (o := some (v.y.1 + scale v.c (whole y).1, { s with books := s.books.answered (first + j) v.I v.c })) (.sbind hv (.opure _))
        fun _ _ => .opure _))).eq _ d
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨rfl, rfl, rfl⟩

/-- On answers on which no step fails, the run ends with a signature. -/
theorem signing_ends (hO : O.free = O) (L : Lucky O ω a (update x i y) gid msg) (cap : 1 ≤ pr.cap) (enough : pr.D ≤ min pr.C ((n + 1) * ρ.K)) {o}
    (ht : t = ∑ l, image a.2 (whole (update x i y l))) (c : Teamed pr O i a y (signing pr D i a x n ω t gid msg).run (fun _ => (keyed t gid, .empty)) o S') :
    ∃ w z, o = given O ω (.of a t) msg w z ∧ o ≠ none ∧ (S' i).1.key = some t ∧ (S' i).1.approved = [msg] ∧ O.mu (.of a t) msg ++ w1Encode w ∈ (S' i).1.flagged ∧
      (S' i).1.books.res = 1 ∧ (S' i).1.books.att = (n + 1) * ρ.K ∧ (S' i).2.copies = 0 := by
  let X := update x i y; let mu := O.mu (.of a t) msg
  obtain ⟨_, T, c₁, -, c⟩ := c.obind
  have M₀ : Mid (ρ := ρ) t gid 0 0 (fun _ => ∅) (keyed t gid, .empty) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨B, rfl, rfl⟩ := c₁.opens hO L.commits fun _ => M₀
  let b : Books ρ := (Books.empty.opened ρ.ns).drawn ρ.K
  let P : Purse ρ.K Bool := (Purse.empty.born true).earn pr true
  have own : P.Owns 0 true := rfl
  replace c := (c _ rfl).read (.each fun j => (Reads.placed _ _ j).congr (B.placed _ _ _ j))
  obtain ⟨v, T, c₃, c⟩ := Teamed.all c
  obtain ⟨rfl, rfl⟩ := c₃.same hO (r := fun l => (some fun j => (B.kept l j).map (·.1), ⟨some t, some gid, [.refined (B.refined l)], b, [], []⟩))
    (fun _ => if_pos own) fun l => (is_answer_refine O l a (X l) rfl (u := B.opened l) rfl B.sd B.es).congr (by
      rw [Ora.refine, show (B.opened l).list = B.list from rfl, B.lows]; rfl)
  obtain ⟨v, T, c₄, c⟩ := Teamed.all (c _ rfl)
  obtain ⟨rfl, rfl⟩ := c₄.same hO (r := fun l => (some (B.sd' l), ⟨some t, some gid, [.revealed ⟨B.refined l, mu, B.live⟩], b, [msg], []⟩))
    (fun _ => if_pos own) fun l => (is_reveal O l a (X l) rfl (u := B.refined l) rfl msg B.live).congr (by
      rw [if_pos fun j h => by simpa [Begun.refined] using (isSome_every.1 (Option.isSome_map.symm.trans h) l :)]; rfl)
  obtain ⟨v, T, c₅, c⟩ := Teamed.all (c _ rfl)
  let fl l := (List.ofFn (B.ready mu (X l) l)).filterMap (·.map (·.input)) ++ []
  obtain ⟨rfl, rfl⟩ := c₅.same hO (r := fun l => (some fun j => (B.ready mu (X l) l j).isSome,
      ⟨some t, some gid, [.flagged 0 (B.ready mu (X l) l)], b, [msg], fl l⟩))
    (fun _ => if_pos own) fun l => (is_answer_sign O l a (X l) rfl (u := ⟨B.refined l, mu, B.live⟩) rfl B.sd').congr (by
      rw [Ora.sign, show (B.refined l).list = B.list from rfl, B.highs]; rfl)
  have some_flag : ∃ j, ∀ l, (B.ready mu (X l) l j).isSome := by
    obtain ⟨j, e, I, r, K, f⟩ := L.flags B
    exact ⟨j, fun l => by rw [K.ready]; exact congrArg Option.isSome (if_pos (f l _))⟩
  replace c := (c _ rfl).nbind (dif_pos some_flag)
  have hj := some_flag.choose_spec
  generalize some_flag.choose = j at c hj
  obtain ⟨e, I, r, K⟩ := Begun.lives_of_ready (Option.isSome_iff_exists.1 (hj i)).choose_spec
  have hr (l) : B.ready mu (X l) l j = some ⟨I, ((B.Y l j).1, (B.Y l j).2 + r l), mu ++ w1Encode (B.w j e I r), O.ch mu (B.w j e I r)⟩ := by
    have := hj l
    rw [K.ready] at this ⊢
    exact if_pos (by simpa using this)
  obtain ⟨_, T, c₆, -, c⟩ := c.obind
  obtain ⟨rfl, k⟩ := c₆.refill (t := t) (σ := fun _ => ∅) hO L.commits fun l => ⟨rfl, rfl, rfl, rfl, by simp [after, grown, Purse.earn, Purse.born, Purse.empty], rfl⟩
  obtain ⟨v, T', c₇, c⟩ := Teamed.all (c _ rfl)
  obtain ⟨v', T'', c₇, d⟩ := Teamed.bind (p := turn pr D i a x (.respond true 0 [j])) (f := fun v => Pure.pure fun l => single (v l)) c₇
  obtain ⟨rfl, rfl⟩ := d.pure
  have g l := responds (k l).1 (k l).2.1 (hr l) enough cap (hO ▸ c₇.turn l)
  replace c := c (fun l => (B.Y l j).1 + scale (O.ch mu (B.w j e I r)) (whole (X l)).1) (funext fun l => by rw [(g l).1, single])
  replace c := (c.read ((Reads.aimed _ _ j).congr K.aimed)).nbind rfl
  replace c := Teamed.read ((Reads.digest _ _).bind (.challengeOf _ _)) c
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 (L.passes B j e I r K)
  rw [← ht] at hσ
  obtain ⟨rfl, rfl⟩ := (c.nbind (if_pos (given_eq.1 hσ).1)).pure
  obtain ⟨-, k1, k2, k3, k4, k5⟩ := (k i).2
  refine ⟨_, _, (hσ.trans (congrArg some (given_eq.1 hσ).2.symm)).symm, nofun, ?_⟩
  rw [(g i).2.1, (g i).2.2]
  refine ⟨(k i).1.key, k1, k2 ▸ ?_, congrArg (· + 1) k3, k4.trans ?_, k5⟩
  · simp only [fl, List.append_nil, List.mem_filterMap, List.mem_ofFn]
    exact ⟨_, ⟨j, rfl⟩, by rw [hr]; rfl⟩
  · show 0 + ρ.K + n * ρ.K = _
    rw [Nat.succ_mul]; omega
theorem serve_each {σ : Type} (h : (m : Request ρ Bool) → σ → Code D (m.Reply D × σ)) (n) (g : α → β) (l : PMF α) (s : σ) :
    (each n fun _ => g <$> sample l : Asks D _).serve h s = (·, s) <$> each n fun _ => g <$> sample l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, serve_seq, serve_sample, ih, bind_map_left, map_bind, serve_pure, map_pure]
/-- Each honest run ends with a signature, under the sum of the images of pieces that the sampler can give. -/
theorem honest_signs {η γ1 γ2 γ β} (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (cap : 1 ≤ pr.cap)
    (enough : pr.D ≤ min pr.C ((n + 1) * ρ.K)) (F : O.Fits) {l σ s p} (m : some (y, l) ∈ (D.search 64).support)
    (c₀ : Can O.rel ((honest pr D i n 1536 gid msg (a, l)).serve (party pr D i a y) start) (σ, s, p)) :
    ∃ (X : Fin ρ.T → Pair) (input : Bytes), (∀ l, some (X l) ∈ D.piece.support) ∧ s.key = some (∑ l, image a.2 (whole (X l))) ∧ σ ≠ nothing ∧
      (σ.1 = msg ∧ s.approved = [msg] ∧ input ∈ s.flagged ∧ s.books.res = 1 ∧ s.books.att = (n + 1) * ρ.K ∧ p.copies = 0) ∧
      ∀ new, Is O.rel (Verified D new ⟨a, y, σ, s, []⟩) (new ⟨a, y, σ, s, []⟩ input) := by
  have e (x : Fin ρ.T → Pair) : ∑ l, image a.2 (whole (update x i y l)) = image a.2 (whole y) + ∑ l ∈ univ.erase i, image a.2 (whole (x l)) := by
    rw [← add_sum_erase _ _ (mem_univ i), update_self, sum_congr rfl fun l h => by rw [update_of_ne (ne_of_mem_erase h)]]
  simp only [honest, serve_seq, serve_each, bind_map_left, serve_call, serve_map, party, turned, step, answer, after, start, pure_bind, map_pure, Option.elim] at c₀
  simp only [can_bind, can_map, can_each, can_sample] at c₀
  obtain ⟨x, hx, u, d, e'⟩ := c₀
  have hX l : some (update x i y l) ∈ D.piece.support := by
    by_cases h : l = i
    · rw [h, update_self]; exact mem_search m
    obtain ⟨_ | ⟨z, s⟩, m', e⟩ := hx l
    · exact absurd m' (none_notMem_search St.piece)
    · rw [update_of_ne h, e]; exact mem_search m'
  obtain ⟨w, z, g, ne, k, ap, fl, res, att, cp⟩ := signing_ends (pr := pr) (O := O.free) (S' := update u.1.2 i u.2) (o := u.1.1) rfl (lucky_of_steady St Sh pl F hX) cap enough
    (e x).symm ⟨_, u.1.2, by rw [update_self]; exact Can.free d, fun _ h => ⟨rfl, (update_of_ne h ..).symm⟩⟩
  rw [update_self] at k ap fl res att cp
  obtain ⟨rfl, e₂⟩ := Prod.mk.inj e'
  rw [← e₂] at k ap fl res att cp
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 ne
  rw [hσ] at g ⊢
  have h new := is_verified (O := O) (v := ⟨a, y, σ, s, []⟩) k g.symm new
  exact ⟨_, _, hX, k.trans (congrArg some (e x).symm), fun z => ct_ne _ _ (congrArg (·.2.ct) ((given_eq.1 g.symm).2.trans z)),
    ⟨(h fun _ _ => True).2.1, ap, fl, res, att, cp⟩, fun new => (h new).2.2⟩
theorem surely (ρ : Row) (pr : Price) (D : Draws ρ) (η γ1 γ2 γ β n) (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β)
    (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (cap : 1 ≤ pr.cap) (enough : pr.D ≤ min pr.C ((n + 1) * ρ.K)) (i gid msg) :
    signs pr D i n gid msg = 1 := by
  refine pr_one fun O F b c => ?_
  obtain ⟨a, -, c⟩ := can_bind.1 c
  obtain ⟨_ | ⟨y, l⟩, m, c⟩ := can_bind.1 c
  · exact absurd (can_sample.1 m) (none_notMem_search St.piece)
  obtain ⟨⟨σ, s, p⟩, c₀, c⟩ := can_bind.1 c
  obtain ⟨-, input, -, -, -, k, h⟩ := honest_signs St Sh pl cap enough F (can_sample.1 m) c₀
  exact ((h fun _ input => σ.1 = msg ∧ s.approved = [msg] ∧ input ∈ s.flagged ∧ s.books.res = 1 ∧ s.books.att = (n + 1) * ρ.K ∧ p.copies = 0).eq _ c) ▸ k
theorem later_wins {η γ1 γ2 γ β msg'} (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (cap : 1 ≤ pr.cap)
    (enough : pr.D ≤ min pr.C ((2 + 1) * ρ.K)) (zero : D.piece = pure (some 0)) (other : msg' ≠ msg) : plainChance pr D i .approval (later pr D i gid msg msg') = 1 := by
  refine pr_one fun O F b c => ?_
  obtain ⟨a, -, c⟩ := can_bind.1 c
  obtain ⟨_ | ⟨y, l⟩, m, c⟩ := can_bind.1 c
  · exact absurd (can_sample.1 m) (none_notMem_search St.piece)
  obtain ⟨⟨v, s', p'⟩, c₀, c⟩ := can_bind.1 c
  rw [later, serve_seq] at c₀
  obtain ⟨⟨σ, s, p⟩, c₀, c₁⟩ := can_bind.1 c₀
  obtain ⟨X, -, hX, k, ne, ⟨-, ap, -⟩, -⟩ := honest_signs St Sh pl cap enough F (can_sample.1 m) c₀
  rw [if_neg ne, serve_sentBy] at c₁
  obtain ⟨rfl, e⟩ : v = O.blank a msg' ∧ (s, p) = (s', p') := (reads_blank (P := passing_host O) a msg').eq _ _ c₁
  cases e
  have z (l) : X l = 0 := by simpa [zero, pure] using hX l
  have w : whole 0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  have im : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  simp only [z, w, im, sum_const_zero] at k
  dsimp only at c
  rw [k, Option.elim] at c
  exact (can_blank c).2 (by simpa [ap, Ora.blank] using other)

/-! ## Counts of calls -/
section Counts
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {m k : ℕ}
theorem ob {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : p.run.Calls c m) (h' : ∀ a, (f a).run.Calls c k) : (p >>= f).run.Calls c (m + k) := by
  rw [OptionT.run_bind, Option.elimM]
  exact h.bind fun o => by cases o; exacts [trivial, h' _]
theorem lift {p : Prog Q R α} (h : p.Calls c m) : (liftM p : OptionT (Prog Q R) α).run.Calls c m := h.bind (b := 0) fun _ => by trivial
theorem lb {p : Prog Q R α} {f : α → OptionT (Prog Q R) β} (h : p.Calls c m) (h' : ∀ a, (f a).run.Calls c k) : (liftM p >>= f).run.Calls c (m + k) := ob (lift h) h'
theorem nb {p : Option α} {f : α → OptionT (Prog Q R) β} (h' : ∀ a, (f a).run.Calls c k) : (need p >>= f).run.Calls c k :=
  by cases p; exacts [trivial, h' _]
theorem oeach {f : Fin k → OptionT (Prog Q R) α} (h : ∀ i, (f i).run.Calls c m) : (each k f).run.Calls c (k * m) := by
  induction k with
  | zero => trivial
  | succ k ih => exact Prog.Calls.mono (ob (h 0) fun _ => ob (k := 0) (ih fun i => h i.succ) fun _ => by trivial) (by rw [Nat.succ_mul]; omega)
theorem ask1 (z) : (Code.ask D z).Calls (fun _ => true) 1 := .call_one _
theorem hash1 (z) : (Code.hash D z).Calls (fun _ => true) 1 := .call_one _
theorem ask1' (z) : (ask D z).Calls (fun _ => true) 1 := .call_one _
theorem hash1' (z) : (RimeCapped.Wit.hash D z).Calls (fun _ => true) 1 := .call_one _
/-- The most calls of a party's code in one request. -/
def most (ρ : Row) : ℕ := ρ.T + 3 * ρ.K + 8
theorem took {s : State ρ} {h} {f : Session ρ → Step D (β × State ρ)} (e : ∀ u, (f u).run.Calls (fun _ => true) m) : (s.take D h f).Calls (fun _ => true) m := (e _).map
theorem base_calls {l z} {m : Move ρ} {u : Both ρ} (h : (step D l a z m u.1).Calls (fun _ => true) (most ρ)) :
    (party pr D l a z (.base true m) u).Calls (fun _ => true) (most ρ) := by
  rw [party]; cases turned D u.2 true m
  exacts [h.map, trivial]
theorem commit_calls (l z u) : (party pr D l a z (.base true .commit) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  show (answer D l a z .commit u.1).Calls _ _
  rw [answer]; cases u.1.gid
  · trivial
  refine Prog.Calls.map (Prog.Calls.mono (lb (.sample _ 0) fun _ => lb (ask1 _) fun _ => lb (.call_one _) fun _ => lb (.each fun _ => (ask1 _).map) fun _ => nb fun _ =>
    lb (ask1 _) fun ⟨_, _⟩ => lb (ask1 _) fun ⟨_, _⟩ => lb (k := 0) (ask1 _) fun ⟨_, _⟩ => nb fun _ => nb fun _ => by trivial) ?_)
  unfold most; nlinarith
theorem open_calls (l z u h list S) : (party pr D l a z (.base true (.open h list S)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  rw [step]
  refine took fun v => ?_
  cases v <;> try trivial
  exact Prog.Calls.mono (nb fun _ => nb fun _ => lb (k := 0) (ask1 _) fun _ => by trivial) (by unfold most; omega)
theorem refine_calls (l z u h sds es) : (party pr D l a z (.base true (.refine h sds es)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  show (answer D l a z (.refine ..) u.1).Calls _ _
  rw [answer]
  refine took fun v => ?_
  cases v <;> try trivial
  refine Prog.Calls.mono (nb fun _ => ob (m := ρ.T * 1 + ρ.K * 2) (k := 0) ?_ fun _ => by trivial) (by unfold most; nlinarith)
  rw [RimeCapped.refine]
  refine ob (oeach fun _ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial) fun _ => lb (m := ρ.K * 2) (k := 0) (.each fun _ => ?_) fun _ => by trivial
  refine nb fun _ => ?_
  refine lb (k := 1) (ask1 _) fun _ => ?_
  generalize places _ _ _ _ = v
  refine nb fun _ => ?_
  exact lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial
theorem reveal_calls (l z u h msg live) : (party pr D l a z (.base true (.reveal h msg live)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  show (answer D l a z (.reveal ..) u.1).Calls _ _
  rw [answer]
  refine took fun v => ?_
  cases v <;> try trivial
  exact Prog.Calls.mono (nb fun _ => ob (k := 0) (nb fun _ => lb (k := 0) (.digest hash1 _ _) fun _ => by trivial) fun _ => by trivial) (by unfold most; omega)
theorem sign_calls (l z u h sds) : (party pr D l a z (.base true (.sign h sds)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  show (answer D l a z (.sign ..) u.1).Calls _ _
  rw [answer]
  refine took fun v => ?_
  cases v <;> try trivial
  refine Prog.Calls.mono (nb fun _ => ob (k := 0) (ob (oeach fun _ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial) fun _ => lift (.each fun _ =>
    nb fun _ => nb fun _ => lb (.challengeOf hash1 _ _) fun ⟨_, _⟩ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial)) fun _ => by trivial) ?_
  unfold most; nlinarith
theorem respond_calls (l z u h j) : (party pr D l a z (.respond true h [j]) u).Calls (fun _ => true) (most ρ) := by
  rw [party]
  refine .ite trivial (.ite trivial (Prog.Calls.map (took fun v => ?_)))
  cases v <;> try trivial
  refine nb fun _ => ?_
  simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
  exact Prog.Calls.mono (ob (m := 0) (k := 0) (nb fun _ => by trivial) fun _ => by trivial) (Nat.zero_le _)

variable {o : Request ρ Bool → Bool} (hb : ∀ m, (o (.base true m)).toNat ≤ k) (hr : ∀ h js, (o (.respond true h js)).toNat ≤ k)
/-- The code p makes at most n calls that o marks, from all states. -/
def Within (o : Request ρ Bool → Bool) (p : OptionT (Team D) α) (n : ℕ) : Prop := ∀ s, (p.run s).Calls o n
theorem Within.bind {p : OptionT (Team D) α} {f : α → OptionT (Team D) β} (h : Within o p m) (h' : ∀ a, Within o (f a) k) : Within o (p >>= f) (m + k) := fun s => by
  rw [OptionT.run_bind]
  exact (h s).bind fun ⟨r, s'⟩ => by cases r; exacts [trivial, h' _ s']
theorem Within.mono {p : OptionT (Team D) α} (h : Within o p m) (l : m ≤ k) : Within o p k := fun s => (h s).mono l
theorem Within.team {p : Team D α} (h : ∀ s, (p s).Calls o m) : Within o (liftM p : OptionT (Team D) α) m := fun s => (h s).bind (b := 0) fun _ => by trivial
theorem Within.asks {p : Asks D α} (h : p.Calls o m) : Within o (liftM p : OptionT (Team D) α) m := .team (p := liftM p) fun _ => h.bind (b := 0) fun _ => by trivial
theorem Within.need (v : Option α) : Within o (need v : OptionT (Team D) α) 0 := fun _ => by trivial
theorem Within.pure (v : α) : Within o (pure v : OptionT (Team D) α) 0 := fun _ => by trivial
theorem Within.all [Inhabited α] {p : Team D (Fin ρ.T → Option α)} (h : ∀ s, (p s).Calls o m) : Within o (all D p) m := (Within.team h).bind fun _ => .need _
include hb in
theorem sent_calls {p : Lead D α} (h : p.Calls (fun _ => true) m) : (sentBy D true p).Calls o (k * m) :=
  .via (fun z => (Prog.Calls.call _).mono ((hb z).trans (Nat.mul_one k).ge)) h
include hb in
theorem turn_calls {r : Request ρ Bool} (e : (o r).toNat ≤ k) (h : ∀ l z u, (party pr D l a z r u).Calls (fun _ => true) (most ρ)) (s) :
    (turn pr D i a x r s).Calls o (ρ.T * (k * most ρ)) := by
  have one (l) (s : Fin ρ.T → Both ρ) : ((if l = i then (·, s) <$> call r else (fun z => (z.1, update s l z.2)) <$> sentBy D true (byCode D (party pr D l a (x l) r (s l)))) :
      Asks D _).Calls o (k * most ρ) :=
    .ite (((Prog.Calls.call r).mono (e.trans (Nat.le_mul_of_pos_right _ (by unfold most; omega)))).map) (Prog.Calls.map (sent_calls hb
      ((Prog.Calls.via (k := 1) (fun | .inl _ => hash1' _ | .inr (.inl _) => ask1' _ | .inr (.inr _) => .sample _ _) (h l _ _)).mono (Nat.one_mul _).le)))
  suffices H : ∀ n (e : Fin n → Fin ρ.T) s, ((each n fun z s => if e z = i then (·, s) <$> call r else
      (fun v => (v.1, update s (e z) v.2)) <$> sentBy D true (byCode D (party pr D (e z) a (x (e z)) r (s (e z)))) : Team D _) s).Calls o (n * (k * most ρ)) from H _ id s
  intro n e s
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact (one _ s).bind_le (fun z => (ih (fun z => e z.succ) z.2).bind (b := 0) fun _ => by trivial) (by rw [Nat.succ_mul]; omega)
include hb in
theorem opens_calls (h) : Within o (opens pr D i a x h) (2 * (ρ.T * (k * most ρ))) :=
  Within.mono (Within.bind (.all (turn_calls hb (hb _) commit_calls)) fun _ => Within.bind (.all (turn_calls hb (hb _) fun _ _ _ => open_calls ..)) fun _ => .pure _) (by omega)
theorem placed_calls (A r j) : (placed D A r j).run.Calls (fun _ => true) (ρ.T + 2) := by
  rw [placed]
  refine Prog.Calls.mono (ob (k := 2) (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => ?_) (by omega)
  refine lb (m := 1) (k := 1) (ask1' _) fun _ => ?_
  exact lb (k := 0) (ask1' _) fun _ => trivial
theorem aimed_calls (A r j) : (aimed D A r j).run.Calls (fun _ => true) (3 * ρ.T + 2) := by
  rw [aimed]
  refine Prog.Calls.mono (nb fun _ => ob (k := ρ.T * 1 + (ρ.T * 1 + 0)) (placed_calls _ _ _) fun _ => ?_) (by omega)
  exact nb fun _ => nb fun _ => ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ =>
    ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => by trivial
include hb hr in
theorem later_calls {gid msg msg'} (z) : (later pr D i gid msg msg' z).Calls o (k * (10 * (ρ.T * most ρ) + ρ.K * (ρ.T + 2) + (3 * ρ.T + 2) + 10)) := by
  have one (m : Move ρ) : (call (Request.base true m) : Asks D _).Calls o k := (Prog.Calls.call _).mono (hb m)
  have s (x t) : Within o (signing pr D i z.1 x 2 1536 t gid msg) (10 * (ρ.T * (k * most ρ)) + k * (ρ.K * (ρ.T + 2)) + k * (3 * ρ.T + 2) + k * 4) := by
    refine Within.mono (.bind (opens_calls hb 0) fun _ => .bind (.asks (sent_calls hb (.each fun _ => placed_calls _ _ _))) fun _ =>
      .bind (.all (turn_calls hb (hb _) fun _ _ _ => refine_calls ..)) fun _ => .bind (.all (turn_calls hb (hb _) fun _ _ _ => reveal_calls ..)) fun _ =>
      .bind (.all (turn_calls hb (hb _) fun _ _ _ => sign_calls ..)) fun _ => .bind (.need _) fun _ =>
      .bind (.bind (.bind (.pure ()) fun _ => .bind (opens_calls hb 1) fun _ => .pure ()) fun _ => .bind (opens_calls hb 2) fun _ => .pure ()) fun _ =>
      .bind (.all fun s => (turn_calls hb (hr _ _) (fun _ _ _ => respond_calls ..) s).bind (b := 0) fun _ => by trivial) fun _ =>
      .bind (.asks (sent_calls hb (aimed_calls _ _ _))) fun _ => .bind (.need _) fun ⟨_, _⟩ =>
      .bind (.asks (sent_calls hb (m := 4) ((Prog.Calls.digest hash1' _ _).bind fun _ => .challengeOf hash1' _ _))) fun ⟨_, _⟩ => .bind (.need _) fun _ => .pure _) ?_
    omega
  refine Prog.Calls.mono (Prog.Calls.bind (Prog.Calls.bind (.each (a := 0) fun _ => (Prog.Calls.sample _ _).map) fun _ => (one _).bind fun _ => (one _).bind fun _ =>
    (s _ _ _).map) fun _ => .ite trivial (sent_calls hb ((Prog.Calls.digest hash1' _ _).bind fun _ => (Prog.Calls.challengeOf hash1' _ _).bind (b := 0) fun _ => by trivial))) ?_
  ring_nf; omega
end Counts

def earnedDraws : Draws toyEarned := { RimeCapped.Wit.toyDraws 256 with }
theorem earned_steady : Steady earnedDraws 1 := by
  have T := toy_steady 256
  refine ⟨T.piece, T.draws, T.tests, by norm_num [Ledgered, toyEarned, toy, RimeCapped.Wit.toy, small], le_rfl, show 1 ≤ 9 by decide, le_rfl, show 1 * 9 ≤ 9728 by decide,
    show 1 ≤ 1024 by decide, fun v => ?_, fun v => ?_⟩ <;>
  · refine (zero_add _).trans_le (mul_le_mul_of_nonneg_right ?_ (energy_nonneg v))
    norm_num [Books.reserve1, Books.reserve2, toyEarned, toy, RimeCapped.Wit.toy, small]
theorem earned_short : Short earnedDraws 4 255 16368 16368 0 :=
  have T := toy_short 256
  ⟨T.grids, T.piece, T.draws, T.sizes⟩
theorem signsHolds : Signs := ⟨surely, ⟨rfl, rfl, rfl, by decide, .inl (by decide)⟩, earnedDraws,
  surely _ _ _ 4 255 16368 16368 0 2 earned_steady earned_short toy_places (by decide) (by decide)⟩
theorem pinned : Pinned := by
  let D : Draws toyEarned := { earnedDraws with piece := pure (some 0) }
  refine ⟨D, fun i gid msg msg' other => ⟨?_, later_wins (η := 4) ⟨fun o h => ?_, earned_steady.draws, earned_steady.tests, earned_steady.room⟩
    ⟨earned_short.grids, fun x h => ?_, earned_short.draws, earned_short.sizes⟩ toy_places (by decide) (by decide) rfl other⟩⟩
  · have c (o z) := ((later_calls (pr := price 19) (D := D) (i := i) (gid := gid) (msg := msg) (msg' := msg') (o := o) (fun _ => Bool.toNat_le _)
      (fun _ _ => Bool.toNat_le _) z).mono (show _ ≤ 1000 by decide)).law
    exact ⟨fun z => ⟨c _ z, c _ z⟩, fun z => ⟨c _ z, ((later_calls (k := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) z).mono (Nat.zero_mul _).le).law⟩, by decide⟩
  · cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨_, rfl, fun _ => trivial⟩
  · cases (PMF.mem_support_pure_iff _ _).1 h
    exact ⟨by simp [size, whole], by simp [size, whole]⟩
end RimeEarned.Wit
