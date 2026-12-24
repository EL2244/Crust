import RimeCapped.Levers.Earned.Witness.SignClaims
import RimeCapped.Levers.Earned.Witness.Rows
import RimeCapped.Levers.Earned.Proof.Tally
import RimeEarned.Witness.Plays
/-! # The honest run with earned responses and levers -/
noncomputable section
namespace RimeCapped.Levers.Wit.Earns
open Classical Finset Function Common Levers.Row RimeCapped.Wit Earned
open RimeEarned (Price Purse Answer)
open RimeEarned.Wit (owns_of owns_last earn_step)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {ρ : Row} {α β : Type} {pr : Price} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat}

abbrev Both (ρ : Row) := State ρ × Purse ρ.K Bool
section
variable {x : Pair} {u u' : Both ρ}
variable (pr i a x) in
/-- The party as the caller true meets it. -/
def host (m : Move ρ) (s : Both ρ) : Code D (m.Reply D × Both ρ) := party pr D i a x (.base true m) s
theorem serve_sentBy (p : Lead D α) (u : Both ρ) : (sentBy D p).serve (party pr D i a x) u = p.serve (host pr i a x) u := by
  rw [sentBy, serve_via]; simp only [serve_call]; rfl
theorem passed {m : Move ρ} {v} (c : Can O.rel (party pr D i a x (.base true m) u) (v, u')) (t : turned D u.2 true m = none) :
    Can O.rel (step D i a x m u.1) (v, u'.1) ∧ u'.2 = after pr D u.2 true m v := by
  rw [party, t] at c
  obtain ⟨w, d, e⟩ := can_map.1 c
  cases e; exact ⟨d, rfl⟩
theorem stepped {m : Move ρ} {v w} (c : Can O.rel (party pr D i a x (.base true m) u) (v, u')) (t : turned D u.2 true m = none)
    (k : Is O.rel (step D i a x m u.1) w) : v = w.1 ∧ u' = (w.2, after pr D u.2 true m w.1) := by
  obtain ⟨d, e⟩ := passed c t
  obtain rfl := k.eq _ d
  exact ⟨rfl, Prod.ext rfl e⟩
theorem passing_host (O : Ora D) : Passing O (host pr i a x) Eq :=
  ⟨fun _ => rfl, fun _ _ _ => .trans,
    fun y s _ c => by
      obtain ⟨w, d, rfl⟩ := can_map.1 c
      obtain ⟨_, d', rfl⟩ := can_map.1 (show Can O.rel ((·, s.1) <$> Code.hash D y) w from d); exact ⟨can_hash.1 d', rfl⟩,
    fun y s _ c => by
      obtain ⟨w, d, rfl⟩ := can_map.1 c
      obtain ⟨_, d', rfl⟩ := can_map.1 (show Can O.rel ((·, s.1) <$> Code.ask D y) w from d); exact ⟨can_ask.1 d', rfl⟩⟩
theorem is_step_open {s : State ρ} {gid t h} (g : s.gid = some gid) (g' : s.key = some t) {u} (e : s.sessions.getD h .gone = .committed u) {list} (F S)
    (l : list i = (u.cm, u.cm')) : Is O.rel (step D i a x (.open h F list S) s) (some u.sd, { s with
      sessions := s.sessions.set h (.opened ⟨u, s.books.next, list, S, O.C (.view gid (O.C (.file gid F)) list S), (a, t), F⟩)
      books := (s.books.opened ρ.ns).drawn ρ.K }) := by
  rw [step]
  refine Is.congr (is_take O e (o := some (_, _)) ?_) rfl
  exact .sbind g (.sbind g' (.sbind (if_pos l) ((is_ask O _).lbind ((is_ask O _).lbind (.opure _)))))
end
/-- The state after n sessions of the caller true have passed Open, with the credit cr and the answered attempts σ. -/
structure Mid (t : Vec 6 Fq) (gid : Dig) (n cr : ℕ) (σ : ℕ → Finset (Fin ρ.K)) (u : Both ρ) : Prop where
  (key : u.1.key = some t) (gid : u.1.gid = some gid) (len : u.1.sessions.length = n) (owner : u.2.owner = List.replicate n true)
  (credit : u.2.credit true = cr) (sent : u.2.sent = σ)
theorem getD_last {s : State ρ} {h} (n : s.sessions.length = h) (g : Session ρ) : (s.sessions ++ [g]).getD h .gone = g := by subst n; simp
theorem set_last {s : State ρ} {h} (n : s.sessions.length = h) (g g' : Session ρ) : (s.sessions ++ [g]).set h g' = s.sessions ++ [g'] := by subst n; simp
variable {x : Fin ρ.T → Pair} {y : Pair} {S S' : Fin ρ.T → Both ρ} {F : Bytes}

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
    (c : Teamed pr O i a y (liftM (sentBy D p : Asks D α)) S v S') : v = b ∧ S' = S := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq (party pr D i a y) (sentBy D p) (fun r => Pure.pure (r, s)) (S i) ▸ c)
  obtain ⟨rfl, e'⟩ := k.eq _ _ (serve_sentBy p _ ▸ c)
  exact Teamed.pure (b := u.1) ⟨s, s', e' ▸ c', e⟩
theorem Teamed.send {m : Request ρ Bool} {l v} (c : Teamed pr O i a y (fun s => if l = i then (·, s) <$> call m else
    (fun r => (r.1, update s l r.2)) <$> sentBy D (byCode D (party pr D l a (x l) m (s l)))) S v S') :
    Can O.free.rel (party pr D l a (update x i y l) m (S l)) (v, S' l) ∧ ∀ k ≠ l, S' k = S k := by
  obtain ⟨s, s', c, e⟩ := c
  split_ifs at c with h
  · subst h
    simp only [serve_map, serve_call, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    rw [update_self, e']
    exact ⟨free_of c, fun k h => (e k h).2.symm.trans (e k h).1⟩
  · simp only [serve_map, serve_sentBy, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    obtain ⟨c, e''⟩ := (passing_host O).byCode c
    rw [update_of_ne h, ← (e l h).1, ← (e l h).2, update_self]
    refine ⟨c, fun k hk => if h' : k = i then h' ▸ e'.trans e''.symm else ?_⟩
    rw [← (e k h').2, update_of_ne hk, (e k h').1]
theorem Teamed.turn {m : Request ρ Bool} {v} (c : Teamed pr O i a y (turn pr D i a x m) S v S') :
    ∀ l, Can O.free.rel (party pr D l a (update x i y l) m (S l)) (v l, S' l) := by
  suffices h : ∀ n (e : Fin n → Fin ρ.T), Injective e → ∀ S v, Teamed pr O i a y (each n fun k s => if e k = i then (·, s) <$> call m else
      (fun r => (r.1, update s (e k) r.2)) <$> sentBy D (byCode D (party pr D (e k) a (x (e k)) m (s (e k))))) S v S' →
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
    (c : Teamed pr O i a y (liftM (sentBy D p : Asks D α) >>= f).run S o S') : Teamed pr O i a y (f b).run S o S' := by
  obtain ⟨u, T, d, c'⟩ := Teamed.lbind (p := liftM (sentBy D p : Asks D α)) c
  obtain ⟨rfl, rfl⟩ := d.lift k
  exact c'
/-- A round whose replies all come. -/
theorem Teamed.all [Inhabited α] {p : Team D (Fin ρ.T → Option α)} {f : (Fin ρ.T → α) → OptionT (Team D) β} {o}
    (c : Teamed pr O i a y (all D p >>= f).run S o S') :
    ∃ v T, Teamed pr O i a y p S v T ∧ ∀ w : Fin ρ.T → α, (v = fun l => some (w l)) → Teamed pr O i a y (f w).run T o S' := by
  rw [Earns.all, bind_assoc] at c
  obtain ⟨v, T, d, c'⟩ := c.lbind
  exact ⟨v, T, d, fun w e => c'.nbind (every_eq_some.2 e)⟩
/-- A request of the base that (E0) lets pass at all parties. -/
theorem Teamed.same (hO : O.free = O) {m : Move ρ} {v} {r : Fin ρ.T → m.Reply D × State ρ} (c : Teamed pr O i a y (Earns.turn pr D i a x (.base true m)) S v S')
    (t : ∀ l, turned D (S l).2 true m = none) (k : ∀ l, Is O.rel (step D l a (update x i y l) m (S l).1) (r l)) :
    v = (fun l => (r l).1) ∧ S' = fun l => ((r l).2, after pr D (S l).2 true m (r l).1) :=
  have h l := stepped (pr := pr) (m := m) (v := v l) (u' := S' l) (hO ▸ c.turn l) (t l) (k l)
  ⟨funext fun l => (h l).1, funext fun l => (h l).2⟩

variable {t : Vec 6 Fq} {gid : Dig} {n cr ω : ℕ} {σ : ℕ → Finset (Fin ρ.K)} {msg : Bytes}
/-- The state of the party l after Commit and Open of one more session. -/
def grown (pr : Price) (B : Begun O a.2 gid (a, t) F) (l : Fin ρ.T) (u : Both ρ) : Both ρ :=
  ({ u.1 with
    sessions := u.1.sessions ++ [.opened ⟨B.committed l, u.1.books.next, B.list, B.S, B.vw, (a, t), F⟩]
    books := (u.1.books.opened ρ.ns).drawn ρ.K }, (u.2.born true).earn pr true)
theorem Teamed.opens (hO : O.free = O) (L : ∀ l tk, O.commit l a.2 gid tk ≠ none) (M : ∀ l, Mid t gid n cr σ (S l)) {o}
    (c : Teamed pr O i a y (opens pr D i a x F n).run S o S') :
    ∃ B : Begun O a.2 gid (a, t) F, o = some (B.list, B.S, B.sd) ∧ S' = fun l => grown pr B l (S l) := by
  obtain ⟨v, T, c₁, c⟩ := Teamed.all c
  have g l := passed (pr := pr) (m := .commit) (v := v l) (u' := T l) (hO ▸ c₁.turn l) rfl
  choose _ tk _ e using fun l => can_answer_commit (x := update x i y l) (M l).gid (g l).1
  choose u hu using fun l => Option.ne_none_iff_exists'.1 (L l (tk l))
  obtain ⟨B, hB, e'⟩ := begun_of (a, t) F (c := fun l => (u l).1) fun l => by rw [hu]; rfl
  have hv : v = fun l => some ((B.list l).1, (B.list l).2, B.sent l) := funext fun l => by
    rw [show v l = _ from congrArg (·.1) (e l), hB, congrFun e' l]; rfl
  obtain rfl : T = fun l => ({ (S l).1 with sessions := (S l).1.sessions ++ [.committed (B.committed l)] }, (S l).2.born true) := funext fun l =>
    Prod.ext (by rw [show (T l).1 = _ from congrArg (·.2) (e l), hB]; rfl) (by rw [(g l).2, hv]; rfl)
  obtain ⟨v', T', c₂, c⟩ := Teamed.all (c _ hv)
  obtain ⟨rfl, rfl⟩ := c₂.same hO (fun l => if_pos (owns_last (n := n) (by simp [Purse.born, (M l).owner, List.replicate_succ'])))
    fun l => is_step_open (u := B.committed l) (by exact (M l).gid) (by exact (M l).key) (getD_last (M l).len _) F B.S rfl
  obtain ⟨rfl, rfl⟩ := (c B.sd rfl).pure
  exact ⟨B, rfl, funext fun l => by simp only [set_last (M l).len]; rfl⟩
theorem Mid.grown {u : Both ρ} (M : Mid t gid n cr σ u) (B : Begun O a.2 gid (a, t) F) (l) : Mid t gid (n + 1) (min pr.C (cr + ρ.K)) σ (grown pr B l u) :=
  ⟨M.key, M.gid, by simp [Earns.grown, M.len], by simp [Earns.grown, Purse.earn, Purse.born, M.owner, List.replicate_succ'],
    by simp [Earns.grown, Purse.earn, Purse.born, M.credit], M.sent⟩
/-- What further sessions leave as it is. -/
def Keeps (n : ℕ) (u u' : Both ρ) : Prop := u'.1.sessions.getD 0 .gone = u.1.sessions.getD 0 .gone ∧ u'.1.approved = u.1.approved ∧ u'.1.flagged = u.1.flagged ∧
  u'.1.books.res = u.1.books.res ∧ u'.1.books.att = u.1.books.att + n * ρ.K ∧ u'.2.copies = u.2.copies
theorem Teamed.refill (hO : O.free = O) (L : ∀ l tk, O.commit l a.2 gid tk ≠ none) (M : ∀ l, Mid t gid 1 (min pr.C (1 * ρ.K)) σ (S l)) {o}
    (c : Teamed pr O i a y (refill pr D i a x F n).run S o S') : o = some () ∧ ∀ l, Mid t gid (n + 1) (min pr.C ((n + 1) * ρ.K)) σ (S' l) ∧ Keeps n (S l) (S' l) := by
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
theorem signing_ends (hO : O.free = O) (L : Lucky O ω a (update x i y) gid F msg t) (cap : 1 ≤ pr.cap) (enough : pr.D ≤ min pr.C ((n + 1) * ρ.K)) {o}
    (c : Teamed pr O i a y (signing pr D i a x F n ω t gid msg).run (fun _ => (keyed t gid, .empty)) o S') :
    ∃ w z, o = given O ω (.of a t) msg w z ∧ o ≠ none ∧ (S' i).1.key = some t ∧ (S' i).1.approved = [msg] ∧ O.mu (.of a t) msg ++ w1Encode w ∈ (S' i).1.flagged ∧
      (S' i).1.books.res = 1 ∧ (S' i).1.books.att = (n + 1) * ρ.K ∧ (S' i).2.copies = 0 := by
  let X := update x i y; let mu := O.mu (.of a t) msg
  obtain ⟨_, T, c₁, -, c⟩ := c.obind
  have M₀ : Mid (ρ := ρ) t gid 0 0 (fun _ => ∅) (keyed t gid, .empty) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨B, rfl, rfl⟩ := c₁.opens hO L.commits fun _ => M₀
  let b : Books ρ := (Books.empty.opened ρ.ns).drawn ρ.K
  let P : Purse ρ.K Bool := (Purse.empty.born true).earn pr true
  have own : P.Owns 0 true := rfl
  replace c := (c _ rfl).read (.each fun j => (Reads.placed _ j).congr (B.placed _ _ _ j))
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
  have some_flag : ∃ j, ∀ l, (B.ready mu (X l) l j).isSome := L.flags B
  replace c := (c _ rfl).nbind (dif_pos some_flag)
  have hj := some_flag.choose_spec
  generalize some_flag.choose = j at c hj
  obtain ⟨e, I, r, K⟩ := Begun.lives_of_ready (Option.isSome_iff_exists.1 (hj i)).choose_spec
  obtain ⟨n', hn⟩ : ∃ n, B.choice mu j I r = some n := Option.ne_none_iff_exists'.1 fun z => by
    have := hj i; rw [K.ready, z] at this; cases this
  let w := candidate I.2 (B.pos j I r) n'
  have hr (l) : B.ready mu (X l) l j = some ⟨I.2, ((B.Y l j).1, (B.Y l j).2 + r l), mu ++ w1Encode w, O.ch mu w - ρ.fixed⟩ := by
    have := hj l
    rw [K.ready, hn, Option.bind_some] at this ⊢
    exact if_pos (by simpa using this)
  obtain ⟨_, T, c₆, -, c⟩ := c.obind
  obtain ⟨rfl, k⟩ := c₆.refill (t := t) (σ := fun _ => ∅) hO L.commits fun l => ⟨rfl, rfl, rfl, rfl, by simp [after, grown, Purse.earn, Purse.born, Purse.empty], rfl⟩
  obtain ⟨v, T', c₇, c⟩ := Teamed.all (c _ rfl)
  obtain ⟨v', T'', c₇, d⟩ := Teamed.bind (p := turn pr D i a x (.respond true 0 [j])) (f := fun v => Pure.pure fun l => single (v l)) c₇
  obtain ⟨rfl, rfl⟩ := d.pure
  have g l := responds (k l).1 (k l).2.1 (hr l) enough cap (hO ▸ c₇.turn l)
  replace c := c (fun l => (B.Y l j).1 + scale (O.ch mu w - ρ.fixed) (whole (X l)).1) (funext fun l => by rw [(g l).1, single])
  replace c := c.read (Reads.digest _ _)
  replace c := (c.read ((Reads.aimed _ _ j).congr ((K.aimed mu).trans (by rw [hn]; rfl)))).nbind rfl
  replace c := Teamed.read (.challengeOf _ _) c
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 (L.passes B j e I r n' K)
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
open Real in
/-- On the matrix 0, with keys, nonces, refinements and pads 0 and a constant hash, the honest run signs. -/
theorem zero_signs {κ : Choice} (F : Fit ρ κ) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0) (k₅ : κ.d0 ≤ ρ.M⁻¹)
    (piece : 0 ∈ ρ.piece.support) {s} (hs : ∀ i, ∃ y ∈ s i, y.2 + ρ.fixed ∈ fits ρ) (check : ρ.check 0 s) (down : ∀ x s, ρ.check x s → ρ.check 0 s)
    {keys I o} (J : 0 < ρ.J) (sets : places (ρ := ρ) 0 0 keys = some I) (fit : ρ.Fits (sampleInBall o)) (admits : ρ.admits I (sampleInBall o - ρ.fixed))
    (hg : (ρ.g : ℕ) ≤ ρ.G) (moves : ∀ n, (∀ p, ρ.moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | ρ.moves I 0 n p ≠ 0} ≤ 55)
    {f} (short : ∀ e, size (ρ.off ((0, 0), 0) f e 0) < 524288 - 196) (room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns ∧ 0 < ρ.Q) :
    ∀ pr : Price, 1 ≤ pr.cap → pr.D ≤ min pr.C ((2 + 1) * ρ.K) → ∃ D : Draws ρ, D.Near κ ∧ ∀ i gid msg, 0 < signs pr D i f 2 gid msg ∧
      ∀ msg' ≠ msg, 0 < plainChance pr D i .approval (later pr D i f gid msg msg') := by
  intro pr cap enough
  obtain ⟨D, near, pc, s, s', rate, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong ρ κ k₁ k₂ k₃ k₄ {0}
  refine ⟨D, near, fun i gid msg => ?_⟩
  let a : Rho × Mat := (0, 0)
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (zero_nonce F a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (zero_finer F a.2)
  obtain ⟨u₀, m₃⟩ := (residue ρ.k).support_nonempty
  let C : (c : Cell ρ) → c.Ans D := fun
    | .token .. | .view .. | .file .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0) | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u
    | .rank .. => u₀
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have hC c : C c ∈ (c.law D).support := by
    rcases c with _ | _ | _ | _ | _ | _ | ⟨_, u, _⟩ | _ | _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · rw [Cell.law, s]; exact pd _
    · rw [Cell.law, s']; exact pd _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · fin_cases u; exacts [m₀, m₁, m₂]
    exacts [PMF.mem_support_uniformOfFintype _, m₃]
  let O := Ora.of (fun _ => o) C 0
  obtain ⟨l, hl, x, hx⟩ := check_of_rate (rate 0 piece _ hs check)
  have ms : some (0, [l]) ∈ (D.search 64).support := search_mem (pc ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨0, piece, rfl⟩) hl (down x l hx)
  have X : update (fun _ => (0 : Pair)) i 0 = fun _ => 0 := update_eq_self i _
  have im : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  have w : whole 0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  have key : ∑ l, image a.2 (whole (update (fun _ => (0 : Pair)) i 0 l)) = 0 := by simp only [X, w, im, sum_const_zero]
  have Y (B : Begun O.free a.2 gid (a, 0) f) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have R {B : Begun O.free a.2 gid (a, 0) f} {j e v r} (L : B.Lives j e v r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ v.2))
  have st (B : Begun O.free a.2 gid (a, 0) f) j e : B.sets j e = some (0, I) := by
    have z β : ρ.offsets (a, 0) f e β = 0 := by simp only [offsets, a, app_zero_mat, high_zero, scale_zero, sub_zero]
    rw [Begun.sets, B.low_sum]; simp only [offer, z, Y, im, index_zero, low_zero, sum_const_zero]
    exact congrArg (Option.map _) sets
  have pos {B : Begun O.free a.2 gid (a, 0) f} {j e r} (L : B.Lives j e (0, I) r) : B.pos j (0, I) r = 0 := by
    simp only [Begun.pos, Y, R L, im, index_zero, steps_zero, sum_const_zero, position_zero]
  have L : Lucky O.free 55 a (update (fun _ => 0) i 0) gid f msg 0 := by
    rw [X]
    refine ⟨fun l tk h => ?_, ⟨room.1, room.2.1, room.2.2, F.sizes.1⟩, fun B => ?_, fun B j e v r n L => ?_⟩
    · have : (every fun j => D.nonce a.2 (O.free.C (.draw tk 0 j))) = some 0 := every_eq_some.2 (funext fun j => h₀)
      rw [Ora.commit, this] at h; cases h
    · obtain ⟨e, v, r, L⟩ := B.lives (j := ⟨0, F.sizes.1.trans F.sizes.2.1⟩) ⟨⟨0, J⟩, by rw [st]; rfl⟩
        fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
      cases (st B _ e).symm.trans L.2.1
      refine ⟨⟨0, F.sizes.1.trans F.sizes.2.1⟩, fun l => ?_⟩
      obtain ⟨n, hn⟩ : ∃ n, B.choice (O.free.mu (.of a 0) msg) ⟨0, F.sizes.1.trans F.sizes.2.1⟩ (0, I) r = some n := pick_all (fun _ => fit) hg F.pick.1 _ _
      rw [L.ready, hn, Option.bind_some]
      refine congrArg Option.isSome (if_pos ⟨admits, ?_⟩)
      have M := F.orders.1
      rw [Y, R L, add_zero]
      refine h₂ _ (le_min (k₅.trans (inv_le_one_of_one_le₀ M.le)) (k₅.trans_eq ?_))
      exact ((congrArg exp (zero_theta I _)).trans (by rw [exp_neg, exp_log (by linarith)])).symm
    cases (st B _ e).symm.trans L.2.1
    have hw : candidate I 0 n = ρ.moves I 0 n := by
      funext p; rw [candidate, Pi.add_apply]; simp
    have z c u : reached (.of a 0) c u = 0 := by simp only [reached, PK.of, high_zero, a, app_zero_mat, scale_zero, sub_zero]
    have hb : highBits 0 = 0 := funext fun p => show useHint false 0 = 0 by decide +kernel
    have lo : beta (B.lo j) = 0 := by rw [B.low_sum]; simp only [Y, im, index_zero, low_zero, sum_const_zero, beta_zero]
    simp only [pos L, hw, lo, Y, w, Prod.fst_zero, scale_zero, add_zero, sum_const_zero]
    refine Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨short _, fun p => ?_, ?_⟩, rfl⟩⟩
    · simp only [combine, z, hb, Pi.zero_apply]
      rcases mem_insert.1 ((moves n).1 p) with h | h
      · rw [h]; decide +kernel
      · rw [mem_singleton.1 h]; decide +kernel
    · simpa only [combine, z, hb, weight, Pi.zero_apply, decide_eq_true_eq, ne_comm] using (moves n).2
  have rest : image a.2 (whole 0) + ∑ l ∈ univ.erase i, image a.2 (whole ((fun _ => 0 : Fin ρ.T → Pair) l)) = 0 := by simp only [w, im, sum_const_zero, add_zero]
  obtain ⟨u, d⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (((signing pr D i a (fun _ => 0) f 2 55 0 gid msg).run fun _ => (keyed 0 gid, .empty)).serve
    (party pr D i a 0) (keyed 0 gid, .empty))
  obtain ⟨w', z, g, ne, k, ap, fl, res, att, cp⟩ := signing_ends (pr := pr) (O := O.free) (S' := update u.1.2 i u.2) (o := u.1.1) rfl L cap enough
    ⟨_, u.1.2, by rw [update_self]; exact free_of d, fun _ h => ⟨rfl, (update_of_ne h ..).symm⟩⟩
  rw [update_self] at k ap fl res att cp
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 ne
  rw [hσ] at g
  have h new := is_verified (O := O) (v := ⟨a, 0, σ, u.2.1, []⟩) k g.symm new
  let E : View ρ Forgery → Bytes → Prop := fun _ input => weight σ.2.h ≤ 55 ∧ σ.1 = msg ∧ u.2.1.approved = [msg] ∧ input ∈ u.2.1.flagged ∧ u.2.1.books.res = 1 ∧
    u.2.1.books.att = (2 + 1) * ρ.K ∧ u.2.2.copies = 0
  obtain ⟨b, hb⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (Verified D E ⟨a, 0, σ, u.2.1, []⟩)
  obtain rfl : b = True := ((h E).2.2.eq _ hb).trans (eq_true ⟨(h E).1, (h E).2.1, ap, fl, res, att, cp⟩)
  have run : Can O.rel ((honest pr D i f 2 55 gid msg (a, [l])).serve (party pr D i a 0) Earned.start) (σ, u.2) := by
    simp only [honest, serve_seq, serve_each, bind_map_left, serve_call, serve_map, party, turned, step, answer, after, Earned.start, pure_bind, map_pure, Option.elim]
    simp only [can_bind, can_map, can_each, can_sample]
    refine ⟨fun _ => 0, fun _ => ⟨_, ms, rfl⟩, u, ?_, by rw [hσ]; rfl⟩
    generalize (0 : Vec 6 Fq) = t at d rest
    subst rest
    exact d
  refine ⟨pr_pos hC (can_bind.2 ⟨a, can_sample.2 (by simp), can_bind.2 ⟨some (0, [l]), can_sample.2 ms, can_bind.2 ⟨(σ, u.2), run, hb⟩⟩⟩), fun msg' other => ?_⟩
  have sn : σ ≠ nothing := fun e => not_verified (v := ⟨a, 0, σ, u.2.1, []⟩) e _ hb
  let p : Lead D Forgery := do pure (msg', ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg') 0).1, 0, fun _ => false⟩)
  obtain ⟨⟨v, u'⟩, hp⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (p.serve (host pr i a 0) u.2)
  obtain ⟨rfl, rfl⟩ : v = (msg', ⟨O.ct (O.mu (.of a 0) msg') 0, 0, fun _ => false⟩) ∧ u.2 = u' :=
    (Reads.bind (P := passing_host O) (Reads.digest _ _) (Reads.bind (f := fun r => pure (msg', (⟨r.1, 0, fun _ => false⟩ : Sig))) (.challengeOf _ _) (.pure _))).eq _ _ hp
  refine pr_pos hC (can_bind.2 ⟨a, can_sample.2 (by simp), can_bind.2 ⟨some (0, [l]), can_sample.2 ms, can_bind.2 ⟨(_, u.2), by
    rw [later, serve_seq]; exact can_bind.2 ⟨_, run, by rw [if_neg sn, serve_sentBy]; exact hp⟩, ?_⟩⟩⟩)
  dsimp only
  rw [k, Option.elim]
  obtain ⟨b, hb⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (forged (Code.hash D) (.of a 0) (msg', ⟨O.ct (O.mu (.of a 0) msg') 0, 0, fun _ => false⟩)
    fun _ input => if Win.approval = .approval then msg' ∉ u.2.1.approved else input ∉ u.2.1.flagged)
  obtain rfl : b = True := ((is_forged O _ _ _).eq _ hb).trans (eq_true ⟨⟨by simp [size, Common.centred], by simp only [Ora.ct, O, Ora.of]⟩, by simpa [ap] using other⟩)
  exact hb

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
theorem hash1' (z) : (hash D z).Calls (fun _ => true) 1 := .call_one _
/-- The most calls of a party's code in one request. -/
def most (ρ : Row) : ℕ := ρ.T + (2 * ρ.G + 2) * ρ.K + 8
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
theorem open_calls (l z u h list S) : (party pr D l a z (.base true (.open h F list S)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  rw [step]
  refine took fun v => ?_
  cases v <;> try trivial
  exact Prog.Calls.mono (nb fun _ => nb fun _ => nb fun _ => lb (ask1 _) fun _ => lb (k := 0) (ask1 _) fun _ => by trivial) (by unfold most; omega)
theorem refine_calls (l z u h sds es) : (party pr D l a z (.base true (.refine h sds es)) u).Calls (fun _ => true) (most ρ) := base_calls <| by
  show (answer D l a z (.refine ..) u.1).Calls _ _
  rw [answer]
  refine took fun v => ?_
  cases v <;> try trivial
  refine Prog.Calls.mono (nb fun _ => ob (m := ρ.T * 1 + ρ.K * 2) (k := 0) ?_ fun _ => by trivial) (by unfold most; nlinarith)
  rw [Levers.refine]
  refine ob (oeach fun _ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial) fun _ => lb (m := ρ.K * 2) (k := 0) (.each fun _ => ?_) fun _ => by trivial
  refine nb fun _ => ?_
  refine lb (k := 1) (ask1 _) fun _ => ?_
  generalize offer _ _ _ _ = v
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
    nb fun _ => nb fun _ => lb (.each fun _ => (Prog.Calls.challengeOf hash1 _ _).map) fun _ => lb (ask1 _) fun _ => nb fun _ =>
      lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial)) fun _ => by trivial) ?_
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
theorem sent_calls {p : Lead D α} (h : p.Calls (fun _ => true) m) : (sentBy D p).Calls o (k * m) :=
  .via (fun z => (Prog.Calls.call _).mono ((hb z).trans (Nat.mul_one k).ge)) h
include hb in
theorem turn_calls {r : Request ρ Bool} (e : (o r).toNat ≤ k) (h : ∀ l z u, (party pr D l a z r u).Calls (fun _ => true) (most ρ)) (s) :
    (turn pr D i a x r s).Calls o (ρ.T * (k * most ρ)) := by
  have one (l) (s : Fin ρ.T → Both ρ) : ((if l = i then (·, s) <$> call r else (fun z => (z.1, update s l z.2)) <$> sentBy D (byCode D (party pr D l a (x l) r (s l)))) :
      Asks D _).Calls o (k * most ρ) :=
    .ite (((Prog.Calls.call r).mono (e.trans (Nat.le_mul_of_pos_right _ (by unfold most; omega)))).map) (Prog.Calls.map (sent_calls hb
      ((Prog.Calls.via (k := 1) (fun | .inl _ => hash1' _ | .inr (.inl _) => ask1' _ | .inr (.inr _) => .sample _ _) (h l _ _)).mono (Nat.one_mul _).le)))
  suffices H : ∀ n (e : Fin n → Fin ρ.T) s, ((each n fun z s => if e z = i then (·, s) <$> call r else
      (fun v => (v.1, update s (e z) v.2)) <$> sentBy D (byCode D (party pr D (e z) a (x (e z)) r (s (e z)))) : Team D _) s).Calls o (n * (k * most ρ)) from H _ id s
  intro n e s
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact (one _ s).bind_le (fun z => (ih (fun z => e z.succ) z.2).bind (b := 0) fun _ => by trivial) (by rw [Nat.succ_mul]; omega)
include hb in
theorem opens_calls (h) : Within o (opens pr D i a x F h) (2 * (ρ.T * (k * most ρ))) :=
  Within.mono (Within.bind (.all (turn_calls hb (hb _) commit_calls)) fun _ => Within.bind (.all (turn_calls hb (hb _) fun _ _ _ => open_calls ..)) fun _ => .pure _) (by omega)
theorem viewed_calls (r) : (viewed D r).Calls (fun _ => true) 2 := by
  rw [viewed]; exact Prog.Calls.bind (a := 1) (b := 1) (ask1' _) fun fd => ask1' (.view r.gid fd r.list r.S)
theorem placed_calls (r j) : (placed D r j).run.Calls (fun _ => true) (ρ.T + 3) := by
  rw [placed]
  refine Prog.Calls.mono (ob (k := 3) (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => ?_) (by omega)
  refine lb (m := 2) (k := 1) (viewed_calls _) fun _ => ?_
  exact lb (k := 0) (ask1' _) fun _ => trivial
theorem aimed_calls (r mu j) : (aimed D r mu j).run.Calls (fun _ => true) (3 * ρ.T + 2 * ρ.G + 6) := by
  rw [aimed]
  refine Prog.Calls.mono (nb fun _ => ob (k := ρ.T * 1 + (ρ.T * 1 + (ρ.G * (2 * 1) + (2 + 1)))) (placed_calls _ _) fun _ => ?_) (by omega)
  generalize offer _ _ _ _ = v
  exact nb fun _ => nb fun _ => ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ =>
    ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => lb (.each fun _ => (Prog.Calls.challengeOf hash1' _ _).map) fun _ =>
      lb (viewed_calls _) fun _ => lb (k := 0) (ask1' _) fun _ => nb fun _ => by trivial
/-- The most calls of the caller later. -/
def total (ρ : Row) : ℕ := 10 * (ρ.T * most ρ) + ρ.K * (ρ.T + 3) + (3 * ρ.T + 2 * ρ.G + 6) + 10
include hb hr in
theorem later_calls {gid msg msg'} (z) : (later pr D i F gid msg msg' z).Calls o (k * total ρ) := by
  have one (m : Move ρ) : (call (Request.base true m) : Asks D _).Calls o k := (Prog.Calls.call _).mono (hb m)
  have s (x t) : Within o (signing pr D i z.1 x F 2 55 t gid msg) (10 * (ρ.T * (k * most ρ)) + k * (ρ.K * (ρ.T + 3)) + k * (3 * ρ.T + 2 * ρ.G + 6) + k * 4) := by
    refine Within.mono (.bind (opens_calls hb 0) fun _ => .bind (.asks (sent_calls hb (.each fun _ => placed_calls _ _))) fun _ =>
      .bind (.all (turn_calls hb (hb _) fun _ _ _ => refine_calls ..)) fun _ => .bind (.all (turn_calls hb (hb _) fun _ _ _ => reveal_calls ..)) fun _ =>
      .bind (.all (turn_calls hb (hb _) fun _ _ _ => sign_calls ..)) fun _ => .bind (.need _) fun _ =>
      .bind (.bind (.bind (.pure ()) fun _ => .bind (opens_calls hb 1) fun _ => .pure ()) fun _ => .bind (opens_calls hb 2) fun _ => .pure ()) fun _ =>
      .bind (.all fun s => (turn_calls hb (hr _ _) (fun _ _ _ => respond_calls ..) s).bind (b := 0) fun _ => by trivial) fun _ =>
      .bind (.asks (sent_calls hb (.digest hash1' _ _))) fun _ => .bind (.asks (sent_calls hb (aimed_calls _ _ _))) fun _ => .bind (.need _) fun ⟨_, _⟩ =>
      .bind (.asks (sent_calls hb (.challengeOf hash1' _ _))) fun ⟨_, _⟩ => .bind (.need _) fun _ => .pure _) ?_
    omega
  refine Prog.Calls.mono (Prog.Calls.bind (Prog.Calls.bind (.each (a := 0) fun _ => (Prog.Calls.sample _ _).map) fun _ => (one _).bind fun _ => (one _).bind fun _ =>
    (s _ _ _).map) fun _ => .ite trivial (sent_calls hb ((Prog.Calls.digest hash1' _ _).bind fun _ => (Prog.Calls.challengeOf hash1' _ _).bind (b := 0) fun _ => by trivial))) ?_
  unfold total; ring_nf; omega
end Counts

theorem moves_zero {r : Earned.Ints} (t : Earned.Programs r) (I : (r.row t).Places) (n) :
    (∀ p, (r.row t).moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | (r.row t).moves I 0 n p ≠ 0} ≤ 55 := by
  refine ⟨fun p => by simp only [within, Pi.zero_apply]; split_ifs with a b <;> simp at *, ?_⟩
  have lt {p p'} (hp : p ∈ I.1) (c : p < p') : nearer I.1 0 p < nearer I.1 0 p' :=
    card_lt_card ⟨fun x hx => by
      simp only [mem_filter, Pi.zero_apply, Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and] at hx ⊢; exact ⟨hx.1, hx.2.trans c⟩,
      fun s => by simpa using s (mem_filter.2 ⟨hp, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, c⟩)⟩)⟩
  have mem {p} (hp : p ∈ ({p | (r.row t).moves I 0 n p ≠ 0} : Finset Place)) : p ∈ I.1 ∧ ∃ i ∈ t.sets n, i.val = nearer I.1 0 p := by
    by_contra c; exact (mem_filter.1 hp).2 (if_neg c)
  refine (card_le_card_of_injOn (t := range 16) (nearer I.1 0) (fun p hp => mem_coe.2 (mem_range.2 ?_)) fun p hp p' hp' e => ?_).trans (by simp)
  · obtain ⟨i, -, e⟩ := (mem hp).2
    exact e ▸ i.2
  · rcases lt_trichotomy p p' with l | l | l
    exacts [absurd e (lt (mem hp).1 l).ne, l, absurd e (lt (mem hp').1 l).ne']
open Real in
theorem rows_both : ∀ r ∈ Earned.rows, ∀ (t : Earned.Programs r) f, (∀ e, size (t.off ((0, 0), 0) f e 0) < 524288 - 196) →
    ∃ D : Draws (r.row (Earned.Wit.widest t)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i gid msg, 0 < signs r.price D i f 2 gid msg ∧
      ∀ msg' ≠ msg, 0 < plainChance r.price D i .approval (later r.price D i f gid msg msg') := fun r hr t f short => by
  obtain ⟨F, P, -⟩ := Earned.Rows.rowsFit r hr _ (Earned.Wit.widest_sound t)
  have F := F (1 / 2 ^ 60) 0
  obtain ⟨-, -, hm, hA, hW⟩ := (Earned.Rows.plain r hr).1
  obtain ⟨I, e, k⟩ := places_first (ρ := r.row (Earned.Wit.widest t)) hm (o := 0) (x := 0) (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩)
    (fun _ => rfl) (by simp [Earned.Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
      Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos (divides ((Dvd.intro _ rfl).trans hA) hW) p) one_lt_two), Nat.cast_zero]
  obtain ⟨-, -, I', k', ad⟩ := Earned.Wit.rowsAdmit r hr t
  obtain rfl : I = I' := Subtype.ext (Finset.ext fun p => ((k p).trans (by simp [Scored])).trans (k' p).symm)
  obtain ⟨o, ho⟩ := sample_onto flat_ball
  have plain : ∀ r ∈ Earned.rows, r.K ≤ 2 ^ 44 ∧ 0 < 2 ^ 44 / r.D ∧ r.lm ≤ 2 ^ 16 ∧ (r.ng.toPNat' : ℕ) ≤ r.nl ∧ r.D ≤ min r.C ((2 + 1) * r.K) := by decide
  obtain ⟨p1, p2, p3, p4, p5⟩ := plain r hr
  have s1 := F.pieces.1
  have s2 := F.pieces.2.1
  refine zero_signs F (by simp [Earned.Ints.choice]; positivity) (by simp [Earned.Ints.choice]) (by simp [Earned.Ints.choice]) (by simp [Earned.Ints.choice]) ?_ ?_
    (fun _ => ⟨(I, flat), Option.mem_def.2 rfl, mem_filter.2 ⟨flat_ball, Earned.Wit.flat_fits t⟩⟩) (Earned.Wit.widest_check t _) (fun x s h => ⟨(Earned.Wit.widest_check t (I, flat)).1, fun z hz =>
      le_trans (card_le_card fun _ hi => mem_filter.2 ⟨mem_univ _, fun y hy => absurd ((mem_filter.1 hi).2 y hy).2 fun this => ?_⟩) (h.2 z hz)⟩)
    (o := o) (by norm_num) e (ho ▸ Earned.Wit.flat_fits t) (by rw [ho]; exact (add_sub_cancel_right flat _).symm ▸ ad) p4 (moves_zero _ I) short
    ⟨p1, Earned.holds rfl rfl le_rfl le_rfl _ _, p2⟩ r.price (show 1 ≤ 4 by decide) p5
  · have : (r.lm : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast p3)
    refine le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this))
    rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  · simp only [Row.piece, gauss₂, Bool.false_eq_true, if_false, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, 0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, rfl⟩
  · rw [real_zero] at this
    simp [nu, Row.inner, Row.shift, RimeCapped.turn, scale_zero] at this
    exact absurd this (not_lt.2 (by positivity))
theorem rowsSign : RowsSign := fun r hr t f short => (rows_both r hr t f short).imp fun _ h => ⟨h.1, fun i gid msg => (h.2 i gid msg).1⟩
theorem rowsPinned : RowsPinned := fun r hr t f short => (rows_both r hr t f short).imp fun D h => ⟨h.1, fun i gid msg msg' other => by
  have n : ∀ r ∈ Earned.rows, 1 * (10 * (r.T * (r.T + (2 * r.nl + 2) * r.K + 8)) + r.K * (r.T + 3) + (3 * r.T + 2 * r.nl + 6) + 10) ≤ 2 ^ 26 ∧ r.K * 2 ^ 26 ≤ 2 ^ 44 ∧
    2 ^ 26 + (r.T + (2 * r.nl + 2) * r.K + 8) * (4 * 2 ^ 26 + 1) ≤ 2 ^ 128 := by decide
  have c (o z) := ((later_calls (pr := r.price) (D := D) (i := i) (F := f) (gid := gid) (msg := msg) (msg' := msg') (o := o) (fun _ => Bool.toNat_le _)
    (fun _ _ => Bool.toNat_le _) z).mono (n r hr).1).law
  exact ⟨⟨fun z => ⟨c _ z, c _ z⟩, fun z => ⟨c _ z, ((later_calls (k := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) z).mono (Nat.zero_mul _).le).law⟩, (n r hr).2⟩,
    (h.2 i gid msg).2 msg' other⟩⟩
end RimeCapped.Levers.Wit.Earns
