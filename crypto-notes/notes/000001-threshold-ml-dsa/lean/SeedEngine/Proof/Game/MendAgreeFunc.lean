import SeedEngine.Statement.Agree
import SeedEngine.Proof.HonestPromiseTop
/-! The functionality beside a log that keeps some entries only, and beside the strings that parties took. -/
noncomputable section
namespace SeedEngine.Proof.Agreed
open Common Finset Function Classical Setting Proof.Promise
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- Starts that are taken, stores, and the call that names streams. -/
def Kept (e : (c : G.Both) × Both.Ans G c) : Prop :=
  (∃ i x a r, e = ⟨.inl (.start i x a), some r⟩) ∨ (∃ k n v z, e = ⟨.inl (.store k n v z), ()⟩) ∨ ∃ k, e = ⟨.inr (.fix k), ()⟩

structure Holds (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  inv : Inv X l s
  reads : Reads X l s
  stood : Stood s
  store : s.store = l.store
  began : ∀ i n, s.stand i n ≠ .idle → ∃ x a rid, l.Started i n x a rid
  las : ∀ rid B, s.records rid = some B → ∀ k n, B.req.prog.needs k n → ∃ z, s.store k n = some (B.las k n, z)

variable {l : G.Log} {s s' : G.Func}

theorem Holds.drop {e : (c : G.Both) × Both.Ans G c} (h : Holds X (e :: l) s) (ne : ¬ Kept e) : Holds X l s := by
  have st : ∀ {i n x a rid}, Log.Started (e :: l) i n x a rid → l.Started i n x a rid := fun k =>
    (List.mem_cons.1 k).resolve_left fun k => ne (.inl ⟨_, _, _, _, k.symm⟩)
  have so : ∀ {k n v z}, (⟨.inl (.store k n v z), ()⟩ : (c : G.Both) × Both.Ans G c) ∈ e :: l → ⟨.inl (.store k n v z), ()⟩ ∈ l :=
    fun k => (List.mem_cons.1 k).resolve_left fun k => ne (.inr (.inl ⟨_, _, _, _, k.symm⟩))
  have I := h.inv
  refine ⟨{ I with
    got := fun i n out k => I.got i n out (List.mem_cons_of_mem _ k)
    store := fun k n v z a => ⟨(I.store k n v z a).1, so (I.store k n v z a).2⟩
    known := fun k a => (List.mem_cons.1 (I.known k a)).resolve_left fun k => ne (.inr (.inr ⟨_, k.symm⟩))
    each := fun rid B a => { I.each rid B a with
      priv := fun j b k => ((I.each rid B a).priv j b k).imp_right (.imp_right (.imp fun _ => st))
      needs := fun k n b => ((I.each rid B a).needs k n b).imp fun _ => so }
    run := fun i n x a rid k => I.run i n x a rid (List.mem_cons_of_mem _ k)
    back := fun i n rid k => (I.back i n rid k).imp fun _ => .imp fun _ => st
    once := fun i n x a m x' a' rid k k' => I.once i n x a m x' a' rid (List.mem_cons_of_mem _ k) (List.mem_cons_of_mem _ k')
    spoil := fun rid k => I.spoil rid (k.imp fun _ => List.mem_cons_of_mem _) },
    h.reads.drop (fun _ _ _ _ k => ne (.inl ⟨_, _, _, _, k⟩)) fun _ k => ne (.inr (.inr ⟨_, k⟩)), h.stood, h.store.trans ?_,
    fun i n k => (h.began i n k).imp fun _ => .imp fun _ => .imp fun _ => st, h.las⟩
  obtain ⟨c | c, a⟩ := e
  · cases c with
    | store k n v z => exact absurd (.inr (.inl ⟨_, _, _, _, rfl⟩)) ne
    | _ => rfl
  · rfl

theorem put_keeps {t : G.Store} {k n w} (h : t k n = some w) (k' n' v y) : t.put k' n' v y k n = some w := by
  unfold Store.put
  split_ifs with d
  · by_cases e : k = k'
    · subst e
      rw [update_self, update_of_ne]
      · exact h
      · rintro rfl; simp [h] at d
    · rwa [update_of_ne e]
  · exact h

theorem Holds.move (h : Holds X l s) {T c a} (m : Move X M s T c a s') : Holds X (⟨c, a⟩ :: l) s' := by
  have old : ∀ {i n}, s.stand i n ≠ .idle → ∃ x b rid, Log.Started (⟨c, a⟩ :: l) i n x b rid := fun k =>
    (h.began _ _ k).imp fun _ => .imp fun _ => .imp fun _ => List.mem_cons_of_mem _
  have again : ∀ {i n u}, s.stand i n ≠ .idle → ∀ j k, put s.stand i n u j k ≠ .idle →
      ∃ x b rid, Log.Started (⟨c, a⟩ :: l) j k x b rid := fun {i n u} d j k e => by
    rcases put_cases s.stand i n u j k with ⟨rfl, rfl, -⟩ | ⟨-, e'⟩
    exacts [old d, old (e' ▸ e)]
  have same : ∀ {rid B B'}, s.records rid = some B → B'.req = B.req → B'.las = B.las → ∀ n C,
      update s.records rid (some B') n = some C → ∀ k j, C.req.prog.needs k j → ∃ z, s.store k j = some (C.las k j, z) :=
    fun {rid B B'} e q w n C d => by
      rcases update_cases d with ⟨-, rfl⟩ | ⟨-, d⟩
      · rw [q, w]; exact h.las _ _ e
      · exact h.las _ _ d
  refine ⟨h.inv.move h.stood m, h.reads.move h.inv m, h.stood.move m, ?_, ?_, ?_⟩
  · cases m with
    | store k n v y => exact congrArg (·.put k n v y) h.store
    | _ => exact h.store
  · cases m with
    | start i x b y rid B =>
      intro j k e
      rcases put_cases s.stand i (s.count i) (.joined rid) j k with ⟨rfl, rfl, -⟩ | ⟨-, e'⟩
      exacts [⟨x, b, rid, List.mem_cons_self⟩, old (e' ▸ e)]
    | go i n rid B h1 => exact again (by simp [h1])
    | enter i n e offset rid r B x y u h1 => exact again (by simp [h1])
    | pass i n g e got y rid r B x h1 => exact again (by simp [h1])
    | fail i n o h1 => exact again (by rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> simp [h1])
    | _ => exact fun _ _ => old
  · cases m with
    | store k n v y => exact fun rid B e k' n' d => (h.las rid B e k' n' d).imp fun _ w => put_keeps w ..
    | start i x b y rid B h1 h2 _ h4 =>
      rcases h4 with h4 | ⟨-, rfl⟩
      · exact same h4 rfl rfl
      · intro n C d k j need
        rcases update_cases d with ⟨-, rfl⟩ | ⟨-, d⟩
        · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (h2.2.2.2.1 k j need)
          exact ⟨w.2, by simp [fresh, Store.at, h.stood i k j w e]⟩
        · exact h.las _ _ d k j need
    | name rid e B h1 => exact same h1 rfl rfl
    | enter i n e offset rid r B x y u _ _ h3 => exact same h3 rfl rfl
    | spoil rid B h1 => exact same h1 rfl rfl
    | pass i n g e got y rid r B x _ h2 => exact same h2 rfl rfl
    | _ => exact h.las

theorem holds_first (t : G.Dg → G.Stream) : Holds X [] (first t) :=
  ⟨inv_first t, reads_first t, fun _ _ _ _ e => (by cases e), rfl, fun _ _ k => absurd rfl k, fun _ _ e => (by cases e)⟩

theorem Holds.stored (h : Holds X l s) {rid y} (k : l.Names X rid y) (t n) (need : y.prog.needs t n) :
    ∃ z, l.store t n = some (((reading s).hand rid).las t n, z) := by
  obtain ⟨B, b, rfl⟩ := h.inv.names k
  rw [← h.store]
  simpa [reading, b, Record.hand, strip] using h.las rid B b t n need

theorem Holds.agrees (within : G.corrupt ⊆ G.plus.1) (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Holds X l s)
    {took : G.H → ℕ → List G.Str} (ran : (reading s).Ran X l took) : l.Agrees X took := by
  have I := h.inv
  have E := explains within sh I h.reads
  have names : ∀ {i n x a rid}, l.Started i n x a rid → ∃ y, l.Names X rid y := fun k => by
    obtain ⟨B, b, rfl, -⟩ := I.run _ _ _ _ _ k
    exact ⟨B.req, _, _, _, _, k, (I.each _ _ b).parse⟩
  refine ⟨fun i n out k => ?_, fun rid i n x a j m x' a' k k' => ?_, fun rid i out p => ?_, fun rid i out rid' j out' p p' => ?_,
    fun rid y i out j out' k p p' q tq => ?_, fun rid y k t n u e => ?_, _, E, ran⟩
  · obtain ⟨x, a, rid, b⟩ := h.began i n (by simp [I.got i n out k])
    obtain ⟨y, hy⟩ := names b
    exact ⟨rid, y, hy, n, x, a, b, k⟩
  · obtain ⟨B, b1, rfl, b2, -⟩ := I.run _ _ _ _ _ k
    obtain ⟨B', d1, rfl, d2, -⟩ := I.run _ _ _ _ _ k'
    obtain rfl := Option.some.inj (d1.symm.trans b1)
    refine ⟨rfl, ?_⟩
    rintro rfl
    exact ⟨I.once _ _ _ _ _ _ _ _ k k', Option.some.inj (b2.symm.trans d2)⟩
  · obtain ⟨y, k⟩ := names p.choose_spec.choose_spec.choose_spec.1
    refine ⟨y, k, fun j t c => ?_⟩
    obtain ⟨C, -, -, -, -, cl, -⟩ := I.passed p
    obtain rfl := I.closed_req k cl
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ((I.sound cl).1.1 j t c)
    obtain ⟨B, d, rfl, -⟩ := cl
    obtain ⟨n, k⟩ := ((I.each _ _ d).priv j a e).2.2
    exact ⟨n, _, a, k⟩
  · obtain ⟨C, g, z, got, a, c, f, -, rfl⟩ := I.passed p
    obtain ⟨C', g', z', got', a', c', f', -, rfl⟩ := I.passed p'
    refine ⟨fun (e : g = g') => I.uniq _ _ _ _ _ _ _ c c' f (e ▸ f'), ?_⟩
    rintro rfl
    obtain rfl := c.unique c'
    exact (Prod.mk.inj (Option.some.inj (f.symm.trans f'))).1
  · obtain ⟨got, a⟩ := (E.results rid y i out k p).2.2.1
    obtain ⟨got', a'⟩ := (E.results rid y j out' k p').2.2.1
    rw [a, a']
    unfold Program.target at tq
    unfold Program.showing
    split
    · rfl
    · next e => simp [e] at tq
    · rfl
  · by_cases d : rid ∈ (reading s).done
    · exact ⟨_, (E.shares rid d y k t n u e).1, _, (E.shares rid d y k t n u e).2,
        fun i out p => by rw [(E.results rid y i out k p).2.2.2, e]; rfl⟩
    · exact ⟨0, zero_mem _, _, Points.Shares.zero .., fun i out p => absurd (E.results rid y i out k p).1 d⟩

/-! ## Runs that have passed -/

/-- The call names a pass. -/
def Passing : G.Both → Prop
  | .inr (.judge _ _ (some _)) => True
  | _ => False

theorem passed_stays (h : Inv X l s) {T c a} (m : Move X M s T c a s') {i n out} (e : s.stand i n = .passed out) :
    s'.stand i n = .passed out := by
  have off : ∀ {j k u}, s.stand j k ≠ .passed out → put s.stand j k u i n = .passed out := fun ne =>
    (put_ne _ _ (by rintro ⟨rfl, rfl⟩; exact ne e)).trans e
  cases m with
  | start j x b y rid B _ f =>
    refine off fun k => ?_
    rcases h.used j _ (by rw [k]; nofun) with z | z
    · exact lt_irrefl _ z
    · simp [f.2.1] at z
  | go j k rid B h1 => exact off (by simp [h1])
  | enter j k z offset rid r B x y u h1 => exact off (by simp [h1])
  | pass j k g z got y rid r B x h1 => exact off (by simp [h1])
  | fail j k o h1 => exact off (by rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> simp [h1])
  | _ => exact e

theorem passed_back {T c a} (m : Move X M s T c a s') (np : ¬ Passing c) {i n out} (e : s'.stand i n = .passed out) :
    s.stand i n = .passed out := by
  have off : ∀ {j k u}, put s.stand j k u i n = .passed out → u ≠ .passed out → s.stand i n = .passed out := fun {j k u} e ne => by
    rcases put_cases s.stand j k u i n with ⟨-, -, c⟩ | ⟨-, c⟩
    exacts [absurd (c.symm.trans e) ne, c.symm.trans e]
  cases m with
  | start => exact off e nofun
  | go => exact off e nofun
  | enter => exact off e nofun
  | pass => exact absurd trivial np
  | fail => exact off e nofun
  | _ => exact e

theorem closed_before (h : Inv X l s) {T c a} (m : Move X M s T c a s') (np : ¬ Passing c) {rid C} (k : Closed s' rid C) :
    Closed s rid C := by
  obtain ⟨B', b, rfl, f⟩ := id k
  have old : (∃ B, s.records rid = some B ∧ B.first.isSome) → Closed s rid (strip B') := fun ⟨B, d, e⟩ =>
    have c : Closed s rid (strip B) := ⟨B, d, rfl, e⟩
    k.unique ((m.later h).closed c) ▸ c
  have upd : ∀ {n B B₁}, update s.records n (some B₁) rid = some B' → s.records n = some B → B₁.first = B.first →
      ∃ B, s.records rid = some B ∧ B.first.isSome := fun e d w => by
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [⟨_, d, w ▸ f⟩, ⟨_, e, f⟩]
  refine old ?_
  cases m with
  | start i x a y n B _ _ _ hB =>
    rcases hB with hB | ⟨-, rfl⟩
    · exact upd b hB rfl
    · rcases update_cases b with ⟨rfl, rfl⟩ | ⟨-, e⟩
      exacts [absurd f (by simp [strip, fresh]), ⟨_, e, f⟩]
  | name n z B hB => exact upd b hB rfl
  | enter i n z offset g r B x y u _ _ hB => exact upd b hB rfl
  | spoil n B hB => exact upd b hB rfl
  | pass => exact absurd trivial np
  | _ => exact ⟨_, b, f⟩

/-- Each run that has passed took the replies of the run on values. Each name that has passed has such a run, and its program,
digest and replies meet `Q`. -/
structure Ended (X : G.Profile) (l : G.Log) (s : G.Func) (took : G.H → ℕ → List G.Str)
    (Q : G.Dg → G.Program → G.Dg → G.Replies → Prop) : Prop where
  run : ∀ i n out, s.stand i n = .passed out → ∃ rid C x a, l.Started i n x a rid ∧ Closed s rid C ∧
    (took i n).length = C.req.prog.last ∧ ∀ b, C.run (s.streams C.req.prog rid) b = C.req.prog.written X (took i n)
  name : ∀ rid C g z, Closed s rid C → C.first = some (g, z) → (∀ b, Q rid C.req.prog g (C.run (s.streams C.req.prog rid) b)) ∧
    ∃ i n x a out, l.Started i n x a rid ∧ s.stand i n = .passed out

variable {took took' : G.H → ℕ → List G.Str} {Q Q' : G.Dg → G.Program → G.Dg → G.Replies → Prop} {l' : G.Log}

theorem ended_first (t : G.Dg → G.Stream) : Ended X [] (first t) took Q :=
  ⟨nofun, fun _ _ _ _ ⟨_, e, _⟩ => by cases e⟩

theorem Ended.mono (k : Ended X l s took Q) (hl : l ⊆ l') (ht : ∀ i n out, s.stand i n = .passed out → took' i n = took i n)
    (hQ : ∀ rid P g e, Q rid P g e → Q' rid P g e) : Ended X l' s took' Q' where
  run i n out e := by
    obtain ⟨rid, C, x, a, s1, r⟩ := k.run i n out e
    exact ⟨rid, C, x, a, hl s1, by rwa [ht i n out e]⟩
  name rid C g z c f :=
    let ⟨q, i, n, x, a, out, s1, e⟩ := k.name rid C g z c f
    ⟨fun b => hQ _ _ _ _ (q b), i, n, x, a, out, hl s1, e⟩

theorem Ended.move (h : Inv X l s) (k : Ended X l s took Q) {T c a} (m : Move X M s T c a s') (np : ¬ Passing c) :
    Ended X l s' took Q where
  run i n out e := by
    obtain ⟨rid, C, x, b, s1, c, r⟩ := k.run i n out (passed_back m np e)
    exact ⟨rid, C, x, b, s1, (m.later h).closed c, by rwa [(m.later h).streams (h.closed_known c)]⟩
  name rid C g z c f := by
    replace c := closed_before h m np c
    obtain ⟨q, i, n, x, b, out, s1, e⟩ := k.name rid C g z c f
    exact ⟨by rwa [(m.later h).streams (h.closed_known c)], i, n, x, b, out, s1, passed_stays h m e⟩

theorem Ended.pass (h : Inv X l s) (k : Ended X l s took Q) {T i n g e got y}
    (m : Move X M s T (.inr (.judge i n (some (g, e, got, y)))) () s') {rid r B} (st : s.stand i n = .going rid r)
    (hB : s.records rid = some B) (len : (took i n).length = B.req.prog.last)
    (run : ∀ b, B.run (s.streams B.req.prog rid) b = B.req.prog.written X (took i n)) (q : ∀ b, Q rid B.req.prog g (B.run (s.streams B.req.prog rid) b)) :
    Ended X l s' took Q := by
  have later := m.later h
  have str := later.streams (h.each _ _ hB).known
  have stay := fun i n out => passed_stays (i := i) (n := n) (out := out) h m
  obtain ⟨x, a, s1⟩ := h.back i n rid (.inr ⟨r, st⟩)
  cases m with
  | still => exact k
  | fail _ _ _ h1 => exact k.move h (Move.fail (M := M) (T := T) i n none h1) id
  | pass _ _ _ _ _ _ rid' r' B' x' h1 h2 =>
    cases st.symm.trans h1
    cases hB.symm.trans h2
    refine ⟨fun j o out w => ?_, fun n' C g' z c f => ?_⟩
    · rcases put_cases s.stand i n _ j o with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
      · exact ⟨rid, strip { B with first := some (g, (B.first.map (·.2)).getD y) }, x, a, s1, ⟨_, by simp, rfl, rfl⟩, len, run⟩
      · obtain ⟨rid', C, x', b, s2, cl, r⟩ := k.run j o out (c.symm.trans w)
        exact ⟨rid', C, x', b, s2, later.closed cl, r⟩
    · obtain ⟨B₀, b, rfl, f'⟩ := c
      rcases update_cases b with ⟨rfl, rfl⟩ | ⟨-, b⟩
      · cases f
        exact ⟨q, i, n, x, a, _, s1, put_self ..⟩
      · obtain ⟨q', j, o, x', a', out, s2, w⟩ := k.name n' _ g' z ⟨B₀, b, rfl, f'⟩ f
        exact ⟨q', j, o, x', a', out, s2, stay _ _ _ w⟩

/-- The clause on replies. -/
theorem Ended.replies (within : G.corrupt ⊆ G.plus.1) (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Holds X l s)
    (k : Ended X l s took Q) {rid} (d : rid ∈ (reading s).done) {y} (p : l.Names X rid y) :
    (∃ i n x a, l.Started i n x a rid ∧ (took i n).length = y.prog.last ∧ (reading s).run rid = y.prog.written X (took i n)) ∧
    ∀ i n x a out, l.Started i n x a rid → ⟨.inl (.result i n), some out⟩ ∈ l → (reading s).run rid = y.prog.written X (took i n) := by
  obtain ⟨C, c⟩ := d
  obtain rfl := h.inv.closed_req p c
  obtain ⟨w, f⟩ := Option.isSome_iff_exists.1 c.choose_spec.2.2
  obtain ⟨j, b, pr, -⟩ := (h.inv.sound c).1.2.2
  have r3 := (reading_at within sh h.inv c (g := w.1) (z := w.2) f pr).2.2.1
  have key : ∀ {i n x a out}, l.Started i n x a rid → s.stand i n = .passed out →
      (took i n).length = C.req.prog.last ∧ (reading s).run rid = C.req.prog.written X (took i n) := fun s1 e => by
    obtain ⟨rid', C', x', a', s2, c', len, run⟩ := k.run _ _ _ e
    obtain rfl := h.reads.one _ _ _ _ _ _ _ _ s1 s2
    obtain rfl := c.unique c'
    exact ⟨len, r3.trans (run b)⟩
  obtain ⟨-, i, n, x, a, out, s1, e⟩ := k.name rid C w.1 w.2 c f
  exact ⟨⟨i, n, x, a, s1, key s1 e⟩, fun i n x a out s1 g => (key s1 (h.inv.got _ _ _ g)).2⟩

end SeedEngine.Proof.Agreed
