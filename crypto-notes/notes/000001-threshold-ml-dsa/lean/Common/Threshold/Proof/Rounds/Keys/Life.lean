import Common.Threshold.Proof.Rounds.Keys.Orderly
/-! # The toy of keys beside obedient cheaters: a whole life -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {s : ℕ} {C : Finset (Fin N)}
  {rule : History F G N → Task (types F G N)} {n : ℕ} {mobile : Prop} {g : Hash G → F}

abbrev Game (Φ : Setting F G N) := Config (scheme Φ .none)
/-- No step was taken in a run of another coordinator. -/
def Own (s : ℕ) (w : Log (scheme Φ .none)) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events → run.unpair.1 = s
variable (g s) in
/-- The facts on one session that a life beside obedient cheaters needs. -/
structure Facts (M : Model (scheme Φ .none)) (I : Book F G N → Mail (scheme Φ .none) → List (Rec Φ) → Game Φ → Prop) : Prop where
  init : ∀ C, I ⟨0, fun _ => none⟩ (fun _ => none) [] (start C ((), fun _ => {}, [], []))
  session : ∀ m u l c t, I m u l c → Leads g (coordinator Φ .none) s M t l ((coordinator Φ .none).lead () s t m) (u, [], c) fun x z =>
    I x.2 z.1 (closing t l x.1 z) z.2.2 ∧ (t.Safe M z.2.2.log → Authentic z.2.2.log (closing t l x.1 z) →
      (∀ f ∈ x.1.found, (coordinator Φ .none).Stands s z.2.2.log ⟨t, z.2.1, x.1⟩ l 2 f) ∧
      ((coordinator Φ .none).Due () t → t.Has {} → x.1.found = [] →
        Sure g ((coordinator Φ .none).done s M z.2.2.log ⟨t, z.2.1, x.1⟩ l)))
  made : ∀ m u l c, I m u l c → Authentic c.log l → ∀ r ∈ l, ∀ X D, r.verdict.key = some (X, D) →
    (∃ h, h.key = X ∧ r.Made c.log h D) ∧ ((∃ a, r.task.new = some (a, D)) ∨ ∃ h x, r.task = .adopt h D x)
  got : ∀ m u l c, I m u l c → Authentic c.log l → Own s c.log → ∀ h x D, listed s (history l) h = some (x, D) →
    ∀ d ∈ D, c.log.Clean d → Got c.log h d fun i run _ => c.log.Noted i run (.token x)

variable {M : Model (scheme Φ .none)} {I : Book F G N → Mail (scheme Φ .none) → List (Rec Φ) → Game Φ → Prop}
variable (s C I) in
/-- What holds of either game between sessions. -/
structure World (m : Book F G N) (l : List (Rec Φ)) (c : Game Φ) : Prop where
  bad : ∀ i, c.log.Corrupt i → i ∈ C
  inv : I m (fun _ => none) l c
  settled : Settled (coordinator Φ .none) s (l.flatMap (·.frames)) (fun _ => none) c
  kept : ∀ f ∈ l.flatMap (·.frames), c.log.Clean f.card → f.Kept
  covers : ∀ r ∈ l, ∀ f ∈ r.frames, ∀ y, f.input.2 = .inl y → r.task.Covers y
  own : Own s c.log
theorem World.authentic {m l c} (h : World s C I m l c) : Authentic c.log l := fun f hf q => .inl (h.kept f hf q)
theorem World.calm {m l c} (h : World s C I m l c) (t) : Placid (coordinator Φ .none) s [] t l (fun _ => none, [], c) :=
  ⟨h.settled, rfl, nofun, nofun, fun _ _ _ _ _ q => .inl (h.own _ _ _ _ _ q), nofun⟩
theorem World.next {m m' l c t v} {z : Place (scheme Φ .none)} (h : World s C I m l c) (calm : Placid (coordinator Φ .none) s [] t l z)
    (same : ∀ i, z.2.2.log.Corrupt i ↔ c.log.Corrupt i) (inv : I m' z.1 (closing t l v z) z.2.2) :
    World s C I m' (closing t l v z) z.2.2 := by
  refine ⟨fun i q => h.bad i ((same i).1 q), calm.empty ▸ inv, calm.empty ▸ calm.settled, fun f hf q => ?_, fun r hr f hf y hy => ?_,
    fun _ _ _ _ _ q => (calm.own _ _ _ _ _ q).resolve_right nofun⟩
  · rcases List.mem_append.1 (show f ∈ z.2.1.flatten ++ l.flatMap (·.frames) from hf) with hf | hf
    · exact calm.kept f hf q
    · exact h.kept f hf ((clean_iff _ _).2 (mt (same _).2 ((clean_iff _ _).1 q)))
  · rcases List.mem_cons.1 hr with rfl | hr
    exacts [(calm.covers f hf y hy).1, h.covers r hr f hf y hy]
/-- At its end, a session on the next task of the rule was safe. -/
theorem World.safe (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) {m} {r : Rec Φ} {l c} (h : World s C I m (r :: l) c)
    (told : Told rule (history l)) (e : r.task = rule (history l)) : r.task.Safe (model Φ .none mobile) c.log := by
  have all : ∀ q ∈ r :: l, Borne C q.task := fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [e ▸ borne_next o told, borne_told o told _ (List.mem_map_of_mem hq)]
  refine safe_of h.bad (all r List.mem_cons_self) (fun i run a b x st => ?_) fun x hx => ?_
  · obtain ⟨o', n', ev⟩ := id st
    obtain ⟨f, hf, -, q⟩ := (h.settled.1.started i run _ (h.own _ _ _ _ _ ev) st).resolve_right nofun
    obtain ⟨q', hq', hf⟩ := List.mem_flatMap.1 hf
    have cov := h.covers q' hq' f hf _ (by rw [q])
    have b' := all q' hq'
    cases t : q'.task <;> rw [t] at cov b' <;> try exact cov.elim
    obtain ⟨rfl, rfl⟩ := cov
    exact ⟨b'.2 _ rfl, b'.1 _ rfl⟩
  · obtain ⟨⟨_, _⟩, li, -⟩ := (o _ told).1.2 x (e ▸ hx)
    obtain ⟨-, -, q, hq, a, Q, t, k, br, sub⟩ := listed_told o told li
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨⟨h₀, k₀, mk⟩, -⟩ := fa.made _ _ _ _ h.inv h.authentic q' (List.mem_cons_of_mem _ hq') _ _ k
    obtain rfl : h₀.com = a := by
      obtain ⟨⟨P, sh, -⟩, -⟩ := mk
      dsimp only at t
      rw [t] at sh
      rcases sh with sh | ⟨_, sh⟩ <;> cases sh
      rfl
    exact ⟨q', h₀, Q, Q, t, k₀, br, sub, mk⟩
theorem due_next (o : Orderly s C rule n) {r : Rec Φ} {l : List (Rec Φ)} (told : Told rule (history l)) (e : r.task = rule (history l)) :
    (coordinator Φ .none).Due () r.task ∧ r.task.Has {} := by
  have io := e ▸ (o _ told).1
  refine ⟨⟨fun x hx => ?_, fun x hx => (io.1 x hx).1.le, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨_, _⟩, li, sub, -⟩ := io.2 x hx
    exact sub.trans (listed_told o told li).2.1
  · have := io.new
    cases t : r.task <;> rw [t] at this <;> first | trivial | exact ⟨(Nat.zero_le _).trans_lt (this _ rfl).2, (this _ rfl).1⟩
  · obtain ⟨_, -, -, q, -⟩ := io.2 x hx
    simpa using q
  · simp [(io.1 x hx).1]
theorem World.holds (fa : Facts s g M I) (o : Orderly s C rule n) {m} {r : Rec Φ} {l c} (h : World s C I m (r :: l) c)
    (told : Told rule (history l)) (e : r.task = rule (history l)) : ∀ x ∈ r.task.old, ∀ d ∈ x.2, Holds c.log l x.1 d := by
  intro x hx d hd
  obtain ⟨⟨_, _⟩, li, sub, -⟩ := (o _ told).1.2 x (e ▸ hx)
  exact holds_listed (fun q hq X D k => (fa.made _ _ _ _ h.inv h.authentic q (List.mem_cons_of_mem _ hq) X D k).1) li (sub hd)
theorem token_suffix {w w' : Log (scheme Φ .none)} (suf : w.events <:+ w'.events) {h d x}
    (a : Got w h d fun i run _ => w.Noted i run (.token x)) : Got w' h d fun i run _ => w'.Noted i run (.token x) := by
  obtain ⟨i, e, run, y, sh, ⟨o, n, st⟩, ⟨x₁, o₁, n₁, k, k'⟩, x₂, o₂, n₂, t, t'⟩ := a
  exact ⟨i, e, run, y, sh, ⟨o, n, suf.subset st⟩, ⟨x₁, o₁, n₁, suf.subset k, k'⟩, x₂, o₂, n₂, suf.subset t, t'⟩
theorem not_excused {w : Log (scheme Φ .none)} (own : Own s w) (r d) : ¬ (coordinator Φ .none).Excused s w r d :=
  fun ⟨⟨_, _, _, _, _, a, b⟩, _⟩ => a (own _ _ _ _ _ b)
/-- With nobody corrupt, each party is able and on time, so no finding stands. -/
theorem none_stands (fa : Facts s g M I) (o : Orderly s C rule n) {m m' l c v t} {z : Place (scheme Φ .none)}
    (h₀ : World s C I m l c) (told : Told rule (history l)) (et : t = rule (history l)) (calm : Placid (coordinator Φ .none) s [] t l z)
    (h : World s C I m' (closing t l v z) z.2.2) (suf : c.log.events <:+ z.2.2.log.events)
    (clean : ∀ i, ¬ z.2.2.log.Corrupt i) (k f) : ¬ (coordinator Φ .none).Stands s z.2.2.log ⟨t, z.2.1, v⟩ l k f := by
  rintro ⟨-, -, d, -, q⟩
  have cl := (clean_iff z.2.2.log d).2 (clean d)
  refine q.elim (· cl) fun q => q.2 ⟨⟨cl, fun x hx hd => ?_, not_excused h.own _ d⟩, ?_⟩
  · have hold := h.holds fa o told et x hx d hd
    obtain ⟨⟨y, D⟩, li, sub, -, ad⟩ := (et ▸ (o _ told).1).2 x hx
    clear et
    unfold Record.Had
    cases t <;> try exact hold
    rename_i a P y'
    cases hx
    obtain ⟨rfl, unmoved⟩ := ad _ _ _ rfl
    have first := fa.got _ _ _ _ h₀.inv h₀.authentic h₀.own _ _ _ li d (sub hd)
      ((clean_iff _ _).2 fun q => clean d (suf.subset q))
    refine ⟨token_suffix suf first, fun f hf e il w hw => ?_, fun q hq ⟨P', b, Q, e⟩ => ?_⟩
    · obtain ⟨u, rfl, su, ⟨i, ei, t', st⟩, -⟩ := first_some _ _ _ _ hw
      refine token_suffix ((List.suffix_or_suffix_of_suffix suf su).resolve_right fun q => ?_) first
      have st' : c.log.Started i f.input.1 t' := started_suffix _ _ q st
      obtain ⟨o', n', ev⟩ := id st'
      obtain ⟨f', hf', e₁, e₂⟩ := (h₀.settled.1.started i _ _ (h₀.own _ _ _ _ _ ev) st').resolve_right nofun
      obtain ⟨y', hy'⟩ := Sum.isLeft_iff.1 il
      have := (calm.covers f hf y' hy').2 f' hf' (e₁.trans (ei.trans e.symm)) (by rw [e₂])
      rw [e₂] at this; cases this
    · exact absurd e (unmoved _ (List.mem_map_of_mem hq) _ _ _)
  · rintro (⟨f', hf', e, nk⟩ | ⟨a, -⟩)
    exacts [nk (calm.kept f' hf' (e ▸ cl)), a]
/-- A session that is done with no finding announced what the history asks. -/
theorem told_next (fa : Facts s g M I) {m} {r : Rec Φ} {l c} (h : World s C I m (r :: l) c) (told : Told rule (history l))
    (e : r.task = rule (history l)) (done : Sure g ((coordinator Φ .none).done s M c.log r l)) : Told rule (history (r :: l)) := by
  have mk := fa.made _ _ _ _ h.inv h.authentic r List.mem_cons_self
  have none : r.task.new = none → (∀ a P x, r.task ≠ .adopt a P x) → r.verdict.key = none := fun a b => by
    cases k : r.verdict.key with
    | none => rfl
    | some y => rcases (mk y.1 y.2 k).2 with ⟨_, q⟩ | ⟨_, _, q⟩; exacts [absurd (a.symm.trans q) nofun, absurd q (b _ _ _)]
  show Told rule ((r.task, r.verdict) :: history l)
  rw [e]
  refine .cons told ?_
  rw [← e]
  unfold Coordinator.done at done
  cases t : r.task <;> rw [t] at done mk none <;> first | exact none rfl nofun | skip
  all_goals
    obtain ⟨a, D, ⟨⟨-, k, old, -⟩, -⟩, -⟩ := done _ (by simp only [Pg.pure_eq, fixed_ret, PMF.support_pure]; rfl)
    rw [t] at old
    rcases (mk _ _ k).2 with ⟨_, q⟩ | ⟨_, _, q⟩ <;> cases q
  exacts [⟨_, k⟩, k.trans (by rw [← old _ rfl]), k.trans (by rw [← old _ rfl])]

variable (s C I rule n g M) in
/-- What holds when `k` sessions are left. -/
def Life (k : ℕ) (m : Book F G N) (held : Fin N → Option (Store F G N)) (u : Mail (scheme Φ .none)) (l : List (Rec Φ)) (c : Game Φ) : Prop :=
  u = (fun _ => none) ∧ l.length + k = n + 1 ∧ Told rule (history l) ∧ (∀ q ∈ l, q.verdict.found = []) ∧ World s C I m l c ∧
    (∃ l' c', World s C I m l' c' ∧ Mirror held c c' ∧ history l' = history l ∧
      (l.flatMap (·.frames)).map Frame.sign = (l'.flatMap (·.frames)).map Frame.sign) ∧
    ∀ r l₀, l = r :: l₀ → Told rule (history l₀) ∧ r.task = rule (history l₀) ∧
      ((∃ h P m, r.task = .sign h P m) → Sure g ((coordinator Φ .none).done s M c.log r l₀))
theorem life_init (fa : Facts s g (model Φ .none mobile) I) {held : Fin N → Option (Store F G N)} (h : ∀ i, held i = none ↔ i ∉ C)
    (h' : ∀ i, (held i).getD {} = {}) :
    Life s C rule n g (model Φ .none mobile) I (n + 1) ⟨0, fun _ => none⟩ held (fun _ => none) [] (start C ((), fun _ => {}, [], [])) := by
  have w : ∀ C' ⊆ C, World s C I ⟨0, fun _ => none⟩ [] (start C' ((), fun _ => {}, [], [])) := fun C' sub =>
    ⟨fun i q => sub (by simpa [Log.Corrupt] using q), fa.init C', Settled.start _ _, nofun, nofun, fun _ _ _ _ _ q => by simp at q⟩
  exact ⟨rfl, Nat.zero_add _, .nil, nofun, w C subset_rfl, ⟨[], _, w ∅ (empty_subset _), ⟨rfl, fun i => by simp [h, Log.Corrupt],
    fun i => by simp [Log.Corrupt], fun i => (h' i).symm, rfl⟩, rfl, rfl⟩, nofun⟩
theorem life_step (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) {k m} {b : (following Φ .none s rule).σ} {u l c}
    (h : Life s C rule n g (model Φ .none mobile) I (k + 1) m b.2.1 u l c) (y)
    (hy : y ∈ (guarded g (coordinator Φ .none) s (model Φ .none mobile) (l.flatMap (·.frames)) ((following Φ .none s rule).pick l b) u c).support) :
    Runs g (coordinator Φ .none) (model Φ .none mobile) y.1.1.1 l (following Φ .none s rule) ((coordinator Φ .none).lead () s y.1.1.1 m)
      y.1.1.2 (y.1.2, [], y.2) fun x b z =>
        Life s C rule n g (model Φ .none mobile) I k x.2 b.2.1 z.1 (closing y.1.1.1 l x.1 z) z.2.2 := by
  obtain ⟨rfl, len, told, nof, w, ⟨l', c', w', mi, hist, lp⟩, -⟩ := h
  obtain rfl := (guarded_pure _ _ _).1 hy
  have told' : Told rule (history l') := hist ▸ told
  have real := fa.session m _ l c (rule (history l)) w.inv
  have virt := fa.session m _ l' c' (rule (history l)) w'.inv
  refine ((runs_twin even (fun _ _ _ _ _ => trivial) lp _ (b.1, b.2.1, (rule (history l)).parties.toList) (fun _ => none, [], c)
    (fun _ => none, [], c') (fun d => Option.isSome_iff_exists.2 ⟨d, machine_of_sole (w := c.log) fun _ => Iff.rfl⟩)
    ⟨rfl, rfl, mi, w.calm _, w'.calm _, rfl⟩ virt).and_leads real).mono ?_
  rintro x b' z ⟨⟨z', tw, ⟨inv', fin'⟩, same, -, suf'⟩, inv, -⟩
  have W := w.next tw.calm same inv
  have W' := w'.next tw.calm' (fun i => iff_of_false (tw.mirror.clean i) (mi.clean i)) inv'
  have e' : rule (history l) = rule (history l') := by rw [hist]
  obtain ⟨st, dn⟩ := fin' (W'.safe fa o told' e') W'.authentic
  have nil : x.1.found = [] := List.eq_nil_iff_forall_not_mem.2 fun f hf =>
    none_stands fa o w' told' e' tw.calm' W' suf' tw.mirror.clean 2 f (st f hf)
  have du := due_next (r := ⟨rule (history l), z'.2.1, x.1⟩) o told' e'
  have done := dn du.1 du.2 nil
  have hist' : history (closing (rule (history l)) l' x.1 z') = history (closing (rule (history l)) l x.1 z) :=
    congrArg (List.cons _) hist
  refine ⟨tw.calm.empty, by simp only [closing, List.length_cons]; omega, hist' ▸ told_next fa W' told' e' done, fun q hq => ?_, W,
    ⟨_, _, W', tw.mirror, hist', ?_⟩, ?_⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    exacts [nil, nof q hq]
  · rw [frames_closing, frames_closing, List.map_append, List.map_append, tw.same, lp]
  · rintro r l₀ ⟨⟩
    refine ⟨told, rfl, fun ⟨h, P, m', t⟩ => ?_⟩
    unfold Coordinator.done at done ⊢
    dsimp only at t done ⊢
    rw [t] at done ⊢
    exact done
theorem sure_and {p : Prog (Hash G) (fun _ => F) Prop} {Q : Prop} (h : Sure g p) (q : Q) : Sure g ((· ∧ Q) <$> p) := by
  intro a ha
  rw [fixed_map, PMF.mem_support_map_iff] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨h b hb, q⟩
/-- A task of the kind `P` announced the holding `h`. -/
def Announced (P : Task (types F G N) → Prop) (l : History F G N) (h : Holding (types F G N)) : Prop :=
  ∃ q ∈ l, P q.1 ∧ ∃ D, q.2.key = some (h.key, D) ∧ ((∃ Q, q.1.new = some (h.com, Q)) ∨ ∃ Q x, q.1 = .adopt h Q x)
theorem Announced.made {P} {w : Log (scheme Φ .none)} {l : List (Rec Φ)} {h} (a : Announced P (history l) h)
    (made : ∀ r ∈ l, ∀ X D, r.verdict.key = some (X, D) → ∃ h, h.key = X ∧ r.Made w h D) : ∃ q ∈ l, P q.task ∧ ∃ D, q.Made w h D := by
  obtain ⟨q, hq, p, D, k, sh⟩ := a
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  obtain ⟨⟨X, c⟩, e, m⟩ := made r hr _ _ k
  obtain ⟨⟨Q', sh', -⟩, -⟩ := id m
  refine ⟨r, hr, p, D, ?_⟩
  obtain ⟨Y, c'⟩ := h
  dsimp only at e sh sh'
  subst e
  rcases sh with ⟨Q, sh⟩ | ⟨Q, x, sh⟩ <;> rcases sh' with sh' | ⟨y, sh'⟩
  · cases sh.symm.trans sh'; exact m
  · rw [sh'] at sh; cases sh
  · rw [sh] at sh'; cases sh'
  · cases sh.symm.trans sh'; exact m
theorem life_served (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) {m held u l c}
    (h : Life s C rule n g (model Φ .none mobile) I 0 m held u l c) :
    Sure g ((coordinator Φ .none).served (model Φ .none mobile) {} s l c) := by
  obtain ⟨-, len, -, nof, w, -, last⟩ := h
  obtain _ | ⟨r, l₀⟩ := l
  · simp at len
  obtain ⟨told, e, done⟩ := last r l₀ rfl
  obtain ⟨h, m', t⟩ := (o _ told).2 (by simpa using len)
  rw [← e] at t
  refine goal_sure (w.safe fa o told e) (fun _ => w.authentic) fun d hd a ha => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  refine ⟨even, (due_next o told e).1, (due_next o told e).2, done ⟨_, _, _, t⟩ d hd, ⟨h, m', t⟩, nof, fun d _ => ⟨⟨d, rfl, trivial⟩, fun cl =>
    ⟨cl, fun x hx hd => ?_, not_excused w.own _ d⟩⟩⟩
  have := w.holds fa o told e x hx d hd
  unfold Record.Had
  rw [t]; exact this
theorem wins_of (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) (win)
    (last : ∀ m held u l c, Life s C rule n g (model Φ .none mobile) I 0 m held u l c → Sure g (win s l c)) :
    (coordinator Φ .none).adv (following Φ .none s rule) (model Φ .none mobile) (.fixed g) C (n + 1) win = 1 := by
  refine adv_eq_one (following Φ .none s rule) C (n + 1) _
    (fun k m b u l c => Life s C rule n g (model Φ .none mobile) I k m b.2.1 u l c) (fun r hr => ?_) ?_ fun _ _ _ _ _ => last _ _ _ _ _
  · obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
    exact life_init fa (fun i => by simp [following, obedient]) fun i => by simp only [following, obedient]; split_ifs <;> rfl
  · exact fun k m b u l c h => life_step fa o h
theorem serves_of (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) :
    (coordinator Φ .none).adv (following Φ .none s rule) (model Φ .none mobile) (.fixed g) C (n + 1)
      ((coordinator Φ .none).served (model Φ .none mobile) {}) = 1 := wins_of fa o _ fun _ _ _ _ _ => life_served fa o
theorem serves_after (fa : Facts s g (model Φ .none mobile) I) (o : Orderly s C rule n) {P}
    (src : ∀ l, Told rule l → l.length = n → ∀ x ∈ (rule l).old, Announced P l x.1) :
    (coordinator Φ .none).adv (following Φ .none s rule) (model Φ .none mobile) (.fixed g) C (n + 1)
      ((coordinator Φ .none).servedAfter (model Φ .none mobile) {} P) = 1 := by
  refine wins_of fa o _ fun m held u l c h => sure_and (life_served fa o h) ?_
  obtain ⟨-, len, -, -, w, -, last⟩ := h
  obtain _ | ⟨r, l₀⟩ := l
  · simp at len
  obtain ⟨told, e, -⟩ := last r l₀ rfl
  have len : (history l₀).length = n := by simpa using len
  obtain ⟨h, m', t⟩ := (o _ told).2 len
  have old : (h, h.com.parties) ∈ (rule (history l₀)).old := by rw [t]; rfl
  exact ⟨r, rfl, _, e ▸ old, (src _ told len _ old).made fun q hq X D k =>
    (fa.made _ _ _ _ w.inv w.authentic q (List.mem_cons_of_mem _ hq) X D k).1⟩
end Common.Threshold.Rounds.Keys
