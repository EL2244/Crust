import Common.Threshold.Proof.Rounds.Keys.Serves
import Common.Threshold.Proof.Rounds.Twin
/-! # The toy of keys: a key passes to another coordinator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {s o : ℕ} {C : Finset (Fin N)}
  {mobile : Prop} {g : Hash G → F} {a : Committee (types F G N)} {m₀ : ℕ}

/-! ## The life under the other name -/
theorem eldest_cons (x) {l : History F G N} (h : l ≠ []) : eldest a (x :: l) = eldest a l := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [eldest, List.getLast?_cons_cons]
theorem eldest_append (l : History F G N) {q : History F G N} (h : q ≠ []) : eldest a (l ++ q) = eldest a q := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.cons_append, eldest_cons _ (by simp [h]), ih]
theorem abroad_listed {l : History F G N} (h : Told (abroad a m₀) l) (ne : l ≠ []) :
    listed o l (eldest a l) = some (Nat.pair o 0, a.parties) := by
  induction h with
  | nil => exact absurd rfl ne
  | @cons l v _ hv ih =>
    by_cases e : l = []
    · subst e
      obtain ⟨X, hX⟩ : ∃ X, v.key = some (X, a.parties) := hv
      simp [listed, abroad, eldest, hX, Task.new]
    · rw [eldest_cons _ e]
      simp only [abroad, if_neg e] at hv ⊢
      simpa only [listed, hv] using ih e
theorem abroad_tasks {l : History F G N} (h : Told (abroad a m₀) l) : ∀ q ∈ l, ∀ x P c Q, q.1 ≠ .reshare x P c Q := by
  induction h with
  | nil => nofun
  | cons _ _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · unfold abroad; split_ifs <;> nofun
    · exact ih q hq
theorem abroad_orderly (b : Bears C a) (n : ℕ) : Orderly o C (abroad a m₀) (n + 1) := fun l told => by
  by_cases e : l = []
  · subst e
    exact ⟨⟨by rintro _ ⟨⟩; exact ⟨rfl, b.1, b.2⟩, nofun⟩, nofun⟩
  · rw [abroad, if_neg e]
    exact ⟨⟨nofun, by rintro _ ⟨⟩; exact ⟨_, abroad_listed told e, subset_rfl, b.1, nofun⟩⟩, fun _ => ⟨_, _, rfl⟩⟩
variable (s) in
/-- What the first life leaves: the clean parties have the sharing `x` of `h`, nobody was told to move a key, and no step
was in a run of the coordinator `s`. -/
structure Base (h : Holding (types F G N)) (x : ℕ) (c : Game Φ) : Prop where
  net : Net c
  got : ∀ d ∈ h.com.parties, c.log.Clean d → Got c.log h d fun i run _ => c.log.Noted i run (.token x)
  born : c.log.Born h
  still : ∀ i run y c' v, ¬ c.log.Started i run (.reshare y c' v)
  away : ∀ i run x o n, .step i run x o n ∈ c.log.events → run.unpair.1 ≠ s
theorem World.base (ne : s ≠ o) (b : Bears C a) {m} {q : List (Rec Φ)} {c : Game Φ} (w : World o C (Inv o) m q c) (told : Told (abroad a m₀) (history q))
    (some : q ≠ []) : Base s (eldest a (history q)) (Nat.pair o 0) c := by
  have got := (facts (Φ := Φ) (g := fun _ => 0) (mobile := False)).got _ _ _ _ w.inv w.authentic w.own _ _ _
    (abroad_listed told (by simpa using some))
  have still : ∀ i run y c' v, ¬ c.log.Started i run (.reshare y c' v) := fun i run y c' v st => by
    obtain ⟨_, _, ev⟩ := id st
    obtain ⟨f, hf, -, e⟩ := (w.settled.1.started i run _ (w.own _ _ _ _ _ ev) st).resolve_right nofun
    obtain ⟨r, hr, hf⟩ := List.mem_flatMap.1 hf
    have cov := w.covers r hr f hf _ (by rw [e])
    have := abroad_tasks told _ (List.mem_map_of_mem hr)
    cases t : r.task <;> rw [t] at cov <;> first | exact cov | exact this _ _ _ _ t
  refine ⟨w.inv.net, got, .inr ?_, still, fun i run x y n e => w.own _ _ _ _ _ e ▸ ne.symm⟩
  obtain ⟨d, hd, out⟩ : ∃ d ∈ a.parties, d ∉ C := by
    by_contra q
    push Not at q
    have := b.2
    rw [inter_eq_left.2 q] at this
    exact absurd b.1 (not_le.2 this)
  obtain ⟨i, e, run, y, ⟨v, rfl | ⟨_, rfl⟩⟩, st, nt, -⟩ := got d hd ((clean_iff _ _).2 fun q => out (w.bad d q))
  exacts [⟨d, hd, i, e, run, v, st, nt⟩, absurd st (still _ _ _ _ _)]
theorem Base.inv {h x} {c : Game Φ} (b : Base s h x c) : Inv s (Lead Φ).fresh (fun _ => none) [] c :=
  ⟨b.net, ⟨⟨nofun, nofun, fun _ _ _ l ⟨_, _, e⟩ => absurd l (b.away _ _ _ _ _ e)⟩, nofun⟩, rfl, nofun,
    ⟨nofun, fun _ _ _ l _ ⟨_, _, _, e, _⟩ => absurd l (b.away _ _ _ _ _ e), nofun⟩, nofun, fun _ => rfl, nofun⟩

/-! ## The life at home -/
variable {h : Holding (types F G N)} {x : ℕ}
/-- The task after the sessions `l`. -/
def errand (h : Holding (types F G N)) (x m₀ : ℕ) (l : List (Rec Φ)) : Task (types F G N) :=
  if l = [] then .adopt h h.com.parties x else .sign h h.com.parties m₀
theorem errand_cases (l : List (Rec Φ)) : l = [] ∧ errand h x m₀ l = .adopt h h.com.parties x ∨
    l ≠ [] ∧ errand h x m₀ l = .sign h h.com.parties m₀ := by
  unfold errand; split_ifs with e; exacts [.inl ⟨e, rfl⟩, .inr ⟨e, rfl⟩]
variable (s C h x) in
/-- What holds of either game between sessions at home. -/
structure Home (c₀ : Game Φ) (m : Book F G N) (l : List (Rec Φ)) (c : Game Φ) : Prop where
  base : Base s h x c₀
  after : c₀.log.events <:+ c.log.events
  bad : ∀ i, c.log.Corrupt i → i ∈ C
  inv : Inv s m (fun _ => none) l c
  kept : ∀ f ∈ l.flatMap (·.frames), c.log.Clean f.card → f.Kept
  covers : ∀ f ∈ l.flatMap (·.frames), ∀ y c' v, f.input.2 ≠ .inl (.reshare y c' v)
  own : ∀ i run x o n, .step i run x o n ∈ c.log.events → run.unpair.1 = s ∨ .step i run x o n ∈ c₀.log.events
variable {c₀ c : Game Φ} {m m' : Book F G N} {l : List (Rec Φ)}
theorem Home.authentic (w : Home s C h x c₀ m l c) : Authentic c.log l := fun f hf q => .inl (w.kept f hf q)
theorem Home.calm (w : Home s C h x c₀ m l c) (t) : Placid (Lead Φ) s c₀.log.events t l (fun _ => none, [], c) :=
  ⟨w.inv.set, rfl, nofun, nofun, w.own, nofun⟩
theorem Home.next {v} {z : Place (scheme Φ .none)} (w : Home s C h x c₀ m l c)
    (calm : Placid (Lead Φ) s c₀.log.events (errand h x m₀ l) l z) (same : ∀ i, z.2.2.log.Corrupt i ↔ c.log.Corrupt i)
    (suf : c.log.events <:+ z.2.2.log.events) (inv : Inv s m' z.1 (closing (errand h x m₀ l) l v z) z.2.2) :
    Home s C h x c₀ m' (closing (errand h x m₀ l) l v z) z.2.2 := by
  refine ⟨w.base, w.after.trans suf, fun i q => w.bad i ((same i).1 q), calm.empty ▸ inv, fun f hf q => ?_, fun f hf y c' v e => ?_,
    calm.own⟩ <;> rcases List.mem_append.1 (show f ∈ z.2.1.flatten ++ l.flatMap (·.frames) from hf) with hf | hf
  · exact calm.kept f hf q
  · exact w.kept f hf ((clean_iff _ _).2 (mt (same _).2 ((clean_iff _ _).1 q)))
  · have := (calm.covers f hf _ e).1
    rcases errand_cases (h := h) (x := x) (m₀ := m₀) l with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t] at this <;> exact this
  · exact w.covers f hf y c' v e
theorem Home.still (w : Home s C h x c₀ m l c) (i run y c' v) : ¬ c.log.Started i run (.reshare y c' v) := fun st => by
  obtain ⟨o', n', ev⟩ := id st
  rcases w.own _ _ _ _ _ ev with q | q
  · obtain ⟨f, hf, -, e⟩ := (w.inv.set.1.started i run _ q st).resolve_right nofun
    exact w.covers f hf y c' v (by rw [e])
  · exact w.base.still _ _ _ _ _ ⟨o', n', q⟩
theorem Home.safe (b : Bears C h.com) (w : Home s C h x c₀ m l c) (l₀ : List (Rec Φ)) :
    (errand h x m₀ l₀).Safe (model Φ .none mobile) c.log := by
  have born : c.log.Born h := w.base.born.imp id fun ⟨d, hd, i, e, r, v, st, nt⟩ =>
    ⟨d, hd, i, e, r, v, started_suffix' w.after st, noted_suffix w.after nt⟩
  have old : (model Φ .none mobile).Fitting c.log h.com ∧ (∃ h', h'.key = h.key ∧ (model Φ .none mobile).Protects c.log false h') ∧
      ∀ i run y c' v, c.log.Started i run (.reshare y c' v) → y.key = h.key → (model Φ .none mobile).Fit c.log y := by
    refine ⟨fitting w.bad b, ⟨h, rfl, born, fun h' re => ?_⟩, fun _ _ _ _ _ st => absurd st (w.still _ _ _ _ _)⟩
    cases re with
    | first => exact fit w.bad b
    | next _ ag =>
      obtain ⟨_, _, -, i, -, run, st⟩ := ag
      exact absurd st (w.still _ _ _ _ _)
  rcases errand_cases (h := h) (x := x) (m₀ := m₀) l₀ with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t] <;>
    exact ⟨fun _ _ => id, nofun, by rintro _ ⟨⟩; exact old⟩
theorem errand_due (b : Bears C h.com) (l₀ : List (Rec Φ)) : (Lead Φ).Due () (errand h x m₀ l₀) ∧ (errand h x m₀ l₀).Has {} := by
  rcases errand_cases (h := h) (x := x) (m₀ := m₀) l₀ with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t] <;>
    exact ⟨⟨by rintro _ ⟨⟩; exact subset_rfl, nofun, trivial⟩, by rintro _ ⟨⟩; simpa using b.1, nofun⟩
theorem Home.free {r : Rec Φ} (w : Home s C h x c₀ m l c) (d) : ¬ (Lead Φ).Excused s c.log r d :=
  fun ⟨_, _, _, _, _, _, ⟨_, _, _, _, st⟩, _⟩ => w.still _ _ _ _ _ st
/-- A clean party can sign once the key is listed. -/
theorem Home.able {r : Rec Φ} (w : Home s C h x c₀ m (r :: l) c) (t : r.task = .sign h h.com.parties m₀)
    (li : listed s (history l) h = some (x, h.com.parties)) {d} (cl : c.log.Clean d) : (Lead Φ).Able s c.log r l d := by
  refine ⟨cl, fun y hy hd => ?_, w.free d⟩
  unfold Record.Had
  rw [t] at hy ⊢
  cases hy
  exact holds_listed (fun q hq X D k => ((facts (Φ := Φ) (g := fun _ => 0) (mobile := False)).made _ _ _ _ w.inv w.authentic q
    (List.mem_cons_of_mem _ hq) X D k).1) li hd
/-- With nobody corrupt, no finding stands. -/
theorem Home.none_stands {v} {z : Place (scheme Φ .none)} (calm : Placid (Lead Φ) s c₀.log.events (errand h x m₀ l) l z)
    (w : Home s C h x c₀ m' (closing (errand h x m₀ l) l v z) z.2.2) (clean : ∀ i, ¬ z.2.2.log.Corrupt i)
    (li : l ≠ [] → listed s (history l) h = some (x, h.com.parties)) (k f) :
    ¬ (Lead Φ).Stands s z.2.2.log ⟨errand h x m₀ l, z.2.1, v⟩ l k f := by
  rintro ⟨-, -, d, -, q⟩
  have cl := (clean_iff z.2.2.log d).2 (clean d)
  refine q.elim (· cl) fun q => q.2 ⟨?_, ?_⟩
  · rcases errand_cases (h := h) (x := x) (m₀ := m₀) l with ⟨rfl, t⟩ | ⟨ne, t⟩
    · refine ⟨cl, fun y hy hd => ?_, w.free d⟩
      have links := calm.links
      have base := w.base
      have after := w.after
      clear w calm q
      generalize errand h x m₀ [] = t' at *
      subst t
      cases hy
      have first := base.got d hd ((clean_iff _ _).2 fun q => clean d (after.subset q))
      refine ⟨token_suffix after first, fun f hf e il u hu => ?_, nofun⟩
      obtain ⟨u, rfl, su, ⟨i, ei, t', st⟩, -⟩ := first_some _ _ _ _ hu
      refine token_suffix ((List.suffix_or_suffix_of_suffix after su).resolve_right fun q => ?_) first
      obtain ⟨_, _, ev⟩ : c₀.log.Started i f.input.1 t' := started_suffix _ _ q st
      exact base.away _ _ _ _ _ ev (links f hf)
    · exact w.able t (li ne) cl
  · rintro (⟨f', hf', e, nk⟩ | ⟨p, -⟩)
    exacts [nk (calm.kept f' hf' (e ▸ cl)), p]
/-- After a session that is done, the key is listed. -/
theorem Home.listed {r : Rec Φ} {M : Model (scheme Φ .none)} (w : Home s C h x c₀ m (r :: l) c) (t : r.task = errand h x m₀ l)
    (li : l ≠ [] → listed s (history l) h = some (x, h.com.parties)) (done : Sure g ((Lead Φ).done s M c.log r l)) :
    Keys.listed s (history (r :: l)) h = some (x, h.com.parties) := by
  have mk := (facts (Φ := Φ) (g := fun _ => 0) (mobile := False)).made _ _ _ _ w.inv w.authentic r List.mem_cons_self
  show Keys.listed s ((r.task, r.verdict) :: history l) h = _
  unfold Coordinator.done at done
  rcases errand_cases (h := h) (x := x) (m₀ := m₀) l with ⟨-, e⟩ | ⟨ne, e⟩ <;> rw [t, e] at done mk ⊢
  · obtain ⟨_, D, ⟨⟨-, k, -⟩, -⟩, -⟩ := done _ (by simp only [Pg.pure_eq, fixed_ret, PMF.support_pure]; rfl)
    rcases (mk _ _ k).2 with ⟨_, q⟩ | ⟨_, _, q⟩ <;> cases q
    simp [Keys.listed, k]
  · cases k : r.verdict.key with
    | none => simpa only [Keys.listed, k] using li ne
    | some y => rcases (mk y.1 y.2 k).2 with ⟨_, q⟩ | ⟨_, _, q⟩ <;> cases q

/-- No key is given, so a holding on record was made by a session. -/
theorem made_of_holds {w : Log (scheme Φ .none)} {d} (p : Holds w l h d) : ∃ q ∈ l, ∃ D, q.Made w h D := by
  induction l with
  | nil => exact p.elim
  | cons r l ih =>
    exact p.elim (fun ⟨D, m, _⟩ => ⟨r, List.mem_cons_self, D, m⟩) fun p =>
      (ih p.2).imp fun _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
theorem servesAfterHandover : ServesAfterHandover := by
  intro F G _ _ _ N Φ mobile C s o n j a m₀ ne big few K M
  have b : Bears C a := ⟨big, few⟩
  refine (fixedAndRandom_ge _ (ε := 0) fun g => ?_).imp fun E h => le_antisymm (Env.pr_le_one _ _) ((sub_zero (1 : ℝ)).ge.trans h)
  rw [sub_zero]
  refine (Twin.adv_eq_one (K := K) (M := M) ne.symm C (j + 1) _
    (fun k m b u l c => Life o C (abroad a m₀) (n + 1) g M (Inv o) k m b.2.1 u l c)
    (fun q k m b u l c => let h := eldest a (history q); let x := Nat.pair o 0
      u = (fun _ => none) ∧ q.length = n + 2 ∧ l.length + k = j + 2 ∧ (∀ r ∈ l, r.verdict.found = [] ∧ r.task.new = none) ∧
      (l ≠ [] → listed s (history l) h = some (x, a.parties)) ∧ (∃ c₀ c₀' l' c', Home s C h x c₀ m l c ∧ Home s C h x c₀' m l' c' ∧
        Mirror b.2.1 c c' ∧ history l' = history l ∧ (l.flatMap (·.frames)).map Frame.sign = (l'.flatMap (·.frames)).map Frame.sign) ∧
      ∀ r l₀, l = r :: l₀ → r.task = errand h x m₀ l₀ ∧ (l₀ ≠ [] → listed s (history l₀) h = some (x, a.parties) ∧
        Sure g (K.done s M c.log r l₀))) (fun r hr => ?_) (fun k m b' u l c h => ?_) ?_ ?_ ?_).ge
  · obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
    exact life_init facts (fun i => by simp) fun i => by dsimp only; split_ifs <;> rfl
  · exact life_step facts (abroad_orderly b n) (b := b') h (((abroad a m₀ (history l), b'.1, b'.2.1,
      (abroad a m₀ (history l)).parties.toList), u), c) ((guarded_pure _ _ _).2 rfl)
  · rintro m b' u q c ⟨-, len, told, -, w, ⟨q', c', w', mi, hist, -⟩, -⟩
    have some : q ≠ [] := by rintro rfl; simp at len
    have one := w.base ne b told some
    have two := w'.base ne b (hist ▸ told) (by rintro rfl; exact some (List.map_eq_nil_iff.1 hist.symm))
    rw [hist] at two
    exact ⟨rfl, len, Nat.zero_add _, nofun, fun e => absurd rfl e, ⟨c, c', [], c', ⟨one, List.suffix_rfl, w.bad, one.inv, nofun, nofun,
      fun _ _ _ _ _ => .inr⟩, ⟨two, List.suffix_rfl, w'.bad, two.inv, nofun, nofun, fun _ _ _ _ _ => .inr⟩, mi, rfl, rfl⟩, nofun⟩
  · rintro q k m b' u l c ⟨rfl, lq, len, nof, li, ⟨c₀, c₀', l', c', w, w', mi, hist, lp⟩, -⟩
    have task : home o (n + 2) a m₀ (history (l ++ q)) = errand (eldest a (history q)) (Nat.pair o 0) m₀ l := by
      have some : history q ≠ [] := by intro e; rw [List.map_eq_nil_iff.1 e] at lq; cases lq
      rw [home, errand, history, List.map_append, eldest_append _ some]
      simp [lq, eldest]
    have same : errand (eldest a (history q)) (Nat.pair o 0) m₀ l' = errand (eldest a (history q)) (Nat.pair o 0) m₀ l := by
      have : l' = [] ↔ l = [] := by rw [← List.map_eq_nil_iff, ← List.map_eq_nil_iff (l := l)]; exact iff_of_eq (congrArg (· = []) hist)
      simp only [errand, this]
    dsimp only
    rw [task]
    generalize hh : eldest a (history q) = h at *
    obtain rfl : a = h.com := by rw [← hh]; rfl
    have real := ends (g := g) (mobile := mobile) (fun _ _ _ _ _ => trivial) w.inv (errand h (Nat.pair o 0) m₀ l)
    have virt := ends (g := g) (mobile := mobile) (fun _ _ _ _ _ => trivial) w'.inv (errand h (Nat.pair o 0) m₀ l)
    refine ((runs_twin even (fun _ _ _ _ _ => trivial) lp _ (b'.1, b'.2.1, (errand h (Nat.pair o 0) m₀ l).parties.toList)
      (fun _ => none, [], c) (fun _ => none, [], c')
      (fun d => Option.isSome_iff_exists.2 ⟨d, machine_of_sole (w := c.log) fun _ => Iff.rfl⟩)
      ⟨rfl, rfl, mi, w.calm _, w'.calm _, rfl⟩ virt).and_leads real).mono ?_
    rintro y b'' z ⟨⟨z', tw, ⟨inv', fin'⟩, keep, suf, suf'⟩, inv, -⟩
    have W := w.next tw.calm keep suf inv
    have calm' := tw.calm'
    rw [← same] at calm' inv' fin'
    have W' := w'.next calm' (fun i => iff_of_false (tw.mirror.clean i) (mi.clean i)) suf' inv'
    have li' : l' ≠ [] → listed s (history l') h = some (Nat.pair o 0, h.com.parties) := fun e => hist ▸ li fun q => e (by
      subst q; exact List.map_eq_nil_iff.1 hist)
    obtain ⟨st, dn⟩ := fin' (W'.safe b _) (allFair_of W'.authentic)
    have nil : y.1.found = [] := List.eq_nil_iff_forall_not_mem.2 fun f hf =>
      Home.none_stands calm' W' tw.mirror.clean li' 2 f (st f hf).1
    have done := dn (errand_due b _).1 (errand_due b _).2 nil
    have now := W'.listed rfl li' done
    rw [same] at W' now done
    have hist' : history (closing (errand h (Nat.pair o 0) m₀ l) l' y.1 z') = history (closing (errand h (Nat.pair o 0) m₀ l) l y.1 z) :=
      congrArg (List.cons _) hist
    refine ⟨tw.calm.empty, lq, by simp only [closing, List.length_cons]; omega, fun r hr => ?_, fun _ => hist' ▸ now,
      ⟨_, _, _, _, W, W', tw.mirror, hist', ?_⟩, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      exacts [⟨nil, by unfold errand; split_ifs <;> rfl⟩, nof r hr]
    · rw [frames_closing, frames_closing, List.map_append, List.map_append, tw.same, lp]
    · rintro r l₀ ⟨⟩
      refine ⟨rfl, fun e => ⟨li e, ?_⟩⟩
      unfold Coordinator.done at done ⊢
      simp only [errand, if_neg e] at done ⊢
      exact done
  · rintro q m b' u l c ⟨-, -, len, nof, -, ⟨c₀, -, -, -, w, -⟩, last⟩
    obtain _ | ⟨r, l₀⟩ := l
    · simp at len
    have ne₀ : l₀ ≠ [] := by rintro rfl; simp at len
    obtain ⟨t, rest⟩ := last r l₀ rfl
    obtain ⟨li, done⟩ := rest ne₀
    have t' := t.trans (if_neg ne₀)
    refine sure_and (goal_sure (t ▸ w.safe b l₀) (fun _ => w.authentic) fun d hd y hy => ?_) ⟨r, rfl, (_, _), by rw [t']; rfl, ?_⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨even, t ▸ (errand_due b l₀).1, t ▸ (errand_due b l₀).2, done d hd, ⟨_, _, t'⟩, fun q hq => (nof q hq).1,
        fun d _ => ⟨⟨d, rfl, trivial⟩, w.able t' li⟩⟩
    · obtain ⟨d, hd⟩ := card_pos.1 (((Nat.zero_le _).trans_lt few).trans_le big)
      obtain ⟨x, hx, D, md⟩ := made_of_holds (holds_listed (fun x hx X D k => ((facts (Φ := Φ) (g := g) (mobile := False)).made
        _ _ _ _ w.inv w.authentic x (List.mem_cons_of_mem _ hx) X D k).1) li hd)
      refine ⟨x, hx, ?_, D, md⟩
      obtain ⟨⟨P, sh | ⟨y, sh⟩, -⟩, -⟩ := md
      exacts [absurd ((nof x (List.mem_cons_of_mem _ hx)).2.symm.trans sh) nofun, ⟨_, _, _, sh⟩]
end Common.Threshold.Rounds.Keys
