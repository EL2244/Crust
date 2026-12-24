import Seed.Witness.PhaseBatch
/-! # A corrupt party posts two joins and no dealing, and the replay names it -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
  [hk : Fact (∀ r i j s s', w.Opens r i j s s')]
variable {n : w.τ.Name} {c : F} {ek : A.EK}

/-- Rounds of the parties of S in which nobody follows goes. -/
theorem quiet_runs {S : Finset F} (x : F → Inbox F w.τ) (Q : F → Member F w.τ → Prop) (O : w.Board)
    (h1 : σ.shift.poly = 0 ∧ σ.shift.tail = none) (h2 : ∀ j ∈ S, Free σ j)
    (h3 : ∀ j ∈ S, ∀ σ' : w.State, σ.log ⊆ σ'.log → σ'.exposed = σ.exposed → filtered σ' (x j) = x j)
    (h4 : ∀ j ∈ S, ∃ M, round w.plan (raw z) (env0 z j) (σ.mem j) (x j) = some (M, O j) ∧ Q j M)
    (h5 : ∀ j M, Q j M → M.went = false) :
    ∃ σ', Onward z n S σ σ' ∧ σ'.secret = σ.secret ∧ (σ'.shift.poly = 0 ∧ σ'.shift.tail = none) ∧ (∀ j ∈ S, Free σ' j) ∧
      (∀ j ∈ S, Q j (σ'.mem j)) ∧ (∀ j ∈ S, ∀ u ∈ O j, (j, u.1, u.2.1) ∈ σ'.log) ∧
      (∀ n s b X, (∀ j ∈ S, Even σ j (x j) n s b X) → (s = .reveal → ∀ j M, Q j M → nameOf w.plan M ≠ n) →
        Kept n s b X σ σ') ∧ ∀ P (g : w.Board → w.Adversary α) r,
        Runs (host true z) (g fun i => if i ∈ S then O i else P i) σ' r → Runs (host true z) (stage x S.toList P g) σ
            r := by
  obtain ⟨σ', nx, hQ, kp, run⟩ := stage_runs (z := z) (α := α) true x Q O S.toList σ S.nodup_toList h1
    (fun j hj => h2 j (mem_toList.1 hj)) (fun j hj => h3 j (mem_toList.1 hj)) (fun j hj => h4 j (mem_toList.1 hj))
        (.inl rfl)
  have k := nx.keep fun j hj b => by rw [h5 j _ (hQ j hj)] at b; cases b
  exact ⟨σ', ⟨nx.same, nx.log, fun j hj => nx.mem j (by simpa using hj), fun _ a => by rwa [Sec, k], fun a => k ▸ a⟩, k,
    nx.same.2.2.2.2 ▸ h1, fun j hj => nx.free (h2 j hj), fun j hj => hQ j (mem_toList.2 hj),
    fun j hj => nx.posted j (mem_toList.2 hj), fun n s b X a => kp n s b X fun j hj => a j (mem_toList.1 hj),
    fun P g r a => run P g r (by simp only [mem_toList]; exact a)⟩

/-- The log is timely so far, and no delivery of a step from the rank r on was made. -/
def OnTime (σ : w.State) (r : ℕ) : Prop :=
  σ.late = false ∧ (∀ n s, r ≤ Step.rank s → σ.board n s = none) ∧ σ.final = fun _ => none
theorem OnTime.late {r s b X} (h : OnTime σ r) (hr : r ≤ s.rank) (k : Kept n s b X σ σ') : σ'.late = false ∧
    (∀ n' s', s' ≠ s → σ'.board n' s' = σ.board n' s') ∧ (s ≠ .reveal → σ'.final = σ.final) :=
  let ⟨a1, _, a3⟩ := k ⟨fun c hc => (by rw [h.2.1 n s hr] at hc; cases hc), fun c hc => by rw [h.2.2] at hc; cases hc⟩
  ⟨a1.trans h.1, a3⟩
theorem OnTime.next {r s b X} (h : OnTime σ r) (hr : r ≤ s.rank) (hs : s ≠ .reveal) (k : Kept n s b X σ σ') :
    OnTime σ' (s.rank + 1) := by
  obtain ⟨a1, a3, a4⟩ := h.late hr k
  exact ⟨a1, fun n' s' c => (a3 n' s' fun e => by subst e; omega).trans (h.2.1 n' s' (by omega)), (a4 hs).trans h.2.2⟩
omit hk in
theorem even_of {j : F} {x : Inbox F w.τ} {s : Step} {P : w.Board} (h1 : nameOf w.plan (σ.mem j) = n)
    (h2 : (σ.mem j).last = some s) (hv : (view w.plan (σ.mem j) x).1 = plain s P j)
    (h3 : ∀ i ∈ w.act n, i ∉ σ.corrupt → (P i).isSome)
    (h4 : ∀ i u, P i = some u → (∀ d, u.2.1 = .deal d → u.2.2.1 = d.1) ∧ ∀ c, u.2.1 = .spread c → u.2.2.2 = c) {X}
    (h5 : s = .reveal → x = X ∧ Extends σ n X) : Even σ j x n s (fun i => (P i).map (·.2.1)) X := ⟨h1, fun t ht => by
  rw [hv]
  refine ⟨Option.some.inj (ht.symm.trans h2), funext fun i => by simp [plain, Function.comp_def], fun i hi => ?_,
    fun i a e => ?_, h5⟩
  · simpa [plain] using h3 i (h1 ▸ (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ((if_pos rfl).symm.trans e)
    exact ⟨fun d c => congrFun ((h4 i u hu).1 d c) j, fun d c => congrFun ((h4 i u hu).2 d c) j⟩⟩
omit hk in
theorem seen_note (m : Member F w.τ) (x : Inbox F w.τ) (c s i) : (note w.plan m x c s).seen s i =
    (m.seen s i <|> if i ∈ active w.plan m then ((under x c).1 s i).map (c, ·.1) else none) := by
  simp only [note, Function.update_self]
omit hk in
theorem note_idle {m : Member F w.τ} {x : Inbox F w.τ} {c s} (h : ∀ i, x.1 s i = none) : note w.plan m x c s = m := by
  simp [note, under, h]
omit hk in
theorem late_idle {m : Member F w.τ} {x : Inbox F w.τ} {c s} (h : ∀ i, x.1 s i = none) : late w.plan m x c s = m := by
  rw [late, note_idle h, ite_self]
omit hk in
theorem catchUp_idle {m : Member F w.τ} {x : Inbox F w.τ} (h : ∀ s ≠ .reveal, s ≠ .decide → ∀ i, x.1 s i = none)
    (hd : note w.plan m x (.name (nameOf w.plan m)) .decide = m) (hj : m.joins ≠ none) : catchUp w.plan m x = m := by
  unfold catchUp
  simp only [late_idle (h .join nofun nofun), hd, late_idle (h .deal nofun nofun), late_idle (h .state nofun nofun),
    late_idle (h .spread nofun nofun), note_idle (h .gather nofun nofun)]
  rw [if_neg fun c => hj c.1]
  obtain ⟨J, e⟩ := Option.ne_none_iff_exists'.1 hj
  cases m
  cases e
  rfl
/-- The posts P of the step s beside the posts Q of the step t. -/
def both (s : Step) (P : w.Board) (t : Step) (Q : w.Board) (j : F) : Inbox F w.τ :=
  (fun u => if u = s then (give s P j).1 u else (give t Q j).1 u, fun _ _ => none)
theorem filtered_both {s t} {P Q : w.Board} {j} (h : ∀ i y, P i = some y → y.2.1.step = s ∧ Sig σ i y.1 y.2.1)
    (h' : ∀ i y, Q i = some y → y.2.1.step = t ∧ Sig σ i y.1 y.2.1) (σ' : w.State) (a : σ.log ⊆ σ'.log)
    (b : σ'.exposed = σ.exposed) : filtered σ' (both s P t Q j) = both s P t Q j := by
  refine Prod.ext (funext fun u => ?_) rfl
  have e1 := congrFun (congrArg Prod.fst (filtered_give (j := j) h σ' a b)) u
  have e2 := congrFun (congrArg Prod.fst (filtered_give (j := j) h' σ' a b)) u
  simp only [filtered, both] at e1 e2 ⊢
  split_ifs
  exacts [e1, e2]
omit hk in
theorem under_both {s t} {P Q : w.Board} {j} (c u) : (under (both s P t Q j) c).1 u =
    if u = s then (under (give s P j) c).1 u else (under (give t Q j) c).1 u := by
  simp only [under, both]
  split_ifs <;> rfl
omit hk in
/-- A replay that stops at its first stage. -/
theorem replay_first {m : Member F w.τ} {sd two} {a b} (ha : (a, b) ≠ (∅, ∅, ∅))
    (h1 : m.twice ∪ two ∪ {j ∈ active w.plan m | ∃ c u, m.seen .join j = some (c, .malformed .join u)} ∪
      (compare w.plan m .join (.name (nameOf w.plan m)) fun j => (sd j).map fun s => .join
        (keyPair w.plan (raw z) (nameOf w.plan m) j s).1).1 = a)
    (h2 : (compare w.plan m .join (.name (nameOf w.plan m)) fun j => (sd j).map fun s => .join
        (keyPair w.plan (raw z) (nameOf w.plan m) j s).1).2 = b) : replay w.plan (raw z) m sd two = (a, b) := by
  unfold replay
  simp only [h1, h2]
  rw [List.singleton_append, List.find?_cons_of_pos]
  · rfl
  · exact @decide_eq_true _ (_) ha

/-- The joins P, with a second join of c. -/
def twoJoins (n : w.τ.Name) (c : F) (ek : A.EK) (P : w.Board) (j : F) : Inbox F w.τ :=
  ((give .join P j).1, fun s i => if s = .join ∧ i = c then some (.name n, .join ek) else none)
def voiding (n : w.τ.Name) (c : F) (ek : A.EK) (g : w.Adversary α) : w.Adversary α :=
  let S := (w.act n).erase c
  relay S .join (fun _ => none) (on n (pJoin n)) fun P => stage (twoJoins n c ek P) S.toList (fun _ => none) fun P =>
    relay S .deal P (fun _ => none) fun P => relay S .state P (fun _ => none) fun P => relay S .decide P (fun _ => none)
      fun Q => stage (fun _ => both .decide P .reveal Q c) S.toList (fun _ => none) fun _ => g
structure Marked (n : w.τ.Name) (c : F) (s : Step) (m : Member F w.τ) : Prop where
  name : nameOf w.plan m = n
  last : m.last = some s
  went : m.went = false
  run : runOf w.plan m = runN n
  joins : m.joins ≠ none
  seen : m.seen .join = on n fun i => (.name n, .join (w.keyOf n i))
  twice : m.twice = {c}
  held : s = .state → m.held c = none
  voids : s = .reveal → ∀ i, m.seen .decide i = if i ∈ (w.act n).erase c then some (.name n, .decide none) else none
  later : ∀ t, s.rank ≤ Step.rank t → m.seen t = fun _ => none
omit hk in
theorem Marked.note {s s' : Step} {m m' : Member F w.τ} (h : Marked n c s m) (hs : s ≠ .join) (hr : s.rank < s'.rank)
    {P : w.Board} {j : F} (e : m'.batch = m.batch ∧ m'.out = m.out ∧ m'.last = some s' ∧ m'.went = m.went ∧
      m'.joins = m.joins ∧ m'.seen = (noteAt w.plan m (give s P j) s).seen ∧
      m'.twice = (noteAt w.plan m (give s P j) s).twice) (hh : s' = .state → m'.held c = none)
    (hv : s' = .reveal → ∀ i, m'.seen .decide i =
      if i ∈ (w.act n).erase c then some (.name n, .decide none) else none) :
    Marked n c s' m' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  refine ⟨by rw [← h.name, nameOf, e1, e2]; rfl, e3, e4.trans h.went,
    by rw [← h.run, runOf, frameOf, nameOf, active, e1, e2, e5]; rfl, e5 ▸ h.joins, ?_, ?_, hh, hv,
    fun t ht => ?_⟩
  · rw [e6, ← h.seen]
    exact Function.update_of_ne hs.symm ..
  · rw [e7, ← h.twice]
    simp [Phase.note, under, give, h.later s le_rfl]
  · rw [e6, ← h.later t (by omega)]
    exact Function.update_of_ne (fun e : t = s => by subst e; omega) ..

theorem voiding_runs (hl : w.Live) (ht : w.plan.timely = true) (hb : n.1.val ≤ f) (hn : #n.2 ≤ f) (hc : c ∈ w.act n)
    (hk : ek ≠ w.keyOf n c) (hT : w.base.T ≤ #((w.act n).erase c)) (he : c ∈ σ.exposed) (he' : c ∈ σ.corrupt)
    (h1 : σ.shift.poly = 0 ∧ σ.shift.tail = none)
    (h : ∀ j ∈ (w.act n).erase c, Free σ j ∧ σ.mem j = { batch := n.1, out := n.2 }) :
    ∃ σ', Onward z n ((w.act n).erase c) σ σ' ∧ σ'.secret = σ.secret ∧ (σ'.shift.poly = 0 ∧ σ'.shift.tail = none) ∧
      (∀ j ∈ (w.act n).erase c, Free σ' j ∧ σ'.mem j =
          { batch := n.1 + 1, out := n.2 ∪ {c}, found := some ({c}, {c}) }) ∧
      (w.base.committee \ w.first = w.act n → OnTime σ 0 → σ'.late = false) ∧
      ∀ (g : w.Adversary α) r, Runs (host true z) g σ' r → Runs (host true z) (voiding n c ek g) σ r := by
  set S := (w.act n).erase c with hS
  have sub : ∀ {j}, j ∈ S → j ∈ w.act n := mem_of_mem_erase
  have board : ∀ {τ : w.State} {O : F → Post F w.τ} {s : Step}, (∀ j ∈ S, ∀ u ∈ some (O j), (j, u.1, u.2.1) ∈ τ.log) →
      (∀ i, (O i).2.1.step = s) → ∀ i u,
      (if i ∈ S then some (O i) else none) = some u → u.2.1.step = s ∧ Sig τ i u.1 u.2.1 := fun a b i u e => by
    obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    exact ⟨b i, .inr (a i hi _ rfl)⟩
  have sees : ∀ {O : F → Post F w.τ} {s : Step} {m : Member F w.τ} (j), (∀ i, context w.plan m s = (O i).1) →
      (view w.plan m (give s (fun i => if i ∈ S then some (O i) else none) j)).1 =
        plain s (fun i => if i ∈ S then some (O i) else none) j := fun j a => view_give (fun i u e => by
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    exact (a i).symm) j
  have even : ∀ {τ : w.State} {O : F → Post F w.τ} {s : Step}, τ.corrupt = σ.corrupt →
      (∀ j ∈ S, Marked n c s (τ.mem j)) → (∀ j ∈ S, ∀ i, context w.plan (τ.mem j) s = (O i).1) →
      (∀ i, (∀ d, (O i).2.1 = .deal d → (O i).2.2.1 = d.1) ∧ ∀ c, (O i).2.1 = .spread c → (O i).2.2.2 = c) →
      s ≠ .reveal →
      ∀ j ∈ S, Even τ j (give s (fun i => if i ∈ S then some (O i) else none) j) n s _ (give s (fun _ => none) c) :=
    fun a q b d hs j hj =>
    even_of (q j hj).name (q j hj).last (sees j (b j hj))
      (fun i hi e => by rw [if_pos (mem_erase.2 ⟨fun x => e (by rw [a, x]; exact he'), hi⟩)]; rfl) (fun i u e => by
        obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
        cases e
        exact d i) (absurd · hs)
  obtain ⟨σ₁, l1, k1, c1, f1, q1, p1, t1, r1⟩ := quiet_runs (z := z) (n := n) (α := α) (give .join fun _ => none)
    (fun _ m => m = { batch := n.1, out := n.2, last := some .join }) (fun j => some (pJoin n j)) h1
    (fun j hj => (h j hj).1) (fun j hj => filtered_give (σ := σ) nofun)
    (fun j hj => ⟨_, by rw [(h j hj).2]; exact round_join rfl rfl rfl hb hn (sub hj) _, rfl⟩) (fun _ _ a => a ▸ rfl)
  have e1 : (fun i => if i ∈ S then some (pJoin n i) else on n (pJoin n) i) = on n (pJoin n) := funext fun i => by
    split_ifs with a
    · exact (on_pos _ (sub a)).symm
    · rfl
  have v1 : ∀ j, (view w.plan { batch := n.1, out := n.2, last := some .join } (twoJoins n c ek (on n (pJoin n)) j)).1 =
      plain .join (on n (pJoin n)) j := fun j => view_on fun _ => rfl
  obtain ⟨σ₂, l2, k2, c2, f2, q2, p2, t2, r2⟩ := quiet_runs (z := z) (n := n) (α := α)
    (twoJoins n c ek (on n (pJoin n))) (fun _ => Marked n c .deal) (fun j => some (pDeal z n j)) c1 f1
    (fun j hj σ' a b => by
      refine Prod.ext (congrArg Prod.fst (filtered_give (σ := σ₁) (fun i u e => ?_) σ' a b) :)
        (funext fun s => funext fun i => ?_)
      · by_cases hi : i ∈ w.act n
        · obtain rfl := Option.some.inj ((on_pos _ hi).symm.trans e)
          by_cases ic : i = c
          · exact ⟨rfl, .inl (by rw [l1.same.2.2.1, ic]; exact he)⟩
          · exact ⟨rfl, .inr (p1 i (mem_erase.2 ⟨ic, hi⟩) _ rfl)⟩
        · cases (on_neg _ hi).symm.trans e
      · simp only [filtered, twoJoins]
        split_ifs with ic
        · exact Option.filter_eq_some_iff.2 ⟨rfl, @decide_eq_true _ (_)
            (And.intro ic.1.symm (.inl (by rw [b, l1.same.2.2.1, ic.2]; exact he)))⟩
        · rfl) (fun j hj => by
      rw [q1 j hj]
      have e : joinsIn w.plan { batch := n.1, out := n.2, last := some .join } (plain .join (on n (pJoin n)) j) =
          on n (w.keyOf n) := funext (in_eq rfl fun i hi => by rw [give_on _ _ _ hi]; rfl)
      have r := round_deal (q := w.plan) (H := raw z) (e := env0 z j) (v1 j) rfl (.inl ht)
        (fun ⟨i, hi, a⟩ => by cases ((congrFun e i).trans (on_pos _ hi)).symm.trans a)
        ((congrFun e j).trans (on_pos _ (sub hj))) rfl
      rw [e] at r
      have u : (under (twoJoins n c ek (on n (pJoin n)) j) (.name n)).1 .join = plain .join (on n (pJoin n)) j .join :=
        congrFun (v1 j) .join
      refine ⟨_, r, rfl, rfl, rfl, rfl, nofun, funext fun i => ?_, ?_, nofun, nofun, fun t a =>
        (Function.update_of_ne (fun e : t = .join => by subst e; exact absurd a (by decide)) ..).trans rfl⟩
      · refine (seen_note { batch := n.1, out := n.2, last := some .join } (twoJoins n c ek (on n (pJoin n)) j)
          (.name n) .join i).trans ?_
        exact ite_congr rfl (fun hi => congrArg (Option.map _) ((congrFun u i).trans (give_on (pJoin n) .join j hi)))
          fun _ => rfl
      · refine (empty_union _).trans (eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hc, _,
          (congrFun u c).trans (give_on _ _ _ hc), .inl ⟨.join ek, by simp [under, twoJoins, context, nameOf,
              Core.plan],
          fun a => hk (Body.join.inj a).symm⟩⟩, fun i hi => ?_⟩)
        obtain ⟨-, _, -, ⟨b, hb, -⟩ | ⟨b, hb, -⟩⟩ := mem_filter.1 hi
        · by_contra ic
          simp [under, twoJoins, ic] at hb
        · cases hb) fun _ _ a => a.went
  have x2 := fun j hj (i : F) => (congrArg Ctx.run (q2 j hj).run : context w.plan (σ₂.mem j) .deal = (pDeal z n i).1)
  obtain ⟨σ₃, l3, k3, c3, f3, q3, p3, t3, r3⟩ := quiet_runs (z := z) (n := n) (α := α)
    (give .deal fun i => if i ∈ S then some (pDeal z n i) else none) (fun _ => Marked n c .state)
    (fun j => some (lone (.run (runN n)) (.state (statement w.plan (raw z) (env0 z j) (σ₂.mem j)
      (plain .deal (fun i => if i ∈ S then some (pDeal z n i) else none) j))))) c2 f2
    (fun j hj => filtered_give (board p2 fun _ => rfl))
    (fun j hj => Turns.intro (round_state (sees j (x2 j hj)) (q2 j hj).last (.inl ht))
      (Prod.ext (congrArg Ctx.run (q2 j hj).run) rfl)
      ((q2 j hj).note nofun (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => by
        simp [received, receive, plain, hS]) nofun)) fun _ _ a => a.went
  have x3 := fun j hj => (congrArg Ctx.run (q3 j hj).run : context w.plan (σ₃.mem j) .state = .run (runN n))
  obtain ⟨σ₄, l4, k4, c4, f4, q4, p4, t4, r4⟩ := quiet_runs (z := z) (n := n) (α := α) (give .state _)
    (fun _ => Marked n c .decide) (fun j => some (pDecide z n none j)) c3 f3
    (fun j hj => filtered_give (board p3 fun _ => rfl))
    (fun j hj => Turns.intro (n' := noteAt w.plan (σ₃.mem j) _ .state) (s' := .decide) (b := .decide none)
      (ps := fun _ => none) (sl := fun _ => none) (round_of rfl (q3 j hj).last (fun _ => .inl ht) (by
      unfold spread
      refine if_neg fun a => ?_
      obtain ⟨-, d, hd, -⟩ := a c (show c ∈ w.act (nameOf w.plan (σ₃.mem j)) from (q3 j hj).name.symm ▸ hc)
      cases ((q3 j hj).held rfl).symm.trans hd)) (Prod.ext (congrArg Ctx.name (q3 j hj).name) rfl)
      ((q3 j hj).note nofun (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun nofun)) fun _ _ a => a.went
  have x4 := fun j hj (i : F) =>
    (congrArg Ctx.name (q4 j hj).name : context w.plan (σ₄.mem j) .decide = (pDecide z n none i).1)
  obtain ⟨σ₅, l5, k5, c5, f5, q5, p5, t5, r5⟩ := quiet_runs (z := z) (n := n) (α := α)
    (give .decide fun i => if i ∈ S then some (pDecide z n none i) else none) (fun _ => Marked n c .reveal)
    (fun j => some (lone (.name n) (.reveal (w.seed n j)))) c4 f4 (fun j hj => filtered_give (board p4 fun _ => rfl))
    (fun j hj => Turns.intro (round_reveal (sees j (x4 j hj)) (q4 j hj).last (hT.trans (card_le_card fun i hi =>
      mem_filter.2 ⟨by rw [show active w.plan _ = w.act n from congrArg w.act (q4 j hj).name]; exact sub hi, _, by
        simp only [plain, if_true, if_pos hi]; rfl⟩)))
      (congrArg (fun n => lone (.name n) (.reveal (w.seed n j))) (q4 j hj).name)
      ((q4 j hj).note nofun (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun fun _ i => by
        refine (seen_note (σ₄.mem j) _ _ .decide i).trans ?_
        rw [(q4 j hj).later .decide le_rfl, show context w.plan (σ₄.mem j) .decide = .name n from x4 j hj i,
          under_give fun i u e => by
            obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
            cases e
            rfl, show active w.plan _ = w.act n from congrArg w.act (q4 j hj).name, ← hS]
        by_cases d : i ∈ S
        · simp only [plain, if_true, if_pos d, if_pos (sub d)]; rfl
        · simp [plain, d])) fun _ _ a => a.went
  have x5 := fun j hj => (congrArg Ctx.name (q5 j hj).name : context w.plan (σ₅.mem j) .reveal = .name n)
  have ud : (under (both .decide (fun i => if i ∈ S then some (pDecide z n none i) else none) .reveal
      (fun i => if i ∈ S then some (lone (.name n) (.reveal (w.seed n i))) else none) c) (.name n)).1 .decide =
      plain .decide (fun i => if i ∈ S then some (pDecide z n none i) else none) c .decide := by
    rw [under_both, if_pos rfl, under_give fun i u e => by
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      rfl]
  have vr : ∀ j ∈ S, (view w.plan (σ₅.mem j) (both .decide (fun i => if i ∈ S then some (pDecide z n none i) else none)
      .reveal (fun i => if i ∈ S then some (lone (.name n) (.reveal (w.seed n i))) else none) c)).1 .reveal =
      plain .reveal (fun i => if i ∈ S then some (lone (.name n) (.reveal (w.seed n i))) else none) c .reveal :=
    fun j hj => by
      rw [view, under_both, if_neg nofun]
      exact congrFun (sees (O := fun i => lone (.name n) (.reveal (w.seed n i))) (s := .reveal) (m := σ₅.mem j) c
        fun _ => x5 j hj) .reveal
  obtain ⟨σ₆, l6, k6, c6, f6, q6, -, t6, r6⟩ := quiet_runs (z := z) (n := n) (α := α)
    (fun _ => both .decide (fun i => if i ∈ S then some (pDecide z n none i) else none) .reveal
      (fun i => if i ∈ S then some (lone (.name n) (.reveal (w.seed n i))) else none) c)
    (fun _ m => m = { batch := n.1 + 1, out := n.2 ∪ {c}, found := some ({c}, {c}) }) (fun _ => none) c5 f5
    (fun j hj => filtered_both (board (fun i hi u e => l5.log (p4 i hi u e)) fun _ => rfl) (board p5 fun _ => rfl))
    (fun j hj => by
      have q := q5 j hj
      have v := vr j hj
      generalize σ₅.mem j = m at q v
      refine ⟨_, round_blame q.last (.inl ht), ?_⟩
      have a : active w.plan m = w.act n := congrArg w.act q.name
      rw [verdictOf, catchUp_idle (fun s h1 h2 i => by simp [both, give, h1, h2]) (by
        rw [q.name]
        have e1 : (note w.plan m _ (.name n) .decide).seen = m.seen := Function.update_eq_self_iff.2 (funext fun i => by
          rw [ud, a, q.voids rfl, ← hS]
          by_cases d : i ∈ S <;> simp [plain, d])
        have e2 : (note w.plan m _ (.name n) .decide).twice = m.twice :=
          (congrArg _ (filter_false_of_mem fun i _ => by
            rw [ud, q.voids rfl, ← hS]
            by_cases d : i ∈ S <;> simp [plain, d, under, both, pDecide, lone])).trans (union_empty _)
        exact congrArg₂ (fun a b => { m with seen := a, twice := b }) e1 e2) q.joins]
      generalize hd : seedsIn w.plan m _ = sd
      have hd : ∀ i ∈ w.act n, sd i = if i ∈ S then some (w.seed n i) else none := fun i hi => by
        rw [← hd, seedsIn, a, if_pos hi, v]; simp only [plain, if_true]; split_ifs <;> rfl
      have : compare w.plan m .join (.name (nameOf w.plan m)) (fun i => (sd i).map fun s => .join
          (keyPair w.plan (raw z) (nameOf w.plan m) i s).1) = (∅, {c}, {c}) := by
        rw [compare, a, q.seen, q.name]
        refine Prod.ext (filter_false_of_mem fun i hi ⟨x, hx, u, hu, e⟩ => e ?_) (congrArg (fun y => (y, y)) (ext
            fun i => ?_))
        · rw [hd i hi] at hu
          split_ifs at hu
          · cases hu; exact Option.some.inj (hx.symm.trans (on_pos _ hi))
          · cases hu
        · simp only [mem_filter, mem_singleton]
          by_cases hi : i ∈ w.act n
          · simp [on_pos _ hi, hi, hd i hi, hS]
          · simpa [hi] using fun e : i = c => hi (e ▸ hc)
      rw [replay_first (a := {c}) (by simp) (by
          rw [this, q.twice, a, q.seen, filter_false_of_mem fun i _ => by simp [view, under, both],
            filter_false_of_mem fun i hi => by simp [on_pos _ hi]]
          simp) (congrArg Prod.snd this), next,
        show m.batch = n.1 from congrArg Prod.fst q.name, show m.out = n.2 from congrArg Prod.snd q.name,
        if_pos ht, union_assoc, union_self]) fun _ _ a => a ▸ rfl
  refine ⟨σ₆, ((((l1.trans l2).trans l3).trans l4).trans l5).trans l6, by rw [k6, k5, k4, k3, k2, k1], c6,
    fun j hj => ⟨f6 j hj, q6 j hj⟩, fun hf o0 => ?_, fun g r a => r1 _ _ r ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := t1 n .join (fun i => (on n (pJoin n) i).map (·.2.1)) (give .join (fun _ => none) c)
      (fun j hj => by rw [Even, (h j hj).2]; exact ⟨rfl, nofun⟩) nofun ⟨fun b hb => (by
        rw [o0.2.1 n _ (Nat.zero_le _)] at hb; cases hb), fun b hb => by rw [o0.2.2] at hb; cases hb⟩
    obtain ⟨b1, -, b3, b4⟩ := t2 n .join _ _ (fun j hj => even_of (by rw [q1 j hj]; rfl) (by rw [q1 j hj])
      (by rw [q1 j hj]; exact v1 j) (fun i hi _ => by rw [on_pos _ hi]; rfl) (fun i u e => by
        obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
        cases e
        exact ⟨nofun, nofun⟩) nofun) nofun a2
    have o2 : OnTime σ₂ 2 := ⟨b1.trans (a1.trans o0.1), fun n' s a => by
      have : s ≠ .join := fun e => by subst e; exact absurd a (by decide)
      rw [b3 n' s this, a3 n' s this, o0.2.1 n' s (Nat.zero_le _)], (b4 nofun).trans ((a4 nofun).trans o0.2.2)⟩
    have s2 := l2.same.1.trans l1.same.1
    have o3 := o2.next (s := .deal) le_rfl nofun (t3 n .deal _ _ (even s2 q2 x2
      (fun i => ⟨fun d e => by cases e; rfl, nofun⟩) nofun)
      nofun)
    have o4 := o3.next (s := .state) le_rfl nofun (t4 n .state _ _ (even (l3.same.1.trans s2) q3 (fun j hj _ => x3 j hj)
      (fun _ => ⟨nofun, nofun⟩) nofun) nofun)
    have s4 := l4.same.1.trans (l3.same.1.trans s2)
    have o5 := o4.next (s := .decide) (by decide) nofun
      (t5 n .decide _ _ (even s4 q4 x4 (fun _ => ⟨nofun, nofun⟩) nofun) nofun)
    have s5 := l5.same.1.trans s4
    have inS : ∀ l, Honest σ₅ l → nameOf w.plan (σ₅.mem l) = n → l ∈ S := fun l a _ =>
      mem_erase.2 ⟨fun e => a.2 (by rw [s5, e]; exact he'), hf ▸ a.1⟩
    refine (o5.late (s := .reveal) (by decide) (t6 n .reveal (fun i => (if i ∈ S then
      some (lone (.name n) (.reveal (w.seed n i))) else none).map (·.2.1))
      (both .decide (fun i => if i ∈ S then some (pDecide z n none i) else none) .reveal
        (fun i => if i ∈ S then some (lone (.name n) (.reveal (w.seed n i))) else none) c)
      (fun j hj => ⟨(q5 j hj).name, fun t e => ?_⟩)
      fun _ j M e d => ?_)).1
    · rw [vr j hj]
      refine ⟨Option.some.inj (e.symm.trans (q5 j hj).last), funext fun i => by simp [plain, Function.comp_def],
        fun i hi => ?_, fun i a e => ?_, fun _ => ⟨rfl, fun l a b => ⟨fun i y hy => .inl ?_, fun l' a' b' i hi =>
          .inl (by rw [(q5 l' (inS l' a' b')).twice, ← (q5 l (inS l a b)).twice]; exact hi)⟩⟩⟩
      · rw [show active w.plan _ = w.act n from congrArg w.act (q5 j hj).name] at hi
        rw [plain, if_pos rfl, if_pos (mem_erase.2 ⟨fun x => (mem_sdiff.1 hi).2 (by rw [s5, x]; exact he'),
          (mem_sdiff.1 hi).1⟩)]
        rfl
      · rw [plain, if_pos rfl] at e
        split_ifs at e <;> cases e
        exact ⟨nofun, nofun⟩
      · rw [(q5 l (inS l a b)).voids rfl, ← hS] at hy
        obtain ⟨d, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hy
        rw [ud, plain, if_pos rfl, if_pos d]
        rfl
    · have := congrArg Prod.snd (e ▸ d)
      exact (mem_sdiff.1 hc).2 (this ▸ mem_union_right _ (mem_singleton_self c))
  rw [e1]
  exact r2 _ _ r (r3 _ _ r (r4 _ _ r (r5 _ _ r (r6 _ _ r a))))

/-- The post u from each party of S. -/
def only (S : Finset F) (u : Option (Post F w.τ)) : w.Board := fun i => if i ∈ S then u else none
theorem votes_only {S : Finset F} {m : Member F w.τ} (h : S ⊆ active w.plan m) (x g j) :
    #S ≤ votes w.plan m (plain .decide (only S (some (lone x (.decide g)))) j) g :=
  card_le_card fun i hi => mem_filter.2 ⟨h hi, _, by simp only [plain, only, if_true, if_pos hi]; rfl⟩
theorem view_only {S : Finset F} {s j} {m : Member F w.τ} {u : Post F w.τ} (h : context w.plan m s = u.1) :
    (view w.plan m (give s (only S (some u)) j)).1 = plain s (only S (some u)) j := view_give (fun i u e => by
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact h.symm) j
theorem sig_only {S : Finset F} {s : Step} {u : Post F w.τ} (h1 : u.2.1.step = s)
    (h2 : ∀ i ∈ S, Sig σ i u.1 u.2.1) (i u') (e : only S (some u) i = some u') : u'.2.1.step = s ∧ Sig σ i u'.1
        u'.2.1 := by
  obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact ⟨h1, h2 i hi⟩
theorem sig_on {s} {p : F → Post F w.τ} (h1 : ∀ i, (p i).2.1.step = s) (h2 : ∀ i ∈ w.act n, Sig σ i (p i).1 (p i).2.1)
    (i u) (e : on n p i = some u) : u.2.1.step = s ∧ Sig σ i u.1 u.2.1 := by
  obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact ⟨h1 i, h2 i hi⟩
theorem goes_only (hl : w.Live) {S : Finset F} (hS : S ⊆ w.act n) (hT : w.base.T ≤ #S) {y j m}
    (h : Has z n y .decide j m) :
    Turns z j m .decide (only S (some (pDecide z n (some y) j))) (pDigits z n y j) (Has z n y .digits j) :=
  .intro (round_digits (view_only (by exact congrArg Ctx.name h.name)) h.last (by
      rw [votes, filter_false_of_mem fun i _ ⟨a, e⟩ => by simp [plain, only, pDecide, lone] at e]
      exact not_le.2 hl.sizes.2.1) (h.values (by decide)) (h.squares le_rfl)
      (by rw [h.counted (by decide)]; exact hT.trans (votes_only (h.act ▸ hS) _ _ _)))
    (Prod.ext (congrArg (fun c => Ctx.go (τ := w.τ) (c, y)) (h.counted (by decide))) rfl)
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values
        (by decide),
      fun _ => rfl, nofun, by simp [Step.rank], nofun⟩
end Seed.Phase.Game
