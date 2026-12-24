import ExactSeeds.Robust.Proof.ProgressActsDefs
/-! Progress: the act of sending and the test of a list, on one table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open RobustTools (Committing)

theorem path_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {T : Tab R} {T' : Tab R'} {f : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x y, Path T' (f x) y ↔ T x = some y) {p : Prog Q R α} {a : α} : Path T' (p.via f) a ↔ Path T p a := by
  induction p with
  | ret a => exact Iff.rfl
  | draw l k ih => exact exists_congr ih
  | ask x k ih => exact (path_bind (p := f x)).trans (exists_congr fun y => and_congr (h x y) (ih y))
theorem leaves_path {H : Type} [Fintype H] {S : Committing H} {T : Tab fun _ : S.Hash => S.Dg} {κ E} {l : List H} {d}
    (h : Path T (Committing.leaves κ E l) d) : ∀ i, d i = if i ∈ l then T (.commit κ i (E i).1 (E i).2) else none := by
  induction l generalizing d with
  | nil => intro i; cases path_pure.1 h; simp
  | cons a l ih =>
    obtain ⟨c, hc, h⟩ := path_bind.1 h
    obtain ⟨d', hd, h⟩ := path_bind.1 h
    cases path_pure.1 h
    intro i
    by_cases q : i = a
    · subst q
      simp [path_call.1 hc]
    · simp [q, ih hd i]

variable {Y : Scene} {m m' : Y.X.Mem} {st st' : Y.X.St} {tl tl' : Y.G.tallies.State} {u v : Y.G.Sight} {e : Y.G.Msg}
  {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ} {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
  {o : List (List Name)}
/-- The part of a party in a state of the parties. -/
abbrev ownOf (m : Y.X.Mem) (st : Y.X.St) (tl : Y.G.tallies.State) (o : List (List Name)) (j : Y.G.H) : Own Y :=
  ⟨(m.tasks · j), m.ended j, m.trail j, st.party j, (tl.seat · j), o⟩
abbrev side (Y : Scene) := holders Y.X Y.μ
theorem path_code {α : Type} {p : Y.G.tallies.Code α} {a : α} :
    Path Y.T (p.via fun z => call (R := Hash.Ans) (Hash.tally z)) a ↔ Path (R := fun _ => Y.G.Dg) (fun z => Y.T (.tally z)) p a :=
  path_via fun _ _ => path_call
theorem seat_put {g s} : (fun g' => (tl.put g j s).seat g' j) = update (fun g' => tl.seat g' j) g (some s) := by
  funext g'
  by_cases q : g' = g
  · subst q; simp [Committing.State.put]
  · simp [Committing.State.put, q]
theorem tasks_put {au x} : (fun au' => (m.put au j n x).tasks au' j) = update (fun au' => m.tasks au' j) au ((m.tasks au j).set n x) := by
  funext au'
  by_cases q : au' = au
  · subst q; simp [Mem.put]
  · simp [Mem.put, q]
theorem silent (q : u.Reveals Y.X.t) (h : Y.G.Store) : u.message Y.X.A Y.X.t j h = 0 := by
  funext c e
  refine if_neg fun s => ?_
  have no := (reveals_silent q).2
  cases e
  case level => exact let ⟨a, s⟩ := s; no a _ s
  case opened => exact let ⟨a, s⟩ := s; no a _ s
  case bare =>
    obtain ⟨y, hy⟩ := s
    simp only [Sight.places] at hy
    split_ifs at hy
    exacts [no _ _ (mem_filter.1 hy).2.1, by simp at hy]
  all_goals
    obtain ⟨y, hy⟩ := s
    exact no _ _ (mem_filter.1 (mem_filter.1 hy).1).2.1

theorem speaks_path {last ρ} (may : MaySpeak u j (ownOf m st tl o j))
    (h : Path Y.T (speaks Y.X.pk (side Y) m j n u last ρ (st, tl)) (z, m', st', tl')) :
    st' = st ∧ Speaks n u ρ z j (ownOf m st tl o j) (ownOf m' st' tl' o j) := by
  obtain ⟨⟨k, x⟩, hk, h⟩ := path_bind.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (path_pure.1 hk)
  dsimp only at h
  by_cases q : u.Reveals Y.X.t
  · rw [if_pos q] at h
    obtain ⟨s, hs, hr, hg⟩ := may.1 q
    have e : (side Y).reveals j u.prev ρ (st, tl) =
        pure (some (s.m, s.salt), st, tl.put u.prev j { s with root := some ρ, full := tl.Others u.prev s.frame.P j }) := by
      change pure ((tl.reveal u.prev j ρ).1, st, (tl.reveal u.prev j ρ).2) = _
      simp only [Committing.State.reveal, show tl.seat u.prev j = some s from hs, if_pos (And.intro hr hg)]
    rw [e, pure_bind] at h
    cases path_pure.1 h
    refine ⟨rfl, by simpa only [and_true] using tasks_put, rfl, rfl, rfl, fun _ => ⟨s, _, hs, rfl, ?_, seat_put⟩, fun n => (n q).elim⟩
    simp only [update_self, silent q]
  · rw [if_neg q] at h
    obtain ⟨⟨d, x⟩, hd, h⟩ := path_bind.1 h
    cases path_pure.1 h
    rcases c : u.check Y.X.t with _ | x₀
    · rw [c] at hd
      cases path_pure.1 hd
      exact ⟨rfl, by simpa only [ne_eq, not_true, false_imp_iff, and_true] using tasks_put, rfl, rfl, rfl, fun n => (q n).elim,
        fun _ => ⟨_, _, rfl, update_self .., fun _ => rfl, fun _ e => by rw [c] at e; cases e⟩⟩
    · rw [c] at hd
      obtain ⟨a, b, c', uses⟩ := may.2 x₀ c
      have op : tl.Open u.g j (u.frame x₀) := ⟨by simpa only [mem_sdiff, Sight.frame] using b, a, c', mem_filter.2 ⟨mem_univ _, uses⟩⟩
      obtain ⟨p, hp, e⟩ := path_map.1 ((congrArg (Path Y.T · _) (if_pos op)).mp hd)
      obtain ⟨salt, -, hp⟩ := path_bind.1 (path_code.1 hp)
      obtain ⟨g, hg, hp⟩ := path_bind.1 hp
      cases path_pure.1 hp
      cases e
      refine ⟨rfl, by simpa only [ne_eq, reduceCtorEq, not_false_eq_true, imp_self, and_true] using tasks_put, rfl, rfl, rfl,
        fun n => (q n).elim, fun _ => ⟨_, _, rfl, update_self .., fun e => ?_, fun _ e => ?_⟩⟩
      · rw [c] at e; cases e
      · rw [c] at e; cases e
        exact ⟨_, salt, seat_put, nofun, path_call.1 hg⟩

/-- The test of a list marks the seat, and passes exactly if the list gives the root and sums to zero. -/
theorem test_path {s ok} (wt : Waits u j (ownOf m st tl o j) E s)
    (h : Path Y.T ((side Y).passes j u.prev E (st, tl)) (ok, st', tl')) : st' = st ∧ (∀ g, tl'.seat g j = none ↔ tl.seat g j = none) ∧
    (ok = some True ↔ Y.T (.tally (.root u.prev fun l => if l ∈ s.frame.P then Y.T (.tally (.commit u.prev l (E l).1 (E l).2)) else none)) =
      s.root ∧ ∀ c ∈ s.frame.rings, ∑ l ∈ s.frame.P, (E l).1 c = 0) := by
  obtain ⟨hs, hr, hl, hg, he⟩ := wt
  obtain ⟨ρ, hr⟩ := Option.ne_none_iff_exists'.1 hr
  obtain ⟨p, hp, e⟩ := path_map.1 h
  replace hp := path_code.1 hp
  simp only [Committing.State.test, show tl.seat u.prev j = some s from hs, hr, if_pos (And.intro hl hg), he, update_eq_self] at hp
  obtain ⟨b, hb, rfl⟩ := path_map.1 hp
  obtain ⟨d, hd, hb⟩ := path_bind.1 hb
  obtain ⟨ρ', h', hb⟩ := path_bind.1 hb
  cases path_pure.1 hb
  cases e
  obtain rfl : d = fun l => if l ∈ s.frame.P then Y.T (.tally (.commit u.prev l (E l).1 (E l).2)) else none :=
    funext fun l => by simpa only [mem_toList] using leaves_path hd l
  refine ⟨rfl, fun g => ?_, ?_⟩
  · rw [congrFun seat_put g]
    by_cases q : g = u.prev
    · subst q; simp [show tl.seat u.prev j = some s from hs]
    · simp [q]
  · rw [show Y.T _ = some ρ' from path_call.1 h', hr]
    simp
end ExactSeeds.Robust.Proof.Progress
