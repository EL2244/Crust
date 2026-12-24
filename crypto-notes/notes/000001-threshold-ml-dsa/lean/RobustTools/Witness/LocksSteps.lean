import RobustTools.Proof.CommitsTools
import RobustTools.Proof.LocksReady
/-! The end of a batch, step by step, for fixed functions in place of both hashes. -/
noncomputable section
namespace RobustTools.Witness.Ending
open Finset Function Classical Common Tallying Proof Proof.Lock
open Committing (State)
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {Seed : Type} [Fintype Seed] [Nonempty Seed] {α : Type}

theorem fixed_serve {Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (Commit.fixed_seq g (k x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

theorem fixed_pure {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (a : α) : fixed g (pure a) = .pure a := rfl

/-- The honest steps of tallies on the table `w` and those of locks, under the functions `h` and `h'`. -/
def plain (w : G.Table) (h : G.commits.Hash → G.Dg) (h' : (G.locks Seed).Hash → G.Dg) :=
  beside (fun x s => fixed h (steps (fun x _ => .pure (real w x, ())) (fun _ _ _ _ _ => True) False x s))
    fun x s => fixed h' (Locking.steps (S := G.locks Seed) False x s)
abbrev Sides (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed] := (G.commits.State × Unit) × (G.locks Seed).State

theorem flip {σ : Type} (g : (x : G.commits.Act G.Own) → σ → PMF (x.Ans G.Blinds × σ)) (p : Both G Seed α) (s : σ) :
    lawWith g (latched p) s = (lawWith (lazyHash (G.locks Seed)) ((p.serve (inside g) s).serve (Locking.steps False) (.start _))
      fun _ => none).map (·.1.1) := ext_mean fun φ => by
  rw [mean_latched, mean_map, mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1, mean_lawWith_serve _ _ _ _ _ fun r => φ r.1, under_inside]

/-- Each result of the game is a result under some table and some fixed functions. -/
theorem mem_played {p : Both G Seed α} {r : α} (hr : r ∈ (G.played (latched p)).support) :
    ∃ w h h' u, (r, u) ∈ (lawWith (plain w h h') p ((.start _, ()), .start _)).support := by
  obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨T, -, hT⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hT
  clear hy hT
  let h (z : G.commits.Hash) : G.Dg := (y'.2 z).getD (Classical.arbitrary _)
  have hy := (SeedEngine.Proof.Chain.support_fixed _ T y' hy').2 h fun z a e => by simp [h, e]
  rw [fixed_serve, flip] at hy
  obtain ⟨z, hz, ez⟩ := (PMF.mem_support_map_iff ..).1 hy
  have := (SeedEngine.Proof.Chain.support_fixed _ _ z hz).2 (fun a => (z.2 a).getD (Classical.arbitrary _)) fun a v e => by simp [e]
  rw [fixed_serve, lawWith_serve] at this
  obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 this
  refine ⟨w, h, fun a => (z.2 a).getD (Classical.arbitrary _), x.2, ?_⟩
  rw [plain, ← under_inside, ← ez, ← e]
  exact hx

variable {w : G.Table} {h : G.commits.Hash → G.Dg} {h' : (G.locks Seed).Hash → G.Dg} {m : G.Memory} {u : Sides G Seed}
  {κ : G.Key} {j : H} {r : (G.Shown Seed × G.Memory) × Sides G Seed}

theorem mem_step {e : (x : G.Step Seed) → G.Memory → Both G Seed (G.Shown Seed × G.Memory)} {x k} {r : (α × G.Memory) × Sides G Seed}
    (hr : r ∈ (lawWith (plain w h h') ((Prog.ask x k).serve e m) u).support) :
    ∃ y ∈ (lawWith (plain w h h') (e x m) u).support, r ∈ (lawWith (plain w h h') ((k y.1.1).serve e y.1.2) y.2).support :=
  mem_lawWith_seq.1 hr

theorem on_hash {z} (hr : r ∈ (lawWith (plain w h h') (ending (.hash z) m) u).support) : r = ((.digest (h z), m), u) := by
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_left hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  rfl

theorem on_hash' {z} (hr : r ∈ (lawWith (plain w h h') (ending (.hash' z) m) u).support) : r = ((.digest (h' z), m), u) := by
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_right hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  rfl

theorem on_note {b} (hj : j ∉ G.corrupt) (new : u.2.noted b j = none) (hr : r ∈ (lawWith (plain w h h') (ending (.note b j) m) u).support) :
    ∃ y, r = ((.digest (h' (b, j, y)), { m with note := update m.note b (update (m.note b) j (some (h' (b, j, y)))) }), u.1,
      { u.2 with noted := update u.2.noted b (update (u.2.noted b) j (some (y, h' (b, j, y)))) }) := by
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_right hy
  simp only [Locking.steps, if_pos (And.intro hj new)] at hy
  obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  exact ⟨y, rfl⟩

theorem on_commit {a d notes} (en : Enters m j a notes) (op : u.1.1.Open κ j a)
    (hr : r ∈ (lawWith (plain w h h') (ending (.commit κ j a d notes) m) u).support) :
    ∃ z, r = ((.digest (h (.commit κ j (real w (.enter κ j a d)) z)), { m with
      sent := update m.sent a.blind (update (m.sent a.blind) j (some (κ, a, notes))), foul := m.foul ∨ m.Fouls κ j a notes }),
      (State.put { u.1.1 with tight := update u.1.1.tight κ True } κ j ⟨a, real w (.enter κ j a d), z, none, False, False, False⟩, ()), u.2) := by
  simp only [ending] at hr
  split_ifs at hr with c
  · obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨hy, rfl⟩ := mem_left hy
    simp only [steps, if_pos op] at hy
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨z, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    cases (PMF.mem_support_pure_iff ..).1 hy
    cases (PMF.mem_support_pure_iff ..).1 e
    exact ⟨z, rfl⟩
  · exact absurd en c

theorem live_eq {y} (e : m.sent y.1.blind j = some (κ, y)) (alive : ¬ m.dead y.1.blind j) (one : ∀ b y', m.sent b j = some (κ, y') → y' = y) :
    m.live κ j = some y := by
  cases k : m.live κ j with
  | none => rw [Memory.live, dif_pos ⟨y, e, alive⟩] at k; cases k
  | some y' => rw [one _ _ (live_some k).1]

theorem on_root {y x ρ} (lv : m.live κ j = some y) (e : u.1.1.seat κ j = some x) (new : x.root = none ∧ ¬ x.gone)
    (hr : r ∈ (lawWith (plain w h h') (ending (.root κ j ρ) m) u).support) : r = ((.reveal (x.m, x.salt), m),
      (u.1.1.put κ j { x with root := some ρ, full := u.1.1.Others κ x.frame.P j }, ()), u.2) := by
  simp only [ending, lv, reduceCtorEq, if_false] at hr
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_left hy
  simp only [steps, State.reveal, e, if_pos new] at hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  rfl

theorem on_list {y x ρ E s g} (lv : m.live κ j = some y) (e : u.1.1.seat κ j = some x) (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone)
    (fits : fixed h (Committing.fits κ x.frame ρ (update E j (x.m, x.salt))) = .pure True) (noted : u.2.noted y.1.blind j = some (s, g))
    (hr : r ∈ (lawWith (plain w h h') (ending (.list κ j E) m) u).support) : ∃ L, r = ((.locked s,
      { m with passed := fun κ' l => m.passed κ' l ∨ (κ' = κ ∧ l = j) }), (u.1.1.put κ j { x with listed := True }, ()), ⟨u.2.noted, L⟩) := by
  simp only [ending, lv] at hr
  obtain ⟨⟨a, t, v⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨hy, rfl⟩ := mem_left hy
  simp only [steps, State.test, e, root, if_pos new, map_eq_pure_bind, Commit.fixed_seq, fits, PMF.pure_bind, false_implies, and_self,
    fixed_pure] at hy
  rw [← root] at hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  rw [if_pos rfl] at hr
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_right hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  exact ⟨_, by rw [noted]; rfl⟩

theorem fixed_opens (b : G.Blind) {notes pre} (ls : List H) (ok : ∀ l ∈ ls, h' (b, l, pre l) = notes l) :
    fixed h' (Locking.opens (S := G.locks Seed) b notes pre ls) = .pure True := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    refine (Commit.fixed_seq h' (Locking.opens (S := G.locks Seed) b notes pre ls) _).trans ?_
    rw [ih fun k hk => ok k (by simp [hk]), PMF.pure_bind]
    simp [fixed_pure, ok l]

theorem on_ready {y pre} (lv : m.live κ j = some y) (p : m.passed κ j) (ok : ∀ l ∈ y.1.P, h' (y.1.blind, l, pre l) = y.2 l)
    (hr : r ∈ (lawWith (plain w h h') (ending (.ready κ j pre) m) u).support) :
    r = ((.ready, { m with ready := fun κ' l => m.ready κ' l ∨ (κ' = κ ∧ l = j) }), u) := by
  simp only [ending, lv, if_pos p] at hr
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_right hy
  simp only [Locking.steps, map_eq_pure_bind, Commit.fixed_seq, fixed_opens _ _ fun l hl => ok l (mem_toList.1 hl), PMF.pure_bind,
    fixed_pure] at hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  simp

theorem on_free {b} {β : Type} {g : G.Blinds → β} {r : β × Sides G Seed} (hr : r ∈ (lawWith (plain w h h') (g <$> tally (.free b)) u).support) :
    r = (g (w.2 b), ({ u.1.1 with freed := update u.1.1.freed b True }, ()), u.2) := by
  obtain ⟨⟨a, t, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hy, rfl⟩ := mem_left hy
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 e
  rfl

end RobustTools.Witness.Ending
