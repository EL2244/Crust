import Seed.Statement.PhaseReal
import Seed.Proof.PhaseMono
import Seed.Proof.PhaseNoted

/-! # Rounds of the keys phase over any host: what is noted, and how far a member has come -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells
open Classical Finset _root_.Seed _root_.Seed.Phase
variable {F : Type} [Field F] {τ : Types}

/-- The state without what no answer reads. -/
def bareS (σ : Scene F τ) : Scene F τ :=
  { σ with late := false, jammed := false, board := fun _ _ => none, final := fun _ => none, fixed := [] }
theorem corrupt_bare (g : Host F τ) (σ : Scene F τ) (j : F) :
    bareS (g.step σ (.corrupt j)) = bareS (g.step (bareS σ) (.corrupt j)) := by
  simp only [Host.step, apply_ite bareS]
  rfl
theorem corrupt_keeps (g : Host F τ) (σ : Scene F τ) (j : F) : (g.step σ (.corrupt j)).mem = σ.mem ∧
    (g.step σ (.corrupt j)).log = σ.log ∧ σ.exposed ⊆ (g.step σ (.corrupt j)).exposed ∧
    (σ.exposed ⊆ σ.corrupt → (g.step σ (.corrupt j)).exposed ⊆ (g.step σ (.corrupt j)).corrupt) := by
  simp only [Host.step]
  split_ifs
  · exact ⟨rfl, rfl, Subset.rfl, fun h => h.trans (subset_insert ..)⟩
  · exact ⟨rfl, rfl, subset_insert .., insert_subset_insert _⟩
  · exact ⟨rfl, rfl, Subset.rfl, id⟩
theorem round_state (g : Host F τ) (σ : Scene F τ) {j : F} {x m o} (h : g.out σ j x = some (m, o)) :
    (g.step σ (.round j x)).mem = Function.update σ.mem j m ∧
    (g.step σ (.round j x)).log = (o.map fun y => (j, y.1, y.2.1)).toList ++ σ.log ∧
    (g.step σ (.round j x)).corrupt = σ.corrupt := by
  simp only [Host.step, h]
  exact ⟨trivial, trivial, trivial⟩

variable {q : Plan F τ} {H : Tables F τ} {e : Env F τ} {m n : Member F τ} {x : Inbox F τ}
/-- From m to n the notes grow by first posts of the delivery x. -/
structure Grows (q : Plan F τ) (x : Inbox F τ) (m n : Member F τ) : Prop where
  batch : n.batch = m.batch
  out : n.out = m.out
  old : ∀ s i v, m.seen s i = some v → n.seen s i = some v
  new : ∀ s i v, n.seen s i = some v → m.seen s i = some v ∨
    (m.seen s i = none ∧ s.noted ∧ i ∈ active q m ∧ ∃ a, x.1 s i = some (v.1, a) ∧ v.2 = a.1)
theorem Grows.same (h1 : n.batch = m.batch) (h2 : n.out = m.out) (h3 : n.seen = m.seen) : Grows q x m n :=
  ⟨h1, h2, fun _ _ _ h => h3 ▸ h, fun _ _ _ h => .inl (h3 ▸ h)⟩
theorem Grows.trans {u : Member F τ} (a : Grows q x m n) (b : Grows q x n u) : Grows q x m u := by
  refine ⟨b.batch.trans a.batch, b.out.trans a.out, fun s i v h => b.old s i v (a.old s i v h), fun s i v h => ?_⟩
  rcases b.new s i v h with k | ⟨k1, k2, k3, k4⟩
  · exact a.new s i v k
  · refine .inr ⟨?_, k2, by rwa [active, a.out] at k3, k4⟩
    rcases w : m.seen s i with _ | v'
    · rfl
    · rw [a.old s i v' w] at k1; cases k1
theorem grows_note (c) {s : Step} (hs : s.noted) : Grows q x m (note q m x c s) := by
  refine ⟨rfl, rfl, fun _ _ _ => note_keeps, fun t i v h => (note_seen h).imp_right ?_⟩
  rintro ⟨rfl, a, b, u, c1, rfl⟩
  obtain ⟨w, c2, rfl⟩ := Option.map_eq_some_iff.1 c1
  obtain ⟨c3, c4⟩ := Option.filter_eq_some_iff.1 c2
  exact ⟨a, hs, b, w.2, by rw [c3, ← of_decide_eq_true c4], rfl⟩
theorem grows_late (c) {s : Step} (hs : s.noted) : Grows q x m (late q m x c s) := by
  unfold late
  split_ifs
  · exact grows_note c hs
  · exact .same rfl rfl rfl
theorem grows_noted : Grows q x m (noted q m x) := by
  unfold noted
  split
  · split_ifs with c
    · exact grows_note _ c
    · exact .same rfl rfl rfl
  · exact .same rfl rfl rfl
theorem grows_catchUp : Grows q x m (catchUp q m x) := by
  unfold catchUp
  dsimp only
  have a : Grows q x m (note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide) :=
    (grows_late _ rfl).trans (grows_note _ rfl)
  split_ifs
  · exact a
  · generalize note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide = u at a ⊢
    generalize hn : ({ u with joins := _ } : Member F τ) = n
    replace a : Grows q x m n := a.trans (.same (by rw [← hn]) (by rw [← hn]) (by rw [← hn]))
    have b := (a.trans (grows_late (.run (runOf q n)) (s := .deal) rfl)).trans (grows_late (.run (runOf q n)) (s := .state) rfl)
    generalize late q (late q n x (.run (runOf q n)) .deal) x (.run (runOf q n)) .state = v at b ⊢
    exact (b.trans (grows_late _ rfl)).trans (grows_note _ rfl)

/-- A round either turns to the next batch, or the notes grow and the member does not fall back; a post is that of a
later step, under the context of the new state. -/
theorem round_grows {m' o} (hr : Ranks m) (h : round q H e m x = some (m', o)) :
    (m'.last = none ∧ o = none ∧ m'.batch.val = m.batch.val + 1 ∧ m'.seen = fun _ _ => none) ∨
    (m'.last ≠ none ∧ Grows q x m m' ∧ m.rank ≤ m'.rank ∧ ∀ y ∈ o, m.rank < m'.rank ∧
      ∃ s, m'.last = some s ∧ y.1 = context q m' s ∧ y.2.1.step = s ∧ (∀ t u, y.2.1 ≠ .malformed t u) ∧
        ∀ u, y.2.1 = .spread u → u = fun l => q.slice (y.2.2.2 l)) := by
  have nr : (noted q m x).last = m.last := by rw [noted_amends x]
  rcases round_cases h with ⟨l, rfl, rfl, -⟩ | ⟨rfl, w⟩ | ⟨n, s, b, ps, sl, mv, rfl, rfl⟩
  · refine .inl ⟨rfl, rfl, ?_, rfl⟩
    have := (hr.act (by rw [Member.rank, l]; decide)).1
    exact Fin.val_add_one_of_lt (Fin.lt_def.2 (by rw [Fin.val_last]; omega))
  · refine .inr ?_
    rcases w with ⟨l, -, rfl⟩ | ⟨t, l, -, rfl | ⟨s, -, -, rfl⟩⟩
    · obtain ⟨J, sn, tw, k, -⟩ := split_catchUp q m x
      have el : (catchUp q m x).last = m.last := by rw [k]
      exact ⟨by rw [el, l]; nofun, grows_catchUp, by rw [Member.rank, Member.rank, el], nofun⟩
    · exact ⟨by rw [nr, l]; nofun, grows_noted, by rw [Member.rank, Member.rank, nr], nofun⟩
    · exact ⟨by show (noted q m x).last ≠ none; rw [nr, l]; nofun, grows_noted.trans (.same rfl rfl rfl),
        by show _ ≤ (noted q m x).rank; rw [Member.rank, Member.rank, nr], nofun⟩
  · obtain ⟨b1, b2, b3, b4, -⟩ := mv.basic
    have r : m.rank < s.rank := by rwa [Member.rank, nr] at b4
    refine .inr ⟨nofun, grows_noted.trans (.same b1 b2 mv.seen.1), r.le, ?_⟩
    rintro _ ⟨⟩
    refine ⟨r, s, rfl, by cases s <;> rfl, b3, ?_, ?_⟩
    · cases mv <;> nofun
    · intro u k
      cases mv <;> cases k
      rfl
theorem joined_first {m' o} (h : round q H e m x = some (m', o)) (hl : m.last = none) (_ : m'.last ≠ none) :
    e.me ∈ active q m := by
  simp only [_root_.Seed.Phase.round, hl, join] at h
  exact (Option.ite_none_right_eq_some.1 h).1.2.2
/-- A party that shows no seed gets slices of zeros in a replay. -/
theorem trueSlices_none {sd : F → Option τ.Bs} {l r : F} (h : sd l = none) {z}
    (e : trueSlices q H m sd l r = some z) : z = 0 := by
  have sh : trueShare q H m sd l = fun _ => none := funext fun i => by
    unfold trueShare; rw [h]; cases sd i <;> rfl
  rw [trueSlices, sh, slices] at e
  obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 e).2
  refine funext fun c => sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  unfold maskedOf valuesOf extract
  cases q.square (k, c) <;> simp
theorem trueSlices_active {sd : F → Option τ.Bs} {l r : F} {z} (e : trueSlices q H m sd l r = some z) :
    r ∈ active q m := (Option.ite_none_right_eq_some.1 e).1
theorem seedsIn_active {v l} (h : l ∉ active q m) : seedsIn q m v l = none := if_neg h

end Refine.Seed.BatchTop.Proof.Cells
