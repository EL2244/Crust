import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Locks.Moves

/-! # On cells, with tests on keys: the locks are set late, and a test is true on open keys alone -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open MoulinCores (Blur coupled_maps)
open MoulinCores.Wire.Locks (Reads blur_test lazy_congr)
open scoped ENNReal
namespace Moving
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) {ε : ℝ}

/-- The board between, with tests. -/
def early' (touch : Bool) : (x : Post' X) → Board X.R × St X.R → ICode X.R (x.Reply × Board X.R × St X.R)
  | .inl x, s => early C C' touch x s
  | .inr y, s => sample ((lawWith (ro (Cell.law X.R)) (probeCells C' y s.2.1) s.2.2).map fun r => (r.1.1 ∧ True, s.1, r.1.2, r.2))
abbrev earlyHost' (touch : Bool) := under (ro (innerLaw (R := X.R))) (early' (X := X) C C' touch)
theorem early_probe (touch : Bool) (y : Probe X) (s : Board X.R × St X.R) (I : View p → Option (Inner X.R)) :
    earlyHost' C C' touch (.inr y) (s, I) =
      (lawWith (ro (Cell.law X.R)) (probeCells C' y s.2.1) s.2.2).map fun r => (r.1.1 ∧ True, (s.1, r.1.2, r.2), I) := by
  rw [earlyHost', under, early', lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
theorem blur_early' (x : Post' X) (s : Board X.R × St X.R) : Blur innerLaw (early' C C' true x s) (early' C C' false x s) := by
  cases x with
  | inl x => exact blur_early C C' x s
  | inr y => exact .refl _

variable {C C'}
/-- A test reads keys alone. -/
theorem reads_probe (y : Probe X) (S : Side X.R) : Reads Cell.Plain (probeCells C' y S) := by
  unfold probeCells
  split_ifs
  · trivial
  split
  · trivial
  · exact (reads_every _).map _
/-- Each key of a test that has the right shape has a guess. -/
theorem keys_guessed {y : Probe X} (s : y.Shaped) {c : Locks.Key p} (hc : c ∈ y.keys) : ∃ g ∈ y.guesses, g.1 = c := by
  obtain ⟨v, i, j, k⟩ := y
  rcases k with k | ⟨_ | _, k⟩
  · exact (guesses_keys s c).2 hc
  · exact ⟨_, List.mem_singleton_self _, Eq.symm hc⟩
  · exact ⟨_, List.mem_singleton_self _, Eq.symm hc⟩
/-- A test opens no key, and it is true on open keys alone. -/
theorem leaves_probe (y : Probe X) (S : Side X.R) :
    Leaves (fun r => r.2.opened = S.opened ∧ (r.1 → ∀ c ∈ y.keys, c ∈ S.opened)) (probeCells C' y S) := by
  unfold probeCells
  split_ifs with a
  · exact ⟨rfl, False.elim⟩
  split
  · exact ⟨rfl, False.elim⟩
  · rename_i f
    refine leaves_any _ fun _ => ⟨rfl, fun _ c hc => ?_⟩
    obtain ⟨g, hg, rfl⟩ := keys_guessed (not_not.1 (not_or.1 a).2) hc
    simpa using List.find?_eq_none.1 f g hg

theorem pad_early' (F : Fine (R := X.R) C C' ε) :
    MoulinCores.Sim (Paired C C') (cellHost C' always (padO C C')) (earlyHost' (X := X) C C' true) := by
  rintro (x | y) s t h
  · rw [cellHost_post]; exact pad_early F x s t h
  obtain ⟨B, S, K⟩ := s; obtain ⟨⟨B', _, K'⟩, I⟩ := t; obtain ⟨rfl, h⟩ := h
  rw [cellHost_probe, early_probe]
  refine Coupled.map ((reads_agree (reads_probe y S) h.plain).mono (fun r r' ⟨e, pl, off, m, m'⟩ => ⟨by rw [e], congrArg (·.2) e, ?_⟩) le_rfl le_rfl)
  have o := (lawWith_leaves (leaves_probe y S) _ r m).1
  exact o ▸ h.grow pl (grows _ _ r m) (grows _ _ r' m') fun y => .inl (off _ id)
theorem early_lock' : MoulinCores.Sim (fun (s : (Board X.R × St X.R) × (View p → Option (Inner X.R))) t =>
    s.1 = t ∧ (∃ U, Inv C t.1 U) ∧ InnerDrawn C t.1 s.2) (earlyHost' C C' false) (cellHost C' always (lockO C C')) := by
  rintro (x | y) s t h
  · rw [cellHost_post]; exact early_lock x s t h
  obtain ⟨_, I⟩ := s; obtain ⟨rfl, h⟩ := h
  rw [cellHost_probe, early_probe]
  exact coupled_maps _ fun _ _ => ⟨rfl, rfl, h⟩

/-- For each test at the end that reads the result, the log and the cells that are no spots. -/
theorem moves_test' (F : Fine (R := X.R) C C' ε) (D : Env' X) (test : Prop → St X.R → PMF Prop)
    (ht : ∀ a S K K', (∀ c : Cell p, c.Plain → K c = K' c) → test a (S, K) = test a (S, K')) :
    mean (lawWith (cellHost C' always (padO C C')) D ({}, {}, fun _ => none)) (fun r => test r.1 r.2.2 True) ≤
      mean (lawWith (cellHost C' always (lockO C C')) D ({}, {}, fun _ => none)) fun r => test r.1 r.2.2 True := by
  have s₁ := (pad_early' F).run D (s := ({}, {}, fun _ => none)) (t := (({}, {}, fun _ => none), fun _ => none)) ⟨rfl, start_rel⟩
    (fun r => test r.1 r.2.2 True) (fun r => test r.1 r.2.1.2 True) (fun _ => PMF.coe_le_one _ _) fun r r' e => by
      obtain ⟨a, B, S, K⟩ := r; obtain ⟨_, ⟨B', _, K'⟩, I⟩ := r'; obtain ⟨rfl, rfl, h⟩ := e
      exact (congrArg (· True) (ht a S K K' h.plain)).le
  have s₂ := blur_test (ν := innerLaw) (blur_early' C C') D ({}, {}, fun _ => none) (fun _ => none) fun r => sample (test r.1 r.2.2)
  have e (μ : PMF Prop) (T) : lazy (innerLaw (R := X.R)) (sample μ : ICode X.R Prop) T = μ := PMF.bind_pure _
  have s₃ := (early_lock' (C := C) (C' := C')).run D (s := (({}, {}, fun _ => none), fun _ => none)) (t := ({}, {}, fun _ => none))
    ⟨rfl, ⟨_, .start⟩, fun _ n => absurd rfl n⟩ (fun r => test r.1 r.2.1.2 True) (fun r => test r.1 r.2.2 True) (fun _ => PMF.coe_le_one _ _)
    fun r r' e => by rw [e.1, e.2.1]
  simp only [e, one_mul, add_zero] at s₁ s₂ s₃
  exact s₁.trans (s₂.le.trans s₃)

/-- Each point in the support of the left side has a partner. -/
theorem partner {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {a : α} (ha : a ∈ μ.support) :
    ∃ b, Rel a b := by
  by_contra n
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x b r => (ind_neg fun e : x = a => n ⟨b, e ▸ r⟩).le
  rw [mean_ind_eq, mean_const, mul_zero, add_zero] at this
  exact ha (le_zero_iff.1 this)
end Moving
open Moving

theorem moves' : Moves' := fun p X C C' ε D F => by
  have w := moves_test' F D (fun a _ => .pure a) fun _ _ _ _ _ => rfl
  have e (a : Prop) : PMF.pure a True = ind a := by rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at w
  rw [win_cells, win_cells, lose_cells, lose_cells]
  exact ⟨w, moves_test' F D (fun _ t => lazy (Cell.law X.R) (anyTrue t.1.log) t.2) fun _ S _ _ h => lazy_congr (reads_any _) h⟩

theorem shuts : Shuts := fun p X C C' ε D F => by
  refine lawWith_congr (Inv := fun s => ∃ t, Paired C C' s t) ?_ (fun x s ⟨t, h⟩ r hr => ?_) D
    ⟨(({}, {}, fun _ => none), fun _ => none), rfl, start_rel⟩
  · rintro (x | y) s ⟨t, -, h⟩
    · rw [cellHost_post, cellHost_post]
    rw [cellHost_probe, cellHost_probe]
    refine ext_mean fun φ => ?_
    rw [mean_map, mean_map]
    refine mean_congr _ fun r hr => congrArg (fun a : Prop => φ (a, s.1, r.1.2, r.2)) (propext (and_congr_right fun a => ?_))
    exact iff_of_true trivial fun c hc => (h.inv.opened c).1 ((lawWith_leaves (leaves_probe y s.2.1) _ r hr).2 a c hc)
  · obtain ⟨r', -, e⟩ := partner (pad_early' F x s t h) hr
    exact ⟨_, e⟩

end RobustTables.Boards
