import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.Pads.Cells

/-! # A board of the plan, on the table with finer cells -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Lift
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p) {α β : Type}
attribute [-instance] instDecidableEqSum

/-- The table of the game: `H` and the further oracles. -/
abbrev Z₀ := Bytes ⊕ Table R
abbrev V₀ : Z₀ R → Type := Two (fun _ => Out) Table.Val
def ν₀ : (z : Z₀ R) → PMF (V₀ R z) | .inl _ => unif Out | .inr z => z.law
variable {R}
def up : (z : Z₀ R) → Run R (V₀ R z)
  | .inl x => call (R := V R) (.inl (.inl x))
  | .inr z => call (R := V R) (.inr z)
/-- Code of the game on the larger table. -/
def lift (q : Code R α) : Run R α := q.via up
theorem lift_pure (a : α) : lift (R := R) (pure a) = pure a := rfl
theorem lift_bind (q : Code R α) (f : α → Code R β) : lift (q >>= f) = lift q >>= fun a => lift (f a) := via_bind ..
theorem lift_map (f : α → β) (q : Code R α) : lift (f <$> q) = f <$> lift q := via_map ..
theorem lift_look (z : Table R) : lift (look z) = look z := rfl
theorem lift_sample (l : PMF α) : lift (R := R) (sample l) = sample l := rfl
theorem lift_ite (c : Prop) [Decidable c] (q q' : Code R α) : lift (if c then q else q') = if c then lift q else lift q' := by
  split_ifs <;> rfl
section Parts
variable (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
theorem lift_deposit (y : Lot) : lift (R := R) (deposit y) = deposit y := rfl
theorem lift_aid (c m ν κ) : lift (R := R) (aid panel C C' c m ν κ) = aid panel C C' c m ν κ := rfl
theorem lift_cover (c ξ j) (l : Label R) (m) : lift (cover c ξ j l m) = cover c ξ j l m := by cases l <;> rfl
theorem lift_hidden (κ : Name) : lift (First.hidden (R := R) κ) = Mid.hidden κ := rfl
theorem lift_fake (c lead m ν M j) (l : Label R) : lift (fake panel C C' c lead m ν M j l) = fake panel C C' c lead m ν M j l := by
  cases l <;> simp only [fake, lift_bind, lift_aid, lift_pure, lift_sample, lift_ite, lift_cover] <;> rfl
end Parts
theorem law_msg (l : Label R) :
    (match l with | .top .. | .stage .. | .open .. | .answer .. => unif _ : PMF l.Msg) = unif l.Msg := by
  cases l <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)

/-- The host of `run`. -/
def host (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Code R (Reply R x × Board R)
  | .inl z, B => (·, B) <$> call (R := V₀ R) (.inl z)
  | .inr x, B => h x B
theorem pr_run₀ (h : Host R) (D : Caller R Prop) :
    Pr (run h D) = (mean (lawWith (under (ro (ν₀ R)) (host h)) D (({}, {}, 0), fun _ => none)) fun r => ind r.1).toReal := by
  have e₀ : run h D = Prod.fst <$> aside Table.law (D.serve (host h) ({}, {}, 0)) :=
    congrArg (fun k : (x : Bytes ⊕ Post R) → Board R → Code R (Reply R x × Board R) =>
      Prod.fst <$> aside Table.law (D.serve k (({}, {}, 0) : Board R))) (funext fun x => funext fun B => by cases x <;> rfl)
  have e : run h D = aside Table.law (Prod.fst <$> D.serve (host h) ({}, {}, 0)) := by
    rw [e₀]; simp only [aside, serve_map, Functor.map_map]
  have n : (World.romWith (Table.law (R := R))).env = Env.random (ν₀ R) := congrArg Env.random (funext fun c => by cases c <;> rfl)
  refine ((congrArg Pr e).trans ((World.rom_pr _).symm.trans (Ladder.pr_aside _ _).symm)).trans ?_
  refine (congrArg (fun E : Env (Z₀ R) (V₀ R) => E.Pr (Prod.fst <$> D.serve (host h) ({}, {}, 0))) n).trans ?_
  rw [Env.pr_eq_mean]
  refine congrArg _ ((mean_pure _ _).trans ?_)
  show mean (lawWith (ro (ν₀ R)) (Prod.fst <$> D.serve (host h) ({}, {}, 0)) (fun _ => none : Tab (V₀ R))) (fun r => ind r.1) = _
  rw [mean_lawWith_map, mean_lawWith_serve]

/-- The larger table holds the smaller one. -/
def Holds (T : Tab (V₀ R)) (T' : Tab (V R)) : Prop := (∀ x, T' (.inl (.inl x)) = T (.inl x)) ∧ ∀ z, T' (.inr z) = T (.inr z)
theorem holds_up {T T'} (h : Holds T T') (z : Z₀ R) : ∃ (μ : PMF (V₀ R z)) (f : V₀ R z → Tab (V₀ R)) (g : V₀ R z → Tab (V R)),
    ro (ν₀ R) z T = μ.map (fun v => (v, f v)) ∧ lawWith (ro (ν R)) (up z) T' = μ.map (fun v => (v, g v)) ∧ ∀ v, Holds (f v) (g v) := by
  rcases z with x | z
  · refine ⟨_, _, fun v => update T' (.inl (.inl x)) (some v), Pads.ro_eq _ _ _, ?_, fun v => ⟨fun y => ?_, fun y => ?_⟩⟩
    · rw [up, lawWith_call, Pads.ro_eq, h.1]; rfl
    · by_cases e : y = x
      · subst e; simp
      · dsimp only; rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.1]
    · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simp), h.2]
  · refine ⟨_, _, fun v => update T' (.inr z) (some v), Pads.ro_eq _ _ _, ?_, fun v => ⟨fun y => ?_, fun y => ?_⟩⟩
    · rw [up, lawWith_call, Pads.ro_eq, h.2]; rfl
    · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simp), h.1]
    · by_cases e : y = z
      · subst e; simp
      · dsimp only; rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.2]
theorem sim_up : Sim Holds (ro (ν₀ R)) fun z T' => lawWith (ro (ν R)) (up z) T' := fun z _ _ h => by
  obtain ⟨μ, f, g, a, b, c⟩ := holds_up h z
  dsimp only; rw [a, b]; exact coupled_maps _ fun v _ => ⟨rfl, c v⟩
theorem sim_down : Sim (fun T' T => Holds T T') (fun z T' => lawWith (ro (ν R)) (up z) T') (ro (ν₀ R)) := fun z _ _ h => by
  obtain ⟨μ, f, g, a, b, c⟩ := holds_up h z
  dsimp only; rw [a, b]; exact coupled_maps _ fun v _ => ⟨rfl, c v⟩

/-- A board of the plan as a board on the larger table. -/
def liftSide (h : Host R) : Side R
  | .inl z, B => (·, B) <$> call (R := V R) (.inl (.inl z))
  | .inr x, B => lift (h x B)
theorem liftSide_eq (h : Host R) : liftSide h = fun x B => (host h x B).via up := funext fun x => funext fun _ => by cases x <;> rfl
/-- **The chance of a run, on the larger table.** -/
theorem pr_run (h : Host R) (D : Caller R Prop) : Pr (run h D) = (win (liftSide h) D).toReal := by
  rw [pr_run₀, win, liftSide_eq]
  refine congrArg _ (le_antisymm ?_ ?_)
  · have := sim_up.run (D.serve (host h) ({}, {}, 0)) (s := fun _ => none) (t := fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩
      (fun r => ind r.1.1) (fun r => ind r.1.1) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]
    rwa [← lawWith_via, via_serve, mean_lawWith_serve, mean_lawWith_serve, one_mul, add_zero] at this
  · have := sim_down.run (D.serve (host h) ({}, {}, 0)) (s := fun _ => none) (t := fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩
      (fun r => ind r.1.1) (fun r => ind r.1.1) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]
    rwa [← lawWith_via, via_serve, mean_lawWith_serve, mean_lawWith_serve, one_mul, add_zero] at this
/-- A board from a rule lifts to the side with the lifted rule. -/
theorem liftSide_board (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (f) :
    liftSide (board (R := R) panel C f) = side panel C fun x B => lift (f x B) := funext fun x => funext fun B => by
  rcases x with z | x
  · rfl
  · simp only [liftSide, board, side, lift_ite, lift_map, lift_pure]

end MoulinCores.Wire.First.Mid.Lift
