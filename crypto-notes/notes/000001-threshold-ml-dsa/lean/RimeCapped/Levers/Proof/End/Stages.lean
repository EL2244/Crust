import RimeCapped.Levers.Proof.End.Steps
/-! # The steps on one attempt, and the moves of the joint state -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro mem_hro Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)

theorem step_refine (j : ℕ) (e : Fin ρ.J) : step a img (.refine j e) (u, T) = (u.s.attempts j).elim (.pure (false, u, T)) fun v =>
    match v.base, v.stage with
    | some base, .drawn => (offer base.offsets (Row.low v.k + base.low) v.keys e).elim (.pure (false, u.stage j v .dropped u.b, T)) fun I =>
      (Box.answer false S a.2 (.refine j I.2) u.b).map fun r => (r.1.isSome, u.stage j v (r.1.elim .dropped (.kept I.1 I.2)) r.2, T)
    | _, _ => .pure (false, u, T) := by
  rcases h : u.s.attempts j with _ | ⟨_ | base, keys, k, x, g⟩
  · exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
  · exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
  · cases g with
    | drawn =>
      rcases hI : offer base.offsets (Row.low k + base.low) keys e with _ | I
      · simp only [Option.elim_some, hI, Option.elim_none]
        exact step_pure a img u T (c := .refine j e) (r := (false, u.s.stage j _ .dropped)) (by simp only [Sim.answer, h, hI, Option.elim_none])
      · simp only [Option.elim_some, hI]
        exact step_box a img u T (c := .refine j e) (c' := .refine j I.2)
          (f := fun r => (r.isSome, u.s.stage j ⟨some base, keys, k, x, .drawn⟩ (r.elim .dropped (.kept I.1 I.2))))
          (by simp only [Sim.answer, h, hI, Option.elim_some])
    | _ => exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
/-- Reply and state of a reveal that aims nothing, for the rank n. -/
def calm (j : ℕ) (aim : Option (Core.Aim ρ)) (n : Fin ρ.k) : Option (ρ.Index × Option ρ.Fine × Fin ρ.k) × Joint S :=
  (u.s.attempts j).elim (none, u) fun v => match v.stage with
    | .drawn | .dropped => (some (v.k, none, n), u.stage j v .done u.b)
    | .kept _ I r => (some (v.k, some (steps I r), n), if (aim.filter (·.mu.length = 64)).isSome then u.lose j v else u.stage j v .done u.b)
    | _ => (none, u)
theorem step_calm {j : ℕ} {aim : Option (Core.Aim ρ)} (h : aimedAt j aim u.s = none) :
    step a img (.reveal j aim) (u, T) = (unif (Fin ρ.k)).map fun n => ((calm u j aim n).1, (calm u j aim n).2, T) := ext_mean fun φ => by
  rw [mean_step, mean_map]
  simp only [mark, h, Option.elim_none, Sim.answer, calm]
  rcases e : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
  · exact (mean_lawWith_pure ..).trans (mean_const ..).symm
  cases g with
  | drawn => exact run_sample a T _ _ _ _ |>.trans (congrArg _ (funext fun n => mean_lawWith_pure ..))
  | dropped => exact run_sample a T _ _ _ _ |>.trans (congrArg _ (funext fun n => mean_lawWith_pure ..))
  | kept o I r =>
    refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun n => ?_))
    simp only [aimedAt, e] at h
    rcases ea : aim.filter (·.mu.length = 64) with _ | aim' <;> rw [ea] at h <;> erw [ea]
    · exact mean_lawWith_pure ..
    · have c : ∃ m, inputs o I k r aim' m ∈ u.s.met := by simpa [Option.filter] using h
      simp only [Option.elim_some]
      rw [if_pos (by exact c)]
      exact mean_lawWith_pure ..
  | _ => exact (mean_lawWith_pure ..).trans (mean_const ..).symm
/-- The attempt j is kept, and the reveal aims it at new inputs. -/
structure Aims (s : Sim.State ρ) (j : ℕ) (aim : Option (Core.Aim ρ)) (v : Sim.Attempt ρ) (o : Vec 6 Fq) (I : ρ.Places) (r : Vec 6 ℤ) (x : Core.Aim ρ) : Prop where
  found : s.attempts j = some v
  kept : v.stage = .kept o I r
  named : aim.filter (·.mu.length = 64) = some x
  new : ∀ m, inputs o I v.k r x m ∉ s.met
theorem aims_of {s : Sim.State ρ} {j aim y} (h : aimedAt j aim s = some y) : ∃ v o I r x, Aims s j aim v o I r x ∧ y = inputs o I v.k r x := by
  unfold aimedAt at h
  split at h
  · rename_i base keys k arm o I r e
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨_, o, I, r, x, ⟨e, rfl, hx, by simpa using h2⟩, rfl⟩
  · cases h
theorem Aims.at {s : Sim.State ρ} {j aim v o I r x} (h : Aims s j aim v o I r x) : aimedAt j aim s = some (inputs o I v.k r x) := by
  obtain ⟨base, keys, k, arm, g⟩ := v
  obtain rfl : g = _ := h.kept
  simp only [aimedAt, h.found, h.named, Option.map_some]
  exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa using h.new⟩
theorem Aims.len {s : Sim.State ρ} {j aim v o I r x} (h : Aims s j aim v o I r x) : x.mu.length = 64 := by
  simpa using (Option.filter_eq_some_iff.1 h.named).2
/-- All inputs of 48 bytes are in the table, its other inputs were met, and each written input was met and is that of an aimed attempt. -/
structure Sound (x : Joint S × Table) : Prop where
  loaded : Loaded x.2
  table : ∀ y, y.length ≠ 48 → (x.2 y).isSome → y ∈ x.1.s.met
  written : ∀ y, (x.1.s.written y).isSome → y ∈ x.1.s.met ∧ (x.1.owner y).isSome ∧ ∃ mu ∈ x.1.s.aimed, ∃ w, y = mu ++ w1Encode w
theorem len_input {mu : Bytes} (h : mu.length = 64) (w : Top) : (mu ++ w1Encode w).length ≠ 48 := by simp [h, length_w1Encode]
/-- What the aim gives for the rank n, the values os and the number i. -/
def aimOut (j : ℕ) (v : Sim.Attempt ρ) (o : Vec 6 Fq) (I : ρ.Places) (r : Vec 6 ℤ) (x : Core.Aim ρ) (n : Fin ρ.k) (os : Fin ρ.G → Out) (i : Fin ρ.g) :
    Option (ρ.Index × Option ρ.Fine × Fin ρ.k) × Joint S × Table :=
  let z := sow v.arm x I (position o I (v.k + x.up) (steps I r + x.fine)) (ball T ∘ os) i n
  (some (v.k, some (steps I r), z.1), u.aimed j v z.2.1 z.2.2 x.mu (inputs o I v.k r x), fill T (inputs o I v.k r x) os)
variable {u T} in
theorem step_aim (hp : Tidy ρ) (hs : Sound (u, T)) {j aim v o I r x} (h : Aims u.s j aim v o I r x) :
    step a img (.reveal j aim) (u, T) = (unif (Fin ρ.k)).bind fun n => (unif (Fin ρ.G → Out)).bind fun os =>
      (unif (Fin ρ.g)).map (aimOut u T j v o I r x n os) := ext_mean fun φ => by
  rw [mean_step, mean_bind]
  have e := h.at
  obtain ⟨base, keys, k, arm, g⟩ := v
  obtain rfl : g = _ := h.kept
  simp only [mark, e, Option.elim_some, Sim.answer, h.found]
  refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun n => ?_))
  erw [h.named]
  rw [Option.elim_some, if_neg (by simpa [inputs] using h.new), mean_bind]
  refine (run_challenges a T _ _ hp hs.loaded h.len I _ (fun m => Option.not_isSome_iff_eq_none.1 fun c =>
    h.new m (hs.table _ (len_input h.len _) c)) _).trans (congrArg _ (funext fun os => ?_))
  rw [mean_map]
  refine (run_sample a _ _ _ _ _).trans (congrArg _ (funext fun i => (mean_lawWith_pure ..).trans (congrArg φ ?_)))
  simp only [aimOut, sow, Joint.aimed]
  rcases Sim.plant arm (ball T ∘ os) i with _ | p <;> rfl
theorem step_flag (j : ℕ) : step a img (.flag j) (u, T) = .pure ((u.s.attempts j).elim (false, u, T) fun v => match v.stage with
    | .aimed I y c b => if b ∧ ρ.admits I c then (true, u.flagged j v y, T) else (false, u.stage j v .done u.b, T)
    | _ => (false, u, T)) := by
  rw [step_pure a img u T rfl]
  rcases h : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
  · rfl
  · cases g with
    | aimed I y c b => simp only [Option.elim_some]; split_ifs <;> rfl
    | _ => rfl
theorem step_release (j : ℕ) : step a img (.release j) (u, T) = (u.s.attempts j).elim (.pure (none, u, T)) fun v => match v.stage with
    | .flagged => (Box.answer false S a.2 (.release j) u.b).map fun r =>
      (r.1.map (·.1), if r.1.isSome then u.stage j v .done r.2 else { u with b := r.2 }, T)
    | _ => .pure (none, u, T) := by
  rcases h : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
  · exact step_pure a img u T (c := .release j) (r := (none, u.s)) (by simp only [Sim.answer, h])
  · cases g with
    | flagged =>
      rw [step_box a img u T (c := .release j) (c' := .release j)
        (f := fun z => (z.map (·.1), if z.isSome then u.s.stage j ⟨base, keys, k, x, .flagged⟩ .done else u.s))
        (by simp only [Sim.answer, h])]
      simp only [Option.elim_some]
      congr 1; funext r; split_ifs <;> rfl
    | _ => exact step_pure a img u T (c := .release j) (r := (none, u.s)) (by simp only [Sim.answer, h])

theorem box_refine_books {j : ℕ} {I : ρ.Places} {b : Box.State S} {r} (h : r ∈ (Box.answer false S a.2 (.refine j I) b).support) :
    r.2.books = b.books := by
  simp only [Box.answer] at h
  split at h
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 h]
theorem box_release_att {j : ℕ} {b : Box.State S} {r} (h : r ∈ (Box.answer false S a.2 (.release j) b).support) :
    r.2.books.att = b.books.att := by
  simp only [Box.answer] at h
  split at h
  · split at h
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 h]
  · rw [(PMF.mem_support_pure_iff _ _).1 h]

end RimeCapped.Levers.End
