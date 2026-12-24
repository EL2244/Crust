import RimeCapped.Proof.End.Steps
/-! # The steps on one attempt, and the moves of the joint state -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)

theorem step_refine (j : ℕ) (e : Fin ρ.J) : step a img (.refine j e) (u, T) = (u.s.attempts j).elim (.pure (false, u, T)) fun v =>
    match v.base, v.stage with
    | some base, .drawn => (places a.2 (Row.low v.k + base) v.keys e).elim (.pure (false, u.stage j v .dropped u.b, T)) fun I =>
      (Box.answer false S a.2 (.refine j I) u.b).map fun r => (r.1.isSome, u.stage j v (r.1.elim .dropped (.kept e I)) r.2, T)
    | _, _ => .pure (false, u, T) := by
  rcases h : u.s.attempts j with _ | ⟨_ | base, keys, k, x, g⟩
  · exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
  · exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
  · cases g with
    | drawn =>
      rcases hI : places a.2 (Row.low k + base) keys e with _ | I
      · simp only [Option.elim_some, hI, Option.elim_none]
        exact step_pure a img u T (c := .refine j e) (r := (false, u.s.stage j _ .dropped)) (by simp only [Sim.answer, h, hI, Option.elim_none])
      · simp only [Option.elim_some, hI]
        exact step_box a img u T (c := .refine j e) (c' := .refine j I)
          (f := fun r => (r.isSome, u.s.stage j ⟨some base, keys, k, x, .drawn⟩ (r.elim .dropped (.kept e I))))
          (by simp only [Sim.answer, h, hI, Option.elim_some])
    | _ => exact step_pure a img u T (c := .refine j e) (r := (false, u.s)) (by simp only [Sim.answer, h])
/-- The challenge input of a kept attempt. -/
def input (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : Vec 6 ℤ) (aim : Core.Aim ρ) : Bytes :=
  aim.mu ++ w1Encode (highs A e I (k + aim.up) (steps I r + aim.fine))
theorem step_reveal (j : ℕ) (aim : Option (Core.Aim ρ)) : step a img (.reveal j aim) (u, T) =
    .pure ((u.s.attempts j).elim (none, u, T) fun v => match v.stage with
    | .drawn | .dropped => (some (v.k, none), u.stage j v .done u.b, T)
    | .kept e I r => (some (v.k, some (steps I r)), (aim.filter (·.mu.length = 64)).elim (u.stage j v .done u.b)
      (fun aim => u.aimed j v I aim.mu (input a.2 e I v.k r aim)), T)
    | _ => (none, u, T)) := by
  rw [step_pure a img u T rfl]
  rcases h : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
  · simp only [mark, aimedAt, h]; rfl
  · cases g with
    | kept e I r =>
      simp only [mark, aimedAt, h, Option.elim_some]
      cases aim.filter (·.mu.length = 64) <;> rfl
    | _ => simp only [mark, aimedAt, h]; rfl
theorem step_flag (j : ℕ) : step a img (.flag j) (u, T) = .pure ((u.s.attempts j).elim (false, u, T) fun v => match v.stage with
    | .aimed I y => if ∃ x ∈ v.coin, ρ.admits I x.2 then (true, u.flagged j v y, T) else (false, u.stage j v .done u.b, T)
    | _ => (false, u, T)) := by
  rw [step_pure a img u T rfl]
  rcases h : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
  · rfl
  · cases g with
    | aimed I y => simp only [Option.elim_some]; split_ifs <;> rfl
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

theorem box_refine_books {j : ℕ} {I : Places ρ.m} {b : Box.State S} {r} (h : r ∈ (Box.answer false S a.2 (.refine j I) b).support) :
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

/-- An attempt that may still be aimed. -/
def Fresh : Sim.Stage ρ → Prop | .drawn | .kept .. => True | _ => False
/-- What a step can do to the joint state and the table. -/
inductive Move (A : Mat) (c : Core.Call ρ) (u : Joint S) (T : Table) : Joint S × Table → Prop
  | idle (b : Box.State S) : b.books.att = u.b.books.att → Move A c u T ({ u with b := b }, T)
  | hash (y : Bytes) (T' : Table) : (T' = T ∨ ∃ o, T' = update T y (some o)) → Move A c u T (u.meet y, T')
  | deal (key) : Move A c u T ({ u with s := { u.s with key := key } }, T)
  | draw (ℓ base keys k x arm) : c = .draw ℓ base → Move A c u T (u.drawn ℓ base keys k x arm, T)
  | stage (j v g) (b : Box.State S) : u.s.attempts j = some v → b.books.att = u.b.books.att →
    (Fresh g → Fresh v.stage) → (∀ I y, g ≠ .aimed I y) → g ≠ .flagged → Move A c u T (u.stage j v g b, T)
  | aim (j v aim I mu w) : c = .reveal j aim → u.s.attempts j = some v → Fresh v.stage → mu.length = 64 →
    aimedAt A j aim u.s = some (mu ++ w1Encode w) → Move A c u T (u.aimed j v I mu (mu ++ w1Encode w), T)
  | flag (j v I y) : c = .flag j → u.s.attempts j = some v → v.stage = .aimed I y → (∃ x ∈ v.coin, ρ.admits I x.2) →
    Move A c u T (u.flagged j v y, T)

variable {a img u T}
theorem move_of_mem (hp : ∀ c, ρ.passes c → Peak ρ.P c) (hT : Loaded T) {c : Core.Call ρ} {r}
    (h : r ∈ (step a img c (u, T)).support) : Move a.2 c u T r.2 := by
  have idle : ∀ {c : Core.Call ρ} {z : c.Reply} {r}, r ∈ (PMF.pure (z, u, T)).support → Move a.2 c u T r.2 := fun h => by
    rw [(PMF.mem_support_pure_iff _ _).1 h]; exact .idle u.b rfl
  cases c with
  | hash y =>
    rw [step_hash] at h
    cases e : u.s.written y <;> rw [e] at h
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact .hash y _ (.inr ⟨_, mem_hro hx⟩)
    · rw [(PMF.mem_support_pure_iff _ _).1 h]; exact .hash y _ (.inl rfl)
  | deal rest =>
    rw [step_deal] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    split_ifs; exacts [.idle u.b rfl, .deal _]
  | books => rw [step_books] at h; exact idle h
  | slot =>
    rw [step_slot] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    exact .idle _ (by split_ifs <;> rfl)
  | close ℓ =>
    rw [step_close] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    exact .idle _ (by split_ifs <;> rfl)
  | draw ℓ base =>
    rw [step_draw a img u T hp hT] at h
    cases e : u.s.key <;> rw [e] at h
    · exact idle h
    · simp only [Option.elim_some] at h
      split_ifs at h
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
        obtain ⟨keys, -, x, -, k, -, rfl⟩ := h
        exact .draw _ _ _ _ _ _ rfl
      · exact idle h
  | refine j e =>
    rw [step_refine] at h
    rcases ev : u.s.attempts j with _ | v <;> rw [ev] at h
    · exact idle h
    · simp only [Option.elim_some] at h
      split at h
      · rename_i base _ hs
        cases eI : places a.2 (Row.low v.k + base) v.keys e <;> rw [eI] at h
        · rw [(PMF.mem_support_pure_iff _ _).1 h]
          exact .stage j v _ _ ev rfl (fun h => h.elim) (fun _ _ => nofun) nofun
        · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
          refine .stage j v _ _ ev (by rw [box_refine_books a hx]) (fun _ => by rw [hs]; trivial) (fun _ _ => ?_) ?_ <;>
            cases x.1 <;> nofun
      · exact idle h
  | reveal j aim =>
    rw [step_reveal] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    rcases ev : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
    · exact .idle u.b rfl
    · have done := Move.stage (A := a.2) (c := .reveal j aim) (T := T) j _ .done u.b ev rfl (fun h => h.elim) (fun _ _ => nofun) nofun
      cases g with
      | drawn => exact done
      | dropped => exact done
      | kept e I r =>
        simp only [Option.elim_some]
        rcases ea : aim.filter (·.mu.length = 64) with _ | aim' <;> erw [ea]
        · exact done
        · exact .aim j _ aim I aim'.mu _ rfl ev trivial (by simpa using (Option.mem_filter_iff.1 ea).2) (by simp only [aimedAt, ev, ea]; rfl)
      | _ => exact .idle u.b rfl
  | flag j =>
    rw [step_flag] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    rcases ev : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
    · exact .idle u.b rfl
    · cases g with
      | aimed I y =>
        simp only [Option.elim_some]
        split_ifs with f
        exacts [.flag j _ I y rfl ev rfl f, .stage j _ .done u.b ev rfl (fun h => h.elim) (fun _ _ => nofun) nofun]
      | _ => exact .idle u.b rfl
  | release j =>
    rw [step_release] at h
    rcases ev : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩ <;> rw [ev] at h
    · exact idle h
    · cases g with
      | flagged =>
        obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
        dsimp only
        split_ifs
        exacts [.stage j _ .done _ ev (box_release_att a hx) (fun h => h.elim) (fun _ _ => nofun) nofun, .idle _ (box_release_att a hx)]
      | _ => exact idle h
end RimeCapped.End
