import RimeCapped.Levers.Proof.End.Stages
/-! # The moves of the joint state -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some mem_hro Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)

/-- An attempt that may still be aimed. -/
def Fresh : Sim.Stage ρ → Prop | .drawn | .kept .. => True | _ => False
/-- What a step can do to the joint state and the table. -/
inductive Move (c : Core.Call ρ) (u : Joint S) (T : Table) : Joint S × Table → Prop
  | idle (b : Box.State S) : b.books.att = u.b.books.att → Move c u T ({ u with b := b }, T)
  | hash (y : Bytes) (T' : Table) : (T' = T ∨ y.length ≠ 48 ∧ ∃ o, T' = update T y (some o)) → Move c u T (u.meet y, T')
  | deal (key) : Move c u T ({ u with s := { u.s with key := key } }, T)
  | draw (ℓ base keys k x arm) : c = .draw ℓ base → Move c u T (u.drawn ℓ base keys k x arm, T)
  | stage (j v g) (b : Box.State S) : u.s.attempts j = some v → b.books.att = u.b.books.att →
    (Fresh g → Fresh v.stage) → (∀ I y c b, g ≠ .aimed I y c b) → g ≠ .flagged → Move c u T (u.stage j v g b, T)
  | lose (j v) : u.s.attempts j = some v → Move c u T (u.lose j v, T)
  | aim (j v aim g p mu y os) : c = .reveal j aim → u.s.attempts j = some v → Fresh v.stage → mu.length = 64 → (∀ m, ∃ w, y m = mu ++ w1Encode w) →
    (∀ m, y m ∉ u.s.met) → aimedAt j aim u.s = some y → ¬ Fresh g → (∀ q ∈ p, v.arm.isSome ∧ ∃ m, y m = q.1) →
    Move c u T (u.aimed j v g p mu y, fill T y os)
  | flag (j v I y c') : c = .flag j → u.s.attempts j = some v → v.stage = .aimed I y c' true → ρ.admits I c' → Move c u T (u.flagged j v y, T)

theorem sow_facts {arm} {x : Core.Aim ρ} {I a cs i n} : ¬ Fresh (sow arm x I a cs i n).2.1 ∧
    ∀ q ∈ (sow arm x I a cs i n).2.2, arm.isSome ∧ ∃ m, x.mu ++ w1Encode (candidate I a m) = q.1 := by
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [sow]
    cases picked .. <;> exact id
  · obtain ⟨p, hp, rfl⟩ := Option.mem_map.1 hq
    refine ⟨?_, p.1, rfl⟩
    cases arm
    · simp [Sim.plant] at hp
    · rfl

variable {a img u T}
theorem move_of_mem (hp : Tidy ρ) (hs : Sound (u, T)) {c : Core.Call ρ} {r}
    (h : r ∈ (step a img c (u, T)).support) : Move c u T r.2 := by
  have idle : ∀ {c : Core.Call ρ} {z : c.Reply} {r}, r ∈ (PMF.pure (z, u, T)).support → Move c u T r.2 := fun h => by
    rw [(PMF.mem_support_pure_iff _ _).1 h]; exact .idle u.b rfl
  cases c with
  | hash y =>
    rw [step_hash] at h
    cases e : u.s.written y <;> rw [e] at h
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      rcases eT : T y with _ | v
      · exact .hash y _ (.inr ⟨fun c => by simpa [eT] using hs.loaded y c, _, mem_hro hx⟩)
      · rw [hro_some eT] at hx; rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact .hash y _ (.inl rfl)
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
    rw [step_draw a img u T hp hs.loaded] at h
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
        cases eI : offer base.offsets (Row.low v.k + base.low) v.keys e <;> rw [eI] at h
        · rw [(PMF.mem_support_pure_iff _ _).1 h]
          exact .stage j v _ _ ev rfl (fun h => h.elim) (fun _ _ _ _ => nofun) nofun
        · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
          refine .stage j v _ _ ev (by rw [box_refine_books a hx]) (fun _ => by rw [hs]; trivial) (fun _ _ _ _ => ?_) ?_ <;>
            cases x.1 <;> nofun
      · exact idle h
  | reveal j aim =>
    rcases e : aimedAt j aim u.s with _ | y
    · rw [step_calm a img u T e] at h
      obtain ⟨n, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      unfold calm
      rcases ev : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
      · exact .idle u.b rfl
      have done := Move.stage (c := .reveal j aim) (T := T) j _ .done u.b ev rfl (fun h => h.elim) (fun _ _ _ _ => nofun) nofun
      cases g with
      | drawn => exact done
      | dropped => exact done
      | kept o I r => simp only [Option.elim_some]; split_ifs; exacts [.lose j _ ev, done]
      | _ => exact .idle u.b rfl
    · obtain ⟨v, o, I, r', x, A, rfl⟩ := aims_of e
      rw [step_aim a img hp hs A] at h
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨n, -, os, -, i, -, rfl⟩ := h
      exact .aim j v aim _ _ _ _ os rfl A.found (A.kept ▸ trivial) A.len (fun m => ⟨_, rfl⟩) A.new e sow_facts.1 sow_facts.2
  | flag j =>
    rw [step_flag] at h; rw [(PMF.mem_support_pure_iff _ _).1 h]
    rcases ev : u.s.attempts j with _ | ⟨base, keys, k, x, g⟩
    · exact .idle u.b rfl
    · cases g with
      | aimed I y c b =>
        simp only [Option.elim_some]
        split_ifs with f
        · obtain ⟨rfl, f⟩ := f
          exact .flag j _ I y c rfl ev rfl f
        · exact .stage j _ .done u.b ev rfl (fun h => h.elim) (fun _ _ _ _ => nofun) nofun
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
        exacts [.stage j _ .done _ ev (box_release_att a hx) (fun h => h.elim) (fun _ _ _ _ => nofun) nofun, .idle _ (box_release_att a hx)]
      | _ => exact idle h
end RimeCapped.Levers.End
