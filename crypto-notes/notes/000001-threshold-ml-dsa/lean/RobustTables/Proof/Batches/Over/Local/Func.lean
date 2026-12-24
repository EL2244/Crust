import RobustTables.Proof.Batches.Over.Local.Claims

/-! # The functionality reads known streams under the names of its records alone -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra
open MoulinTables.Run.Local (leaves_map leaves_ite leaves_seq)
variable {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching)

variable (G) in
abbrev Srcs := Option (G.Program → G.Dg → G.Sets → G.Stream)
/-- The state with other known streams. -/
def knowing (n : Srcs G) (f : G.Func) : G.Func := { f with known := n }
/-- The number of a salt that can start no run. -/
def Used (f : G.Func) (i : G.H) (m : ℕ) : Prop := m < f.count i ∨ (m = f.count i ∧ f.salt i = none)
/-- What a call other than a start keeps. -/
structure Keeps (f f₁ : G.Func) : Prop where
  known : f₁.known = f.known
  records : ∀ rid B₁, f₁.records rid = some B₁ → ∃ B, f.records rid = some B ∧ B₁.req = B.req
  used : ∀ i m, Used f i m → Used f₁ i m
theorem Keeps.refl (f : G.Func) : Keeps f f := ⟨rfl, fun _ B h => ⟨B, h, rfl⟩, fun _ _ h => h⟩
theorem note_keeps {f : G.Func} {rid B B₁} (e : f.records rid = some B) (q : B₁.req = B.req) (rid' D) (h : (f.note rid B₁).records rid' = some D) :
    ∃ B, f.records rid' = some B ∧ D.req = B.req := by
  simp only [Func.note, update_apply] at h
  split_ifs at h with c
  · cases h; exact ⟨B, c ▸ e, q⟩
  · exact ⟨D, h, rfl⟩

variable {f : G.Func} {n : Srcs G} (hf : f.known.isSome) (hn : n.isSome)
  (e : ∀ rid B, f.records rid = some B → (knowing n f).streams B.req.prog rid = f.streams B.req.prog rid)
include hn e in
theorem adversary_over (z : G.Adv) : adversary M z (knowing n f) = (fun r => (r.1, knowing n r.2)) <$> adversary M z f := by
  have st : (knowing n f).stand = f.stand := rfl
  have rc : (knowing n f).records = f.records := rfl
  have en : (knowing n f).entry = f.entry := rfl
  cases z with
  | hash z => simp only [adversary, Functor.map_map]
  | fix k => obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 hn; rfl
  | points => rfl
  | go i m =>
    simp only [adversary, st, rc, map_pure]
    congr 2
    split
    · split
      · split_ifs <;> rfl
      · rfl
    · rfl
  | name rid v =>
    simp only [adversary, rc, map_pure]
    congr 2
    split
    · split_ifs <;> rfl
    · rfl
  | «show» rid places =>
    simp only [adversary, rc, map_pure]
    congr 2
    funext y
    split
    · rename_i B a; rw [e rid B a]
    · rfl
  | enter i m v o =>
    simp only [adversary, st, rc, en]
    split
    · split
      · rename_i B a
        split
        · rw [e _ B a]
          split_ifs
          · rw [Functor.map_map]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | spoil rid =>
    simp only [adversary, rc, map_pure]
    congr 1
    split
    · rename_i B a; rw [e rid B a]; split_ifs <;> rfl
    · rfl
  | judge i m o =>
    simp only [adversary, st, rc, map_pure]
    congr 2
    split
    · split
      · rename_i B a
        split
        · rw [e _ B a, show (knowing n f).made = f.made from rfl]; split_ifs <;> rfl
        · rfl
      · rfl
    all_goals rfl
include hf in
theorem adversary_keeps (z : G.Adv) : Leaves (fun r => Keeps f r.2) (adversary M z f) := by
  have same := Keeps.refl f
  cases z with
  | hash z => exact leaves_map _ fun _ => same
  | fix k =>
    refine ⟨?_, same.records, same.used⟩
    obtain ⟨n, h⟩ := Option.isSome_iff_exists.1 hf
    simp only [h, Option.getD_some]
  | points => exact same
  | go i m =>
    show Keeps f _
    split
    · split
      · split_ifs
        exacts [⟨rfl, same.records, same.used⟩, same]
      · exact same
    · exact same
  | name rid v =>
    show Keeps f _
    split
    · rename_i B a
      split_ifs
      exacts [⟨rfl, note_keeps a rfl, same.used⟩, same]
    · exact same
  | «show» rid places => exact same
  | enter i m v o =>
    simp only [adversary]
    split
    · split
      · rename_i B a
        split
        · exact leaves_ite (leaves_map _ fun _ => ⟨rfl, note_keeps a rfl, same.used⟩) same
        · exact same
      · exact same
    · exact same
  | spoil rid =>
    show Keeps f (Prod.snd _)
    split
    · rename_i B a
      split_ifs
      exacts [⟨rfl, note_keeps a rfl, same.used⟩, same]
    · exact same
  | judge i m o =>
    have fail : Keeps f { f with stand := put f.stand i m .over } := ⟨rfl, same.records, same.used⟩
    show Keeps f _
    dsimp only
    split
    · split
      · rename_i B a
        split
        · split_ifs
          exacts [⟨rfl, note_keeps a rfl, same.used⟩, fail]
        · exact fail
      · exact fail
    · exact fail
    · exact fail
    · exact same
theorem used_draw (f : G.Func) (j a t) (i m) (h : Used f i m) :
    Used { f with count := update f.count j (f.count j + 1), salt := update f.salt j a, stood := t } i m := by
  by_cases c : i = j
  · subst c
    refine .inl ?_
    show m < update f.count i (f.count i + 1) i
    rw [update_self]; rcases h with h | h <;> omega
  · unfold Used at h ⊢
    simpa only [update_of_ne c] using h
include hf hn in
theorem user_over [Subsingleton G.Read] (u : G.User) (hu : ∀ i x v, u ≠ .start i x v) :
    user X u (knowing n f) = (fun r => (r.1, knowing n r.2)) <$> user X u f := by
  cases u with
  | store k l v y => rfl
  | draw i =>
    simp only [user, show (knowing n f).known = n from rfl, hn, hf]
    split_ifs
    · rw [Functor.map_map]; rfl
    · rfl
  | start i x v => exact (hu _ _ _ rfl).elim
  | give i m y => rfl
  | result i m => rfl
  | peek i m late =>
    simp only [user, map_pure]
    congr 2
    refine congrArg _ (funext fun y => ?_)
    rw [show (knowing n f).records = f.records from rfl]
    split_ifs <;> first | rfl | exact congrArg some (Subsingleton.elim _ _)
theorem user_keeps (u : G.User) (hu : ∀ i x v, u ≠ .start i x v) : Leaves (fun r => Keeps f r.2) (user X u f) := by
  have same := Keeps.refl f
  cases u with
  | store k l v y => exact ⟨rfl, same.records, same.used⟩
  | draw i => exact leaves_ite (leaves_map _ fun _ => ⟨rfl, same.records, used_draw f i _ _⟩) same
  | start i x v => exact (hu _ _ _ rfl).elim
  | give i m y => exact ⟨rfl, same.records, same.used⟩
  | result i m => exact same
  | peek i m late => exact same
/-- A program and its image under a map, under fixed functions. -/
theorem coupled_image {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) {J : α → Prop} {x : Prog Z V α} (h : Leaves J x) (φ : α → β) :
    Coupled (fun a b => b = φ a ∧ J a) 1 0 (fixed g x) (fixed g (φ <$> x)) := by
  induction x with
  | ret a => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact MoulinCores.coupled_binds l fun c _ => ih c (h c)
  | ask z k ih => exact ih _ (h _)

end RobustTables.Batch.Over.Near
