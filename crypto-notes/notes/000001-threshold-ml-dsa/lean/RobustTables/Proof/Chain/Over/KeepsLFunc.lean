import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Until

/-! # Records of the functionality keep their requests and their first passes -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Stay
variable {X : Rules F C C'} {f₀ f f₁ : (F.setting C C').Func}

/-- Each record stays, with its request and its first pass. -/
def Lasts (f₀ f : (F.setting C C').Func) : Prop :=
  ∀ rid B, f₀.records rid = some B → ∃ B₁, f.records rid = some B₁ ∧ B₁.x = B.x ∧ (B.first ≠ none → B₁.first = B.first)
theorem Lasts.refl (f : (F.setting C C').Func) : Lasts f f := fun _ B e => ⟨B, e, rfl, fun _ => rfl⟩
theorem Lasts.same (d : Lasts f₀ f) (r : f₁.records = f.records) : Lasts f₀ f₁ := fun rid B e => r ▸ d rid B e
theorem Lasts.note (d : Lasts f₀ f) {rid B₁} (r : f₁.records = update f.records rid (some B₁))
    (h : ∀ B, f.records rid = some B → B₁.x = B.x ∧ (B.first ≠ none → B₁.first = B.first)) : Lasts f₀ f₁ := fun rid' B e => by
  obtain ⟨B', e', x, y⟩ := d rid' B e
  rw [r]
  by_cases a : rid' = rid
  · subst a
    exact ⟨B₁, update_self .., (h B' e').1.trans x, fun n => ((h B' e').2 (y n ▸ n)).trans (y n)⟩
  · exact ⟨B', (update_of_ne a ..).trans e', x, y⟩
theorem user_lasts (d : Lasts f₀ f) (u) : Leaves (fun a => Lasts f₀ a.2) (user X.profile u f) := by
  cases u with
  | draw i =>
    simp only [user]; split_ifs
    · exact fun _ => d.same rfl
    · exact d
  | start i x priv =>
    simp only [user]
    split
    · exact d
    · split_ifs
      · intro rid
        show Lasts f₀ (Prod.snd (ite _ _ _))
        split_ifs
        · exact d.note rfl fun B e => by simp only [e, Option.getD_some]; exact ⟨trivial, fun _ => trivial⟩
        · exact d.same rfl
      · exact d
  | _ => exact d.same rfl
theorem adversary_lasts (d : Lasts f₀ f) (z) : Leaves (fun a => Lasts f₀ a.2) (adversary matching z f) := by
  cases z with
  | hash z => exact fun _ => d
  | fix k => exact d.same rfl
  | points => exact d
  | «show» rid places => exact d
  | go i n =>
    show Lasts f₀ _
    dsimp only
    repeat' split
    all_goals exact d.same rfl
  | name rid e =>
    show Lasts f₀ _
    dsimp only
    split
    · split_ifs
      · rename_i B a _
        exact d.note rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, fun _ => rfl⟩
      · exact d
    · exact d
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    all_goals first | exact d | skip
    rename_i B a _ _ _ _
    exact fun _ => d.note rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, fun _ => rfl⟩
  | spoil rid =>
    show Lasts f₀ (Prod.snd _)
    split
    · split_ifs with h
      · rename_i B a
        exact d.note rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, fun _ => rfl⟩
      · exact d
    · exact d
  | judge i n o =>
    show Lasts f₀ _
    dsimp only
    repeat' split
    all_goals first | exact d.same rfl | skip
    rename_i B a _ _ _ h
    refine d.note rfl fun B' e => ?_
    cases a.symm.trans e
    refine ⟨rfl, fun n => ?_⟩
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 n
    have := h.2
    rw [hz] at this ⊢
    exact congrArg some (Prod.ext this.symm rfl)
theorem host_lasts (h : Hashes E) (x : Lower E) (f : (F.setting C C').Func) (d : Lasts f₀ f) : ∀ a ∈ (funcHost X h x f).support, Lasts f₀ a.2 := by
  rcases x with (u | z) | z
  · exact leaves_fixed _ (user_lasts d u)
  · exact leaves_fixed _ (adversary_lasts d z)
  · intro a ha; cases (PMF.mem_support_pure_iff _ _).1 ha; exact d
theorem eng_lasts (h : Hashes E) (z : E.Call) (e : Eng E) (d : Lasts f₀ e.2) : ∀ a ∈ (eng X h z e).support, Lasts f₀ a.2.2 := fun a ha => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact lawWith_inv (host_lasts h) _ d r hr
theorem runL_lasts {α : Type} (g : Fns Y E) (x : Code Y E.Call (Extra.Call.Ans E) α) (e : Eng E) : ∀ a ∈ (runL X g x e).support, Lasts e.2 a.2.2 := by
  refine lawWith_inv (Inv := fun e' : Eng E => Lasts e.2 e'.2) (fun z e' d => ?_) x (Lasts.refl _)
  rcases z with z | z | z
  · exact eng_lasts g.hash z e' d
  all_goals intro a ha; cases (PMF.mem_support_pure_iff _ _).1 ha; exact d

end Stay
end RobustTables.Chain.Onto
