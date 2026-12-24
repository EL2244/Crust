import Moulin.Proof.Engine.TossFix
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G} {e : Echo} {d : Digest G}
  {j : Party G}

theorem World.bare_eq_iff : w.bare = w'.bare ↔ w.runs = w'.runs ∧
    w.tags.map (fun τ => { τ with coin := none }) = w'.tags.map (fun τ => { τ with coin := none }) ∧ w.passed = w'.passed :=
  ⟨fun h => ⟨by simpa [World.bare] using congrArg World.runs h, by simpa [World.bare] using congrArg World.tags h,
    by simpa [World.bare] using congrArg World.passed h⟩,
    fun ⟨h1, h2, h3⟩ => by simp only [World.bare, h1, h2, h3]⟩
theorem World.runs_eq (hb : w.bare = w'.bare) : w.runs = w'.runs := (World.bare_eq_iff.1 hb).1
theorem World.bare_runs (hb : w.bare = w'.bare) (R : List (Run G)) :
    ({ w with runs := R } : World G).bare = ({ w' with runs := R } : World G).bare := by
  obtain ⟨-, h2, h3⟩ := World.bare_eq_iff.1 hb
  exact World.bare_eq_iff.2 ⟨rfl, h2, h3⟩
theorem World.tagged_congr (hb : w.bare = w'.bare) : w.Tagged e d ↔ w'.Tagged e d := by
  rw [← World.tagged_bare, hb, World.tagged_bare]
theorem World.tests_congr (hb : w.bare = w'.bare) : w.Tests j e d ↔ w'.Tests j e d := by
  rw [← World.tests_bare, hb, World.tests_bare]
theorem World.nearSeals_bare {β : Type} (f : Points G → β) (b : β) :
    (w.bare.nearTag e d j).elim b (fun τ => f τ.dealing) = (w.nearTag e d j).elim b (fun τ => f τ.dealing) := by
  rw [World.nearTag_bare]; cases w.nearTag e d j <;> rfl
theorem World.nearSeals_congr (hb : w.bare = w'.bare) {β : Type} (f : Points G → β) (b : β) :
    (w.nearTag e d j).elim b (fun τ => f τ.dealing) = (w'.nearTag e d j).elim b (fun τ => f τ.dealing) := by
  rw [← World.nearSeals_bare, hb, World.nearSeals_bare]
theorem World.admits_congr (hb : w.bare = w'.bare) {c : ℕ} {a : Run G} {e : Option Echo} {r : Common G} :
    w.Admits c a e r ↔ w'.Admits c a e r := by
  simp only [World.Admits, World.runs_eq hb, World.tests_congr hb]
theorem World.heard_congr (hb : w.bare = w'.bare) (a : Run G) (e : Option Echo) (r : Common G) (off : Dealt) :
    w.heard (real (F := F) ρ s) a e r off = w'.heard (real (F := F) ρ s) a e r off := by
  simp only [World.heard, real, World.nearSeals_congr hb (fun v => v a.party)]
theorem World.holds_congr (hb : w.bare = w'.bare) : w.holds d j = w'.holds d j := by
  simp only [World.holds, World.runs_eq hb, World.nearSeals_congr hb (fun v => v j)]
theorem World.run_congr (hb : w.bare = w'.bare) : w.run d j = w'.run d j := by
  simp only [World.run, World.runs_eq hb]
theorem World.entry_congr (hb : w.bare = w'.bare) (a : Run G) : w.entry ρ s a = w'.entry ρ s a := by
  simp only [World.entry, World.run_congr hb, show w.holds a.dg = w'.holds a.dg from funext fun _ => World.holds_congr hb]
theorem World.starts_congr (hb : w.bare = w'.bare) {t : Task G} : w.Starts ρ j t ↔ w'.Starts ρ j t := by
  simp only [World.Starts, World.runs_eq hb]
theorem World.after_congr (hb : w.bare = w'.bare) (μ : Mode F) (c : ℕ) (a : Run G) (y : Halt G (Option (Kept G))) :
    (w.after μ c a y).1 = (w'.after μ c a y).1 ∧ (w.after μ c a y).2.bare = (w'.after μ c a y).2.bare := by
  obtain ⟨h1, h2, h3⟩ := World.bare_eq_iff.1 hb
  rcases y with (_ | kept) | ⟨m, k⟩ <;> simp only [World.after] <;> (try split) <;>
    simp [World.bare, List.map_append, h1, h2, h3]
theorem World.push_congr (hb : w.bare = w'.bare) (a : Run G) : (w.push a).bare = (w'.push a).bare := by
  simp only [World.push, World.runs_eq hb]; exact World.bare_runs hb _
theorem World.drop_congr (hb : w.bare = w'.bare) (c : ℕ) (a : Run G) : (w.drop c a).bare = (w'.drop c a).bare := by
  simp only [World.drop, World.runs_eq hb]; exact World.bare_runs hb _
end Moulin.Engine
