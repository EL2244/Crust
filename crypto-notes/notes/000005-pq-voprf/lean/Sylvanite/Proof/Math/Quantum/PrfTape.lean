import Sylvanite.Proof.Math.Oracle.Tape
/-! Drawing finitely many entries of a lazily sampled table in advance. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
variable {T I A B α : Type} [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

/-- The entries `f (Z i)` at the points `e i`, for `i` in the list. -/
def tapeLog (e : I → T) (f : A → B) (Z : I → A) (l : List I) : Log T fun _ => B :=
  l.map fun i => ⟨e i, f (Z i)⟩

theorem tapeLog_get {e : I → T} (he : e.Injective) (f : A → B) (Z : I → A) {l : List I} {i}
    (hi : i ∈ l) : (tapeLog e f Z l).get (e i) = some (f (Z i)) := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    by_cases h : i = j
    · subst h; exact Log.get_cons_self ..
    · exact (Log.get_cons_ne (he.ne h) _ _).trans (ih ((List.mem_cons.1 hi).resolve_left h))

theorem tapeLog_get_none {e : I → T} (f : A → B) (Z : I → A) {l : List I} {t}
    (hi : ∀ i ∈ l, e i ≠ t) : (tapeLog e f Z l).get t = none := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    exact (Log.get_cons_ne (hi j (by simp)).symm _ _).trans (ih fun i h => hi i (by simp [h]))

theorem out_tape {e : I → T} (he : e.Injective) (f : A → B) (c : Comp T (fun _ => B) α)
    {l : List I} (hl : l.Nodup) :
    out (fun _ => (PMF.uniformOfFintype A).map f) c [] = (PMF.uniformOfFintype (I → A)).bind fun Z =>
      out (fun _ => (PMF.uniformOfFintype A).map f) c (tapeLog e f Z l) := by
  induction l with
  | nil => exact (PMF.bind_const _ _).symm
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    rw [ih hl, ← uniform_update (M := fun _ => A) j fun Z => out _ c (tapeLog e f Z (j :: l)),
      PMF.bind_comm]
    refine congrArg _ (funext fun Z => ?_)
    rw [← out_ro _ (e j), ro_of_none _ (tapeLog_get_none f Z fun i hi h => hj (he (a₂ := j) h ▸ hi)),
      PMF.map_comp, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    simp only [tapeLog, List.map_cons, Function.update_self, Function.comp]
    exact congrArg (fun l => out _ c (_ :: l)) (List.map_congr_left fun i hi => by
      rw [Function.update_of_ne fun h : i = j => hj (h ▸ hi)])

end Sylvanite
