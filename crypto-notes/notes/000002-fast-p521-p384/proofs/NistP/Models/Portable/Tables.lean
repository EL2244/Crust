import NistP.Models.Portable.TableCheck
import NistP.Models.Portable.Base
import NistP.Spec.CombThm

/-! # Checked tables meet the assumption of the model -/
namespace NistP.Models.Portable

/-- The field elements that the words of the tables stand for. -/
def tabOf (C : Curve) (r w : ℕ) (ls : List (List ℕ)) (s i : ℕ) : C.F × C.F :=
  (((entryAt r w (ls.getD s []) i).1 : ℕ), ((entryAt r w (ls.getD s []) i).2 : ℕ))

/-- STATUS: If `tablesCheck` accepts lists of words, they hold the multiples of `G` that the portable comb looks up. -/
theorem tablesCheck_sound {C : Curve} {c : Shape} {r w : ℕ} {ls : List (List ℕ)}
    (h : tablesCheck C.toParams c r w ls = true) : TablesHold C c (tabOf C r w ls) := by
  intro s hs i hi
  obtain ⟨h1, h2⟩ := Curve.isCombs_sound (A := (C.gx, C.gy)) C.G_isAff h
  have l8 : c.schedule.tables.length = 8 := by simp [Shape.schedule]
  obtain ⟨h3, h4⟩ := h2 s (by omega)
  have e : (ls.map (entries r w)).getD s [] = entries r w (ls.getD s []) := by
    rw [List.length_map] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s < ls.length by omega)]
  have e2 : (c.schedule.tables.getD s default).low.length = c.low s := by
    simp [Shape.schedule, List.getD_eq_getElem?_getD, hs, Sched.combTable]
  rw [e] at h3 h4
  rw [e2, entries, List.length_map, List.length_range] at h3
  exact (Curve.toExec_eq_some_iff.1 (h4 i (entryAt r w (ls.getD s []) i) (by rw [entries, h3, List.getElem?_map, List.getElem?_range hi]; rfl))).2.2

end NistP.Models.Portable
