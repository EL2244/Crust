import QuantumEngine.FreeTimeNameLayers
import QuantumEngine.NameLayerDepth
import QuantumEngine.HistoryReading
/-! An instance with set flags. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {X Y Val : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Val] [DecidableEq Val] [Nonempty Val] (x : X) (P : Option Y → Prop)
/-- In the toy run the second coin query is classical on the addresses in P. -/
def tcl (t : ℕ) (w : Option Y × Option Val) : Option (Finset (Option Y)) := if t = 1 ∧ P w.1 then some {w.1} else none
theorem tcl_eq {i t : ℕ} (h : i ≤ t) {w w' : Option Y × Option Val} (e : t ≠ 0 → w.1 = w'.1) : tcl P i w = tcl P i w' := by
  by_cases c : i = 1
  · rw [tcl, tcl, e (by omega)]
  · simp [tcl, c]
def tfl {d : ℕ} (hd : d = 2 ∨ d = 1 ∧ ∀ y, P y) : (toy (Y := Y) (Val := Val) x).Fl d where
  cl := tcl P
  ko i t h _ g w w' ne := tcl_eq P h fun _ => by by_contra c; exact ne (if_neg c)
  kn i t h _ D w w' ne := tcl_eq P h fun t0 => by
    by_contra c
    exact ne (by simp [toy, qm, pm, t0, Prod.ext_iff, c])
  kv i t h _ w w' ne := tcl_eq P h fun _ => by
    by_contra c
    exact ne (if_neg fun e => c (congrArg Prod.fst e))
  unset _ _ w _ := by
    obtain rfl | ⟨rfl, a⟩ := hd
    · exact (card_filter_le _ _).trans (card_range 2).le
    · refine (card_le_card (t := {0}) fun t ht => ?_).trans (card_singleton 0).le
      have b : t < 2 := mem_range.1 (mem_filter.1 ht).1
      have c : t ≠ 1 := by simpa [tcl, a] using (mem_filter.1 ht).2
      exact mem_singleton.2 (by omega)
theorem tfl_works {d : ℕ} (hd : d = 2 ∨ d = 1 ∧ ∀ y, P y) : (tfl (Val := Val) x P hd).Bud univ d 1 2 ∧
    ∃ f : (toy (Y := Y) (Val := Val) x).wide.Fl d, f.cl = tcl P ∧ f.Coins univ 1 (fun _ => 1) 1 ∧ f.Names 1 fun _ => 1 := by
  have u : ∀ z t (w : Option Y × Option Val) s, tcl P t w = some s → (z ∈ ({w.1} : Finset _) ↔ z ∈ s) := fun z t w s e => by
    unfold tcl at e; split_ifs at e; rw [Option.some.inj e]
  have v : ∀ w : Option Y × Option Val, (univ.filter fun z => ∃ t < 2, ∃ s, tcl P t w = some s ∧ z ∈ s).card ≤ 1 := fun w =>
    (card_le_card fun z hz => by
      obtain ⟨t, -, s, e, k⟩ := (@mem_filter _ _ (_) _ _).1 hz |>.2
      exact (u z t w s e).2 k).trans (card_singleton w.1).le
  let f := tfl (Val := Val) x P hd
  exact ⟨⟨fun z _ => u z, ⟨fun _ => 1, fun _ _ => by simp [toy], by simp [toy], fun H g w n => by
      simpa using f.unset H g w n⟩, fun _ _ w _ => by convert v w <;> rfl⟩,
    ⟨tcl P, f.ko, f.kn, f.kv, fun H g w n => by rw [Two.wide_real] at n; convert f.unset H g w n <;> rfl⟩, rfl,
    ⟨fun z _ => u z, fun _ _ => by simp [toy, Two.wide], fun _ _ w _ => by convert v w <;> rfl⟩,
    fun _ _ => by simp [Two.wide]⟩

end QueryEngine
