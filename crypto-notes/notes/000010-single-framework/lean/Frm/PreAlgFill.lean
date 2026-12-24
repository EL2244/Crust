import Frm.PreGameStep
namespace Frm.Pre
open Skel Skel.Dist
variable {Z : Type} (D : Dist Z)

noncomputable def fillS (b : Nat → Option Z) : List Nat → Dist (Nat → Option Z)
  | [] => .pure b
  | j :: u => (fillS b u).bind fun sl => D.map fun z => put sl j (some z)
theorem E_fill_cons (b : Nat → Option Z) (j u) (g : (Nat → Option Z) → Rat) :
    (fillS D b (j :: u)).E g = (fillS D b u).E fun sl => D.E fun z => g (put sl j (some z)) := by
  simp only [fillS, E_bind, E_map]
theorem fill_put (b : Nat → Option Z) {j : Nat} (x) {u : List Nat} (h : j ∉ u) (g : (Nat → Option Z) → Rat) :
    (fillS D (put b j x) u).E g = (fillS D b u).E fun sl => g (put sl j x) := by
  induction u generalizing g with
  | nil => simp only [fillS, E_pure]
  | cons i u ih =>
    rw [E_fill_cons, E_fill_cons, ih fun e => h (List.mem_cons_of_mem _ e)]
    exact E_congr _ fun sl => E_congr _ fun z => by rw [put_comm _ fun e : j = i => h (e ▸ List.mem_cons_self)]
theorem fill_pull (b : Nat → Option Z) {j : Nat} {u : List Nat} (h : j ∈ u) (g : (Nat → Option Z) → Rat) :
    (fillS D b u).E g = (fillS D b (u.erase j)).E fun sl => D.E fun z => g (put sl j (some z)) := by
  induction u generalizing g with
  | nil => cases h
  | cons i u ih =>
    by_cases e : i = j
    · subst e; rw [List.erase_cons_head, E_fill_cons]
    · rw [List.erase_cons_tail (by simpa using e), E_fill_cons, E_fill_cons,
        ih ((List.mem_cons.1 h).resolve_left fun z => e z.symm)]
      refine E_congr _ fun sl => (E_comm _ _ _).trans (E_congr _ fun y => E_congr _ fun z => ?_)
      rw [put_comm _ e]
theorem fill_off {b : Nat → Option Z} {j : Nat} {u : List Nat} (h : j ∉ u) {sl} (hs : (fillS D b u).Supp sl) : sl j = b j := by
  induction u generalizing sl with
  | nil => rw [supp_pure hs]
  | cons i u ih =>
    obtain ⟨s, h1, h2⟩ := supp_bind hs
    obtain ⟨z, -, rfl⟩ := supp_map h2
    unfold put
    rw [if_neg fun e : j = i => h (e ▸ List.mem_cons_self)]
    exact ih (fun e => h (List.mem_cons_of_mem _ e)) h1

end Frm.Pre
