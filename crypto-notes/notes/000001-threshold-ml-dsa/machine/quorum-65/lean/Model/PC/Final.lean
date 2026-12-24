import Model.PC.Sim
import Model.PC.Root
import Model.PB.TrLin
import Model.PB.AlgKey
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab rowV

theorem keyDraw_short {d : KeyDraw} (h : keyDraw.Supp d) : Short d.s := by
  unfold keyDraw at h
  obtain ⟨s, hs, h⟩ := supp_bind h
  obtain ⟨sd, _, h⟩ := supp_bind h
  obtain ⟨w, _, rfl⟩ := supp_map h
  exact PF.keyLaw_short hs
theorem cenP_small {a : Int} (h : -4 ≤ a ∧ a ≤ 4) : cenP (a : FP) = a := by
  unfold cenP Sig.cmod
  rw [Alg.valP_cast]
  split <;> omega
theorem idx_unique {α : Type} {l : List α} (hn : l.Nodup) {a b : Nat} {x : α} (ha : l[a]? = some x) (hb : l[b]? = some x) :
    a = b := by
  induction l generalizing a b with
  | nil => cases ha
  | cons y l ih =>
    have hy := List.nodup_cons.1 hn
    cases a <;> cases b
    · rfl
    · cases Option.some.inj ha; exact absurd (List.mem_of_getElem? (by simpa using hb)) hy.1
    · cases Option.some.inj hb; exact absurd (List.mem_of_getElem? (by simpa using ha)) hy.1
    · exact congrArg (· + 1) (ih hy.2 (List.getElem?_cons_succ ▸ ha) (List.getElem?_cons_succ ▸ hb))
theorem move_true (A : Mat) (u e : Nat → Fq) (s : Nat → Int) (h : ∀ n, n < 2816 → u n + e n = (s n : Fq)) :
    moveT A (tab 1536 fun n => (abar A (polyQ u 0) (n / 256)).coeff (n % 256)) e = tOf A s := by
  unfold moveT tOf
  refine Alg.tab_congr fun n hn => ?_
  rw [Tr.tab_getD, if_pos hn, ← Alg.abar_congr A (x := polyQ (fun m => u m + e m * 1) 0) (y := polysQ s)
    (fun i hi => Alg.polyQ_eq fun j hj => by rw [Nat.zero_add, ← h _ (by omega)]; grind) (by omega), Alg.polyQ_lc, Alg.abar_lc, Alg.cf_lc]
  grind
theorem getD_app {α : Type} (a b : List α) (z : α) (l : Nat) : (a ++ b).getD (a.length + l) z = b.getD l z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

end E2E.PC
