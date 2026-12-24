import Aggregate.Circuit.Proof.Fidelity.TieTabSteps
import Refine.Aggregate.Statement.Packed.Lists

namespace Refine.Aggregate.Packed

open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

noncomputable def tplVal (mu m : ℕ) (P : ℕ → E4) (p : ℕ × List REntry) : E4 :=
  (p.2.map fun x => val4 x.e * eqv 2 (drop (mu + m) P) x.sel * eqv p.1 (drop mu P) x.r * eqv 6 P x.c).sum

noncomputable def runVal (mu m rb : ℕ) (P : ℕ → E4) (t : RTerm) : E4 :=
  ((List.range t.len).map fun i =>
    eqv (m - rb) (drop (mu + rb) P) (t.r0 + t.sr * i) * eqv (mu - 6) (drop 6 P) (t.c0 + t.sc * i)).sum

noncomputable def RList.termVal (R : RList) (P : ℕ → E4) (t : RTerm) : E4 :=
  let p := R.tpls.getD t.tpl (0, [])
  eqv R.lty (drop (R.mu + R.m + 2) P) t.ty * val4 t.coef * tplVal R.mu R.m P p * runVal R.mu R.m p.1 P t

noncomputable def RList.value (R : RList) (P : ℕ → E4) : E4 := (R.terms.map (R.termVal P)).sum

theorem ofTie_tpl (L : Terms) (j : ℕ) :
    (ofPlain L).tpls.getD j (0, []) = ((L.tpls.getD j (0, [])).1, (L.tpls.getD j (0, [])).2.map fun x =>
      (⟨x.1 / 4096, x.1 / 64 % 64, x.1 % 64, L.vals.getD x.2 (0, 0, 0, 0)⟩ : REntry)) := by
  simp only [ofPlain, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]
  cases L.tpls[j]? <;> rfl

theorem value_ofTie (L : Terms) (P : ℕ → E4) : (ofPlain L).value P = listing L P := by
  unfold RList.value listing
  have : (ofPlain L).terms = L.terms.map fun t =>
      (⟨t.ty, t.tpl, t.r0, t.sr, t.c0, t.sc, t.len, L.vals.getD t.coef (0, 0, 0, 0)⟩ : RTerm) := rfl
  rw [this, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, RList.termVal, ofTie_tpl, tplVal, runVal, tv, Terms.template, Terms.value,
    List.map_map]
  rfl

end Refine.Aggregate.Packed
