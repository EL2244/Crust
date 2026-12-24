import Moulin.JBudget
import SpongeJoin.JFaceDef
/-! What depends on ML-KEM or on the pad in Moulin/JBudget, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
open Skel.Prog (Budget)
open Threshold.Orc (budget_map)

variable {c : RCmd K → Nat} {a m : Nat}
theorem budget_askR (h : Costs c a m) (E : Env) (pad : Tbl) (p : XQ) : Budget c (askR E pad p) a := by
  unfold askR
  cases answerT E pad p with
  | inl y => trivial
  | inr z =>
    dsimp only [Sum.elim]
    split
    · exact ⟨h.hash _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · exact ⟨h.ro _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · exact budget_fail _ _
theorem red_budget (h : Costs c a m) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup)
    (C : Nat) (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) (E : Env) (pad : Tbl) (s : Shadow) (q : Cmd XQ) :
    Budget c (red code room W U E pad s q) (a * q.isXof + (a * C + m) * q.isCall) := by
  obtain ⟨C, rfl⟩ : ∃ D, C = D + 1 := ⟨C - 1, by obtain ⟨_, hn, -⟩ := hC .make; omega⟩
  have er : ∀ e pub inp msg x y z ws, Budget c (onto (askR E pad) (erased (code e) pub inp msg x y z ws)) (a * C) := fun e _ _ _ _ _ _ _ =>
    let ⟨_, hn, hc⟩ := hC e
    budget_onto (budget_askR h E pad) ((erased_budget hc ..).mono (Nat.le_of_lt_succ hn))
  rw [Nat.mul_succ]
  cases q with
  | xof p => exact budget_map ((budget_askR h E pad p).mono (by simp [Cmd.isXof, Cmd.isCall])) _
  | make p =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · have := h.ek (party p)
      refine ⟨by omega, fun x => ?_⟩
      dsimp only
      split
      · exact budget_map ((er ..).mono (by omega)) _
      · exact budget_fail _ _
    · trivial
  | claim p ek =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · refine budget_map ((budget_give c _).mono ?_) _
      have := h.setEk (party p) ek.nat
      split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega
    · trivial
  | start p e other x y inp coins =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · split
      · refine ((show Budget c (askH _) a from ⟨h.hash _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩).bind fun v =>
          ((budget_give c _).mono (m := m) ?_).bind fun _ => budget_map (er ..) _).mono (by omega)
        generalize accepted room W U s.w p e other x y inp.nat coins.nat _ _ = t
        cases t with
        | none => exact Nat.zero_le _
        | some t =>
          have := h.task (party p) (grant t) (party p) t.1 t.2 (num (coins.nat.drop 64)) (yAt coins.nat 0)
          simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          split <;> simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega
      · trivial
    · trivial
  | call n e inp msg =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · split
      · refine (((budget_give c _).mono (m := m) ?_).bind fun _ => budget_map (er ..) _).mono (by omega)
        cases s.ix.getD n none with
        | none => exact Nat.zero_le _
        | some j => simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h.call ..
      · trivial
    · trivial
  | hear p inp =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · refine (((budget_give c _).mono (m := m) ?_).bind fun _ => budget_map (er ..) _).mono (by omega)
      cases hearRead (W p.1) p.2 inp.nat with
      | none => exact Nat.zero_le _
      | some x => exact h.hear ..
    · trivial
  | copy n kg =>
    simp only [red, Cmd.isXof, Cmd.isCall]
    split
    · split
      · refine budget_map ((budget_give c _).mono ?_) _
        cases s.ix.getD n none with
        | none => exact Nat.zero_le _
        | some j =>
          have := h.copy j.1
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · trivial
    · trivial
end Threshold.Moulin.Ora
