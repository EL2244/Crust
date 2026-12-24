import Moulin.JRedDef
import Moulin.JErase
import Model.RO.Stmt2
import Oracle.Monad
/-! The budgets of the reduction. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
open Skel.Prog (Budget)
open Threshold.Orc (budget_map)

theorem budget_onto {Q A Q' A' α : Type} {c : Q' → Nat} {a : Nat} {f : Q → Prog Q' A' A} (hf : ∀ p, Budget c (f p) a)
    {T : Prog Q A α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget c (onto f T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.1; dsimp only at this; omega⟩
    exact ((hf q).bind fun r => ih r (h.2 r)).mono (by rw [Nat.add_sub_cancel, Nat.mul_succ]; omega)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_give (c : RCmd K → Nat) : ∀ l : List (RCmd K), Budget c (give l) (l.map c).sum
  | [] => trivial
  | [_] => ⟨Nat.le_add_right .., fun _ => trivial⟩
  | _ :: y :: l => ⟨Nat.le_add_right .., fun _ => (budget_give c (y :: l)).mono (by simp only [List.map_cons, List.sum_cons]; omega)⟩
/-- Queries cost at most a, and the commands for one call at most m. -/
structure Costs (c : RCmd K → Nat) (a m : Nat) : Prop where
  hash : ∀ x, c (.hash x) ≤ a
  ro : ∀ x, c (.ro x) ≤ a
  ek : ∀ p, c (.ek p) ≤ m
  setEk : ∀ p e, c (.setEk p e) ≤ m
  task : ∀ p g p' hd nm per seed, c (.okRun p g) + c (.task p' hd nm per seed) ≤ m
  copy : ∀ h, c (.copy h) ≤ m
  call : ∀ U f p h e inp msg, ((cmds U f p h e inp msg).map c).sum ≤ m
  hear : ∀ p nm x, c (.hear p nm x) ≤ m
theorem cmds_cost (U : Setup) (f : Face) (p : Party) (h : Nat) (e : Entry) (inp msg : Bytes) : let l := cmds U f p h e inp msg
    (l.map RCmd.isHash).sum ≤ 0 ∧ (l.map RCmd.isRo).sum ≤ 0 ∧ (l.map RCmd.isMsg).sum ≤ 2 ∧ (l.map RCmd.isKeyed).sum ≤ 1 := by
  unfold cmds stepCmds
  dsimp only
  repeat' split
  all_goals simp [RCmd.isHash, RCmd.isRo, RCmd.isMsg, RCmd.isKeyed]
variable {c : RCmd K → Nat} {a m : Nat}
theorem budget_askR (h : Costs c a m) (E : Env) (pad : Orc.Pad) (p : XQ) : Budget c (askR E pad p) a := by
  unfold askR
  cases Orc.answer id E pad p with
  | inl y => trivial
  | inr z =>
    dsimp only [Sum.elim]
    split
    · exact ⟨h.hash _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · exact ⟨h.ro _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · exact budget_fail _ _
theorem red_budget (h : Costs c a m) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup)
    (C : Nat) (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) (E : Env) (pad : Orc.Pad) (s : Shadow) (q : Cmd XQ) :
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

theorem good_le {f : Orc.Pad → Rat} (h : ∀ x, 0 ≤ f x) : Orc.goodPads.E f ≤ Orc.padLaw.E f := by
  rw [Orc.goodPads, Skel.Dist.E_restrict]
  exact Skel.Dist.E_mono _ fun x => by split; exact Rat.le_refl; exact h x
theorem Refines.cost_le {code room Rep} (h : Refines code room Rep) (e : Entry) : ∃ n, n ≤ 2 ^ 31 ∧ (code e).cost = some n :=
  let ⟨n, a, b⟩ := h.cost e; ⟨n, Nat.le_of_lt a, b⟩
theorem adv_budget (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (C : Nat)
    (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) {α β : Type} (A : Prog (Cmd XQ) Threshold.Ans α) (f : α × Shadow → β) (q n : Nat)
    (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) (E : Env) :
    let B : RC β := .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map f
    B.Budget RCmd.isHash (q + C * n) ∧ B.Budget RCmd.isRo (q + C * n) ∧ B.Budget RCmd.isMsg (2 * n) ∧ B.Budget RCmd.isKeyed n := by
  intro B
  have key : ∀ {c : RCmd K → Nat} {a m : Nat}, Costs c a m → B.Budget c (a * q + (a * C + m) * n) :=
    fun {_ a m} h pad _ => budget_map (Prog.Budget.via (red_budget h code room W U C hC E pad) ((hq.scale a).add (hn.scale (a * C + m))) _) _
  have z := Nat.le_refl 0
  have o := Nat.le_refl 1
  have zo := Nat.zero_le 1
  refine ⟨(key (a := 1) (m := 0) ⟨fun _ => o, fun _ => zo, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).1, fun _ _ _ => z⟩).mono (by simp),
    (key (a := 1) (m := 0) ⟨fun _ => zo, fun _ => o, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.1, fun _ _ _ => z⟩).mono (by simp),
    (key (a := 0) (m := 2) ⟨fun _ => z, fun _ => z, fun _ => Nat.le_succ 1, fun _ _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => Nat.le_refl 2,
      fun _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.1, fun _ _ _ => Nat.le_succ 1⟩).mono (by simp),
    (key (a := 0) (m := 1) ⟨fun _ => z, fun _ => z, fun _ => zo, fun _ _ => zo, fun _ _ _ _ _ _ _ => o, fun _ => o,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.2, fun _ _ _ => zo⟩).mono (by simp)⟩
theorem advR_budget (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (C : Nat)
    (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) (A : Adv XQ) (q n : Nat) (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n)
    (E : Env) : (advR code room W U A E).Budget RCmd.isHash (q + C * n) ∧ (advR code room W U A E).Budget RCmd.isRo (q + C * n) ∧
      (advR code room W U A E).Budget RCmd.isMsg (2 * n) ∧ (advR code room W U A E).Budget RCmd.isKeyed n :=
  adv_budget code room W U C hC A _ q n hq hn E
end Threshold.Moulin
