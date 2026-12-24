import Adaptive.JRel
import Moulin.JBudget
/-! The budgets of the reduction. Each act is run again at most once. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
open Threshold.Orc (budget_map)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {E : Env} {pad : Orc.Pad} {c : RCmd K → Nat} {a m k N : Nat}

theorem budget_upA {α : Type} {c : RCmd K → Nat} {m n : Nat} {T : RC α} (h : Budget c T n) : Budget (RCmdA.cost c m) (upA T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q f ih =>
    rw [upA]
    refine ⟨h.1, fun y => ?_⟩
    cases y with
    | a y => exact ih y (h.2 y)
    | opened y => exact budget_fail _ _
  | coin d f ih => rw [upA]; exact fun b hb => ih b (h b hb)
/-- T costs at most n less the potential φ of its result. -/
def Pays {Q A α : Type} (c : Q → Nat) (φ : α → Nat) (T : Prog Q A α) (n : Nat) : Prop :=
  ∀ (β : Type) (f : α → Prog Q A β) (j : Nat), (∀ r, Budget c (f r) (j + φ r)) → Budget c (T.bind f) (n + j)
section
variable {Q A α β : Type} {c : Q → Nat} {φ : α → Nat} {T : Prog Q A α} {n n' : Nat}
theorem Pays.mono (h : Pays c φ T n) (l : n ≤ n') : Pays c φ T n' := fun β f j H => (h β f j H).mono (by omega)
theorem Pays.ret {x : α} (h : φ x ≤ n) : Pays c φ (.ret x : Prog Q A α) n := fun _ _ _ H => (H x).mono (by omega)
theorem Pays.map {ψ : β → Nat} {g : α → β} (h : Pays c (fun x => ψ (g x)) T n) : Pays c ψ (T.map g) n := fun γ f j H => by
  rw [Orc.map_bind']; exact h γ _ j fun r => H (g r)
theorem Pays.of (h : Budget c T n) (l : ∀ x, φ x ≤ n') : Pays c φ T (n + n') := fun _ _ j H =>
  (h.bind fun r => (H r).mono (m := n' + j) (by have := l r; omega)).mono (by omega)
theorem Pays.via {C R S : Type} {st : S → C → Prog Q A (R × S)} {ψ : S → Nat} {d : C → Nat}
    (h : ∀ s q, Pays c (fun r => ψ r.2) (st s q) (d q + ψ s)) {B : Prog C R α} (hB : Budget d B n) (s : S) : Budget c (B.via st s) (n + ψ s) := by
  induction B generalizing n s with
  | ret x => trivial
  | ask q f ih => exact (h s q _ _ (n - d q) fun r => ih r.1 (hB.2 r.1) r.2).mono (by have := hB.1; omega)
  | coin e f ih => exact fun b hb => ih b (hB b hb) s
end
theorem redoAll_budget {Q σ : Type} {M : Machine Q σ} (hK : ∀ e s x, Budget (fun _ => 1) (M.exec e s x) N) (p sec) :
    ∀ l, Budget (fun _ => 1) (redoAll M p sec l) (N * l.length)
  | [] => trivial
  | y :: l => ((redoAll_budget hK p sec l).bind (m := N) fun v => by
      cases y with
      | start => exact budget_map (budget_map (hK ..) _) _
      | call j d => rw [redo]; split; exact budget_map (budget_map (hK ..) _) _; trivial
      | copy => trivial).mono (by rw [List.length_cons, Nat.mul_succ])
theorem acts_len (l : List (Id × Act)) (p : Id) : (actsOf l p).length + (l.filter (·.1 ≠ p)).length = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => by_cases e : y.1 = p <;> simp [actsOf, List.filter_cons, e] at ih ⊢ <;> omega
section
variable (h : Costs c a m) (hC : ∀ e, ∃ n, n < N ∧ (code e).cost = some n)
include h hC
theorem redC_pays (x : Shade) (q : Cmd XQ) : Pays (RCmdA.cost c k) (fun r => a * N * r.2.acts.length) (redC code room E pad x q)
    (a * q.isXof + (2 * a * N + m) * q.isCall + a * N * x.acts.length) := by
  refine Pays.map ((Pays.of (n' := a * N * (q.isCall + x.acts.length)) (budget_upA (red_budget h code room _ _ N hC E pad x.s q)) fun r =>
    Nat.mul_le_mul_left _ ?_).mono (by grind))
  rw [List.length_append]
  refine Nat.add_le_add_right ?_ _
  cases q with
  | xof => exact Nat.le_refl 0
  | _ => exact Option.length_toList_le
theorem redF_pays (x : Shade) (p : Id) : Pays (RCmdA.cost c k) (fun r => a * N * r.2.acts.length) (redF code E pad x p)
    (2 * k + a * N * x.acts.length) := by
  unfold redF
  split
  · intro β f j H
    refine ⟨by simp only [RCmdA.cost]; omega, fun y => ?_⟩
    have e : 2 * k + a * N * x.acts.length + j - RCmdA.cost c k (.corrupt (party p)) = k + a * N * x.acts.length + j := by
      simp only [RCmdA.cost]; omega
    rw [e]
    match y with
    | .a _ => exact fun b => b.elim
    | .opened none => exact Pays.ret (Nat.le_add_left ..) β f j H
    | .opened (some y) =>
      dsimp only
      rw [Orc.bind_bind]
      refine ((budget_upA (budget_onto (budget_askR h E pad) (redoAll_budget (N := N) (fun e s i => ?_) _ _ _))).bind
        (m := k + (j + a * N * (x.acts.filter (·.1 ≠ p)).length)) fun v => ?_).mono ?_
      · obtain ⟨_, h1, h2⟩ := hC e
        exact (Lang.events_budget _ _ h2).mono (Nat.le_of_lt h1)
      · split
        · exact ⟨Nat.le_add_right .., fun _ => (H _).mono (by simp only [RCmdA.cost]; omega)⟩
        · exact (H _).mono (Nat.le_add_left ..)
      · rw [← acts_len x.acts p, Nat.mul_add, Nat.mul_assoc a N (actsOf x.acts p).length]; omega
  · exact .ret (Nat.le_add_left ..)
theorem via_budget {α : Type} (hk : 2 * k ≤ m) (A : AdvA (Cmd XQ) α) (q n : Nat) (hq : A.Budget (·.cost Cmd.isXof 0) q)
    (hn : A.Budget (·.cost Cmd.isCall 1) n) (x : Shade) :
    Budget (RCmdA.cost c k) (A.via (redA code room E pad) x) (a * q + (2 * a * N + m) * n + a * N * x.acts.length) := by
  refine Pays.via (ψ := fun x : Shade => a * N * x.acts.length) (fun s y => ?_) ((hq.scale a).add (hn.scale (2 * a * N + m))) x
  cases y with
  | base y =>
    rw [redA]
    split
    · exact Pays.map (redC_pays h hC s y)
    · exact .ret (Nat.le_add_left ..)
  | corrupt p => exact (redF_pays h hC s p).mono (by simp only [Adaptive.cost]; omega)
end
theorem costs_all : Costs RCmd.isHash 1 0 ∧ Costs RCmd.isRo 1 0 ∧ Costs RCmd.isMsg 0 2 ∧ Costs RCmd.isKeyed 0 1 :=
  have z := Nat.le_refl 0
  have o := Nat.le_refl 1
  have zo := Nat.zero_le 1
  ⟨⟨fun _ => o, fun _ => zo, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z, fun _ _ _ _ _ _ _ => (cmds_cost ..).1, fun _ _ _ => z⟩,
   ⟨fun _ => zo, fun _ => o, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z, fun _ _ _ _ _ _ _ => (cmds_cost ..).2.1, fun _ _ _ => z⟩,
   ⟨fun _ => z, fun _ => z, fun _ => Nat.le_succ 1, fun _ _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => Nat.le_refl 2,
      fun _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.1, fun _ _ _ => Nat.le_succ 1⟩,
   ⟨fun _ => z, fun _ => z, fun _ => zo, fun _ _ => zo, fun _ _ _ _ _ _ _ => o, fun _ => o,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.2, fun _ _ _ => zo⟩⟩
theorem padA_within (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) (W : Num → Com) {α : Type} (A : AdvA (Cmd XQ) α) {q n : Nat}
    (hq : A.Budget (·.cost Cmd.isXof 0) q) (hn : A.Budget (·.cost Cmd.isCall 1) n) (pad : Orc.Pad) :
    WithinA (fun E => A.via (redA code room E pad) { W := W, W0 := W }) (q + 2 ^ 32 * n) (q + 2 ^ 32 * n) (2 * n) n := fun _ =>
  ⟨(via_budget costs_all.1 hC (by omega) A q n hq hn _).mono (by simp only [List.length_nil]; omega),
   (via_budget costs_all.2.1 hC (by omega) A q n hq hn _).mono (by simp only [List.length_nil]; omega),
   (via_budget costs_all.2.2.1 hC (by omega) A q n hq hn _).mono (by simp only [List.length_nil]; omega),
   (via_budget costs_all.2.2.2 hC (by omega) A q n hq hn _).mono (by simp only [List.length_nil]; omega)⟩
end Threshold.Moulin
