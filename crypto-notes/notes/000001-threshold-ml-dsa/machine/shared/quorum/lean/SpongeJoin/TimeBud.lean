import Adaptive.TBud
import SpongeJoin.TimeDef
import SpongeJoin.LJBud
/-! The budgets of the reduction behind the clock. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC Fields MM Spec Classical
open Threshold.Orc (budget_map)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {E : Env} {pad : Tbl} {c : RCmd K → Nat} {a m k N : Nat}
  {C : Clock}
theorem inner_cost {σ : Type} {d : Cmd XQ → Nat} (hd : ∀ p e o x y i s, d (.start p e o x y i s) = 0) {w : World σ} {t y v v'}
    (e : inner C w t y = some v) (e' : y.cmd = some v') : d v' = d v := by
  cases y <;> cases e'
  cases v' with
  | call h en inp msg =>
    simp only [inner] at e
    split at e
    · split at e <;> cases e
      rfl
    · cases e
  | start => cases e; rw [hd, hd]
  | _ => cases e; rfl
section
variable (h : Costs c a m) (hC : ∀ e, ∃ n, n < N ∧ (code e).cost = some n) {d : Cmd XQ → Nat}
  (hr : ∀ W U s q, Budget c (red code room W U E pad s q) (a * d q + (a * N + m) * q.isCall))
include hr in
theorem redC_paysT (x : Shade) (q : Cmd XQ) : Pays (CCmdA.cost c k) (fun r => a * N * r.2.acts.length) (belowA (redC code room E pad x q))
    (a * d q + (2 * a * N + m) * q.isCall + a * N * x.acts.length) := by
  rw [redC, belowA_map]
  refine Pays.map ((Pays.of (n' := a * N * (q.isCall + x.acts.length))
    (budget_belowA (budget_upA (hr _ _ x.s q))) fun r => Nat.mul_le_mul_left _ ?_).mono (by grind))
  rw [List.length_append]
  refine Nat.add_le_add_right ?_ _
  cases q with
  | xof => exact Nat.le_refl 0
  | _ => exact Option.length_toList_le
include h hC
theorem redF_paysT (x : Shade) (p : Id) : Pays (CCmdA.cost c k) (fun r => a * N * r.2.acts.length) (belowA (redF code E pad x p))
    (2 * k + a * N * x.acts.length) := by
  unfold redF
  split
  · intro β f j H
    refine ⟨by simp only [CCmdA.cost]; omega, fun y => ?_⟩
    have e : 2 * k + a * N * x.acts.length + j - CCmdA.cost c k (.corrupt (party p)) = k + a * N * x.acts.length + j := by simp only [CCmdA.cost]; omega
    rw [e]
    match y with
    | .a _ => exact fun b => b.elim
    | .opened none => exact Pays.ret (Nat.le_add_left ..) β f j H
    | .opened (some y) =>
      dsimp only
      rw [belowA_bind, Orc.bind_bind]
      refine ((budget_belowA (budget_upA (budget_onto (budget_askR h E pad) (redoAll_budget (N := N) (fun e s i => ?_) _ _ _)))).bind
        (m := k + (j + a * N * (x.acts.filter (·.1 ≠ p)).length)) fun v => ?_).mono ?_
      · obtain ⟨_, h1, h2⟩ := hC e
        exact (Lang.events_budget _ _ h2).mono (Nat.le_of_lt h1)
      · split
        · exact ⟨Nat.le_add_right .., fun _ => (H _).mono (by simp only [CCmdA.cost]; omega)⟩
        · exact (H _).mono (Nat.le_add_left ..)
      · rw [← acts_len x.acts p, Nat.mul_add, Nat.mul_assoc a N (actsOf x.acts p).length]; omega
  · exact .ret (Nat.le_add_left ..)
include hr
theorem via_budgetT {α : Type} (hd : ∀ p e o x y i s, d (.start p e o x y i s) = 0) (hk : 2 * k ≤ m)
    (A : AdvA (Timed XQ) α) (q n : Nat) (hq : A.Budget ((overT (σ := Bytes × Nat) C).cost d 0) q)
    (hn : A.Budget ((overT (σ := Bytes × Nat) C).cost Cmd.isCall 1) n) (x : Shade × Time) :
    Budget (CCmdA.cost c k) (A.via (redTA code room C E pad) x) (a * q + (2 * a * N + m) * n + a * N * x.1.acts.length) := by
  refine Pays.via (ψ := fun x : Shade × Time => a * N * x.1.acts.length) (fun s y => ?_) ((hq.scale a).add (hn.scale (2 * a * N + m))) x
  cases y with
  | base y =>
    rw [redTA]
    split
    · refine Pays.map ?_
      unfold redTC
      split
      · exact fun β f j H => ⟨Nat.zero_le _, fun _ => (H _).mono (by simp only [CCmdA.cost, CCmd.cost]; omega)⟩
      · next v e =>
        obtain ⟨v', e1, -, -, e3, -⟩ := (overT C).alike _ _ _ _ e
        have e2 := inner_cost hd e e1
        simp only [Over.cost, Adaptive.cost, e1, Option.map_some, Option.getD_some, e2, e3]
        exact Pays.map (redC_paysT hr s.1 v)
    · exact .ret (Nat.le_add_left ..)
  | corrupt p => exact Pays.map ((redF_paysT h hC s.1 p).mono (by simp only [Over.cost, Adaptive.cost]; omega))
end
end Threshold.Moulin.Ora
