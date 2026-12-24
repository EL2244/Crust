import Adaptive.JBud
import SpongeJoin.LJRel
import SpongeJoin.JBudget
/-! What depends on ML-KEM or on the pad in Adaptive/JBud, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
open Threshold.Orc (budget_map)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {E : Env} {pad : Tbl} {c : RCmd K → Nat} {a m k N : Nat}

section
variable (h : Costs c a m) (hC : ∀ e, ∃ n, n < N ∧ (code e).cost = some n) {d : Cmd XQ → Nat}
  (hr : ∀ W U s q, Budget c (red code room W U E pad s q) (a * d q + (a * N + m) * q.isCall))
include hr in
theorem redC_pays (x : Shade) (q : Cmd XQ) : Pays (RCmdA.cost c k) (fun r => a * N * r.2.acts.length) (redC code room E pad x q)
    (a * d q + (2 * a * N + m) * q.isCall + a * N * x.acts.length) := by
  refine Pays.map ((Pays.of (n' := a * N * (q.isCall + x.acts.length)) (budget_upA (hr _ _ x.s q)) fun r =>
    Nat.mul_le_mul_left _ ?_).mono (by grind))
  rw [List.length_append]
  refine Nat.add_le_add_right ?_ _
  cases q with
  | xof => exact Nat.le_refl 0
  | _ => exact Option.length_toList_le
include h hC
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
include hr
theorem via_budget {α : Type} (hk : 2 * k ≤ m) (A : AdvA (Cmd XQ) α) (q n : Nat) (hq : A.Budget (·.cost d 0) q)
    (hn : A.Budget (·.cost Cmd.isCall 1) n) (x : Shade) :
    Budget (RCmdA.cost c k) (A.via (redA code room E pad) x) (a * q + (2 * a * N + m) * n + a * N * x.acts.length) := by
  refine Pays.via (ψ := fun x : Shade => a * N * x.acts.length) (fun s y => ?_) ((hq.scale a).add (hn.scale (2 * a * N + m))) x
  cases y with
  | base y =>
    rw [redA]
    split
    · exact Pays.map (redC_pays hr s y)
    · exact .ret (Nat.le_add_left ..)
  | corrupt p => exact (redF_pays h hC s p).mono (by simp only [Adaptive.cost]; omega)
end
end Threshold.Moulin.Ora
