import Target.PinGame
import Target.PermEnd
import Target.DirectStmt
import Signer.Test
/-! The numbers of the step to one oracle, and what the statements of security refuse. -/
namespace MlDsa.Target.Pin
open Skel Skel.Q Skel.Dist Classical Signer Level
open Params (k l τ γ₁ γ₂ β)
open Problems (Y advMLWE)

theorem terms : let c := all (2 ^ 64) (2 ^ 10) (2 ^ 64)
    zeta = max (γ₁ - β) (2 * γ₂ + 1 + 2 ^ 12 * τ) ∧ 2 * zeta < 8380417 ∧ 1 ≤ Params.factor ∧ Params.factor ≤ 81 / 40 ∧
    (∀ q r : Nat, loss q = (q + 2) / 2 ^ δ ∧ lossQ q = 5 * (2 * q + 1) ^ 2 / 2 ^ δ ∧
      lossD q r = loss q + (q + 1) * (q + r + 1) / FinSum.card Quant.Cnt.Key) ∧
    loss c ≤ 1 / 2 ^ lossBits ∧ lossQ c ≤ 1 / 2 ^ lossBitsQ ∧ lossD c c ≤ 1 / 2 ^ lossBitsD :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ => ⟨rfl, rfl, rfl⟩, by
    simp only [lossD, card_key]; decide +kernel⟩
variable {T : Turn} {U : Quant.QRed → Solver} {F : Rat} {X : Type} {run : X → Exec} {off : X → Cmd → Nat}
theorem counts {B : Signer.Red} (h : Std.Secure T F run off fun _ _ => B) :
    Reads (all 0 0 0) B.toRed ∧ ∀ A, (T B.solve A).Budget (fun _ => 1) (all 0 0 0 + 1) :=
  have w := (h false (.ret (0, [], [])) 0 0 0 trivial trivial trivial trivial).2 0
  ⟨w.2, w.1.2⟩
theorem countsP {run a} {B : Signer.Red} (h : Std.SecureP T F run off a fun _ _ _ => B) :
    Reads (all 0 0 0) B.toRed ∧ ∀ A, (T B.solve A).Budget (fun _ => 1) (all 0 0 0 + 1) :=
  have w := (h false (.ret (0, [], [])) 0 0 0 0 0 trivial trivial trivial trivial trivial (Nat.le_refl 0)).2 0
  ⟨w.2, w.1.2⟩
theorem countsQ (x : X) {B : Signer.QRed} (h : Std.SecureQ U F run off fun _ _ _ => B) :
    ReadsQ (all 0 0 0) B.toQRed ∧ (∀ A, ((U B.toQRed).run A).Budget (fun _ => 1) 1 (2 * all 0 0 0 + 1)) ∧
      ∀ M t, (B.dist M t).Budget (fun _ => 1) 1 (all 0 0 0) ∧ (B.short M).Budget (fun _ => 1) 1 (all 0 0 0) :=
  have w := (h false Join.unit (.ret (0, [], [])) x 0 0 0 1 (by decide) trivial trivial trivial trivial trivial).2 0
  ⟨w.1.2, w.1.1.2.2, fun M t => ⟨w.1.1.1 M t, w.2 M⟩⟩

theorem sums (B : Signer.Red) (e s) : Std.adv B e s + Problems.succSTM B.solve = B.adv s + e := by
  unfold Std.adv Red.adv
  grind
variable (d : Skel.Dist Bool)
theorem chance (O : XQ → Y) (o : Forgery) : pv O ind (.coin d .ret) ≤ pv O ind ((Signer.step
    (fun _ _ => .coin d fun b => .ret (if b then [.fault] else [])) {} .make).bind fun r => won false o r.2) := by
  simp only [Signer.step, Prog.map, Prog.bind, pv]
  rw [E_comm]
  refine E_mono _ fun b => ?_
  cases b
  · exact E_nonneg _ fun _ => Join.pv_nonneg O ind_nonneg _
  · rw [E_congr _ fun ξ => Join.pv_gives O (Signer.Test.fault_won O false o rfl) ind, E_const, Problems.PF.unifT_mass, Rat.one_mul]
theorem coin_val : Join.V (.coin d .ret) = d.Pr id := by simp [Join.V, Dist.Pr, Prog.run]
theorem faulty {B : Signer.Red} (a : advMLWE B.dist = 0) (b : succ zeta (T B.solve) = 0)
    (h : Std.Secure T F (fun (_ : Unit) _ _ => .coin d fun b => .ret (if b then [.fault] else [])) (fun _ _ => 0) fun _ _ => B) :
    d.Pr id ≤ 1 / 2 ^ 234 := by
  have w := (h false (.ask (.make, ()) fun _ => .ret (0, [], [])) 0 1 0 ⟨Nat.le_refl _, fun _ => trivial⟩
    ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩).1
  refine Rat.le_trans ?_ (Rat.le_trans w ?_)
  · rw [Signer.succ, Join.wins_eq, ← coin_val]
    refine Join.V_le fun O => Rat.le_trans (chance d O (0, [], [])) (le_of_eq' ?_)
    simp only [Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  · simp only [Std.adv, term, a, b, Rat.mul_zero, Bool.false_eq_true, if_false]
    decide +kernel
theorem faultyP {B : Signer.Red} (a : advMLWE B.dist = 0) (b : succ zeta (T B.solve) = 0)
    (h : Std.SecureP T F (fun _ (_ : Unit) _ _ => .coin d fun b => .ret (if b then [.fault] else [])) (fun _ _ => 0) Params.permCalls
      fun _ _ _ => B) : d.Pr id ≤ 1 / 2 ^ 234 := by
  have w := (h false (.ask (.inl (.make, ())) fun _ => .ret (0, [], [])) 0 1 0 0 0 ⟨Nat.le_refl _, fun _ => trivial⟩
    ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩
    fun _ => Nat.le_refl 0).1
  refine Rat.le_trans ?_ (Rat.le_trans w ?_)
  · refine Rat.le_trans (le_of_eq' ?_) (E_mono (f := fun _ => d.Pr id) _ fun π => Rat.le_trans ?_ (le_of_eq' (Sponge.run_pv _ ind _).symm))
    · rw [E_const, Sponge.perms_mass, Rat.one_mul]
    · refine Rat.le_trans (le_of_eq' (by simp [pv, Dist.Pr])) (Rat.le_trans (chance d (Sponge.sponge π) (0, [], [])) (le_of_eq' ?_))
      simp only [Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  · simp only [Std.adv, term, a, b, Rat.mul_zero, Bool.false_eq_true, if_false]
    decide +kernel
theorem faultyD {B : Signer.Red} {C} (a : advMLWE B.dist = 0) (b : succ zeta (direct C) = 0)
    (h : Std.Direct (fun (_ : Unit) _ _ => .coin d fun b => .ret (if b then [.fault] else [])) (fun _ _ => 0) (fun _ _ => B) fun _ _ => C) :
    d.Pr id ≤ 1 / 2 ^ 216 ∧ (∀ A, (direct C A).Budget (fun _ => 1) (all 0 0 0 + 2)) ∧
      ∀ M t, (C M t).Budget Skel.Reads.isRead (all 0 0 0) ∧ ∀ sb, (Skel.Reads.fix sb (C M t)).Budget (fun _ => 1) (all 0 0 0) := by
  have w := (h false (.ask (.make, ()) fun _ => .ret (0, [], [])) 0 1 0 ⟨Nat.le_refl _, fun _ => trivial⟩
    ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩).1
  refine ⟨Rat.le_trans ?_ (Rat.le_trans w ?_), (h false (.ret (0, [], [])) 0 0 0 trivial trivial trivial trivial).2 0⟩
  · rw [Signer.succ, Join.wins_eq, ← coin_val]
    refine Join.V_le fun O => Rat.le_trans (chance d O (0, [], [])) (le_of_eq' ?_)
    simp only [Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  · simp only [Std.adv, lossD, card_key, a, b, Bool.false_eq_true, if_false]
    decide +kernel
theorem faultyQ {B : Signer.QRed} (a : advMLWE B.den.dist = 0) (b : succ zeta (U B.toQRed).den = 0)
    (h : Std.SecureQ U F (fun (_ : Unit) _ _ => .coin d fun b => .ret (if b then [.fault] else [])) (fun _ _ => 0) fun _ _ _ => B) :
    d.Pr id ≤ 1 / 2 ^ 233 := by
  have w := (h false Join.unit (.ask (.make, ()) fun _ => .ret (0, [], [])) () 0 1 0 1 (by decide) (fun _ => trivial)
    ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩ ⟨Nat.le_refl _, fun _ => trivial⟩).1
  refine Rat.le_trans ?_ (Rat.le_trans w ?_)
  · rw [Signer.succ, Join.wins_eq, ← coin_val]
    refine Join.V_le fun O => Rat.le_trans (chance d O (0, [], [])) (le_of_eq' ?_)
    simp only [QP.den, Reg.pts, Join.unit, List.map, readAll, Signer.lift, Prog.mapQ, QP.born, Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  · simp only [Std.adv, termQ, a, b, Rat.mul_zero, Bool.false_eq_true, if_false]
    decide +kernel
end MlDsa.Target.Pin
