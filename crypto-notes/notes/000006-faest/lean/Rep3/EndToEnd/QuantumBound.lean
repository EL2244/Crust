import Rep3.EndToEnd.QuantumActs
import Rep3.EndToEnd.Count
import Potluck.Static.Checks
/-! The bound for quantum adversaries, from the three classical steps. -/
namespace Faest.Rep3.E2E.QLift
open Prog hiding pure bind
open Faest.Quantum.Lift (dequantise count_sim count_union)
variable (D : Scenario) (M : Simulation D.C) {A : QuantumAdversary D.C} {qh qr qs : Nat}

theorem bounded (h : A.Bounded qh qr qs) : Static.QuantumBounded (D.quantumForger M A) { D.budget qr qs with hash := fun _ => qh } := by
  intro pk l
  have c := forger_bounded D M (A := fun s => shadow (A.run s)) (fun s => ⟨shadow_atMost.2 (h s).2.1, shadow_atMost.2 (h s).2.2⟩) pk l
  simp only [← shadow_forger, shadow_atMost] at c
  refine ⟨fun t => count_union (c₁ := fun _ => false) (n₁ := qh) (n₂ := 0) ?_ (c.1 t) fun _ => .inr, c.2⟩
  exact QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_false _ _)) fun _ => (count_sim (fun _ _ => atMost_false _ _) ((h _).1 t) _).map _

theorem apply_static {P} (t : Static.ForAllQuantumSetups P) (h : D.Standard) {B q} (hB : Static.QuantumBounded B q) : P (trio D.C) D.setup B q := by
  obtain ⟨s, T, x, e, l⟩ := h
  obtain ⟨C, _, _, _, _, _, _, _, _, _, c, _⟩ := D
  obtain rfl : C = _ := e
  refine t s T x 3 2 1 false (by rw [l]; decide) _ (by cases c <;> simp [Scenario.setup]) (fun sid => ?_) B q hB
  dsimp only [Scenario.setup]; split
  · exact (Static.codesAreSafe s T x 3 2 1 false).2
  · exact (Static.codesAreSafe s T x 3 2 1 false).1

theorem ctr_le {x u b η : Rat} (hη : 0 ≤ η) (h : u ≤ b) : x ≤ max 0 (x - (1 + η) * u) + (1 + η) * b := by
  have := Rat.mul_le_mul_of_nonneg_left h (c := 1 + η) (by grind)
  rw [Rat.max_def]; split <;> grind

theorem scale {w u g r : Rat} {p q : Nat} (w0 : 0 ≤ w) (w1 : w ≤ 1) (h1 : u ≤ g + ((p + 1 : Nat) : Rat) * (170 / 2 ^ 128))
    (h2 : w * g ≤ r + ((3 * p + q : Nat) : Rat) / 2 ^ 128) : w * u ≤ r + ((173 * (p + 1) + q : Nat) : Rat) / 2 ^ 128 := by
  have a := Rat.mul_le_mul_of_nonneg_left h1 w0
  have b := Rat.mul_le_mul_of_nonneg_right w1 (Rat.natCast_nonneg (a := p + 1))
  simp only [Rat.natCast_add, Rat.natCast_mul] at a b h2 ⊢
  clear h1; grind

theorem composes (h : D.Standard) (h1 : D.CtrStep M) (h2 : D.HybridStep M) (h3 : D.StaticStep M) (hr : D.Realised M (170 / 2 ^ 128))
    (hA : A.Bounded qh qr qs) (strong) {η} (hη : 0 ≤ η) : D.quantumAdvantage strong A ≤ D.quantumBound M strong A qr η := by
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
  have acts := fun s => (hB s).1
  rw [advantage_eq D acts, h1 (fun job pk p => (hr job pk p).reads), ← distinguisher_eq D M acts]
  refine ctr_le hη ?_
  rw [distinguisher_eq D M acts]
  refine scale (qnorm_nonneg _) (qnorm_init_le _)
    (Rat.le_trans (h2 _ (by decide +kernel) hr strong B) (Rat.add_le_add_right.2 (h3 strong B))) ?_
  have l : (2 : Rat) ^ D.C.P.lam = 2 ^ 128 := by obtain ⟨s, T, x, e, l⟩ := h; rw [e, ← l]; rfl
  rw [← forger_eq D M acts, ← l]
  exact apply_static D Static.qToPre h (bounded D M hA) D.H D.prf strong

end QLift
open QLift Prog

theorem quantumExtends : QuantumExtends := fun D A => by
  intro Q
  have acts (s) : Faest.Quantum.Lift.Acts D.H (·.2 = []) (qinit Q.d) (Q.run s) (A s) := acts_ofProg _
  have one : qnorm (qinit Q.d) = 1 := ext_qnorm_init
  refine ⟨fun _ _ h s => ⟨fun _ => QProg.atMost_ofProg (atMost_false _ _), QProg.atMost_ofProg (h s).1, QProg.atMost_ofProg (h s).2⟩,
    fun strong => ?_, fun M strong η => ?_, fun M pk l => ?_⟩
  · rw [advantage_eq D acts, one, Rat.one_mul]
  · rw [quantumAdvCtr, distinguisher_eq D M acts, distinguisher_eq D M acts, one, Rat.one_mul, Rat.one_mul, advCtr]
  · simp only [Scenario.quantumForger, Scenario.forger, Q, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]

end Faest.Rep3.E2E
