import Potluck.Tight.Defs
import Potluck.Spec.TightStatement
/-! The reductions keep the forger's gates, so they lose no weight. -/
namespace Faest.Tight.Total
open Prog hiding pure bind
open Quantum
variable {C : Ctx} {S S' : Sig} {m d : Nat} {α β σ : Type}

theorem ofProg (p : Prog S α) : (QProg.ofProg p : QProg S m d α).Unitary := by
  induction p with
  | pure => trivial
  | unif _ _ ih | query _ _ ih => exact ih

theorem bind {p : QProg S m d α} {f : α → QProg S m d β} (h : p.Unitary) (hf : ∀ a, (f a).Unitary) : (p.bind f).Unitary := by
  induction p with
  | pure a => exact hf a
  | unif _ _ ih | query _ _ ih | measure _ _ ih => exact fun i => ih i (h i)
  | gate _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | qquery _ _ _ _ ih => exact ih h

theorem lift {p : QProg S m d α} (h : p.Unitary) (g : (q : S.Q) → Prog S' (S.R q)) : (p.lift g).Unitary := by
  induction p with
  | pure a => trivial
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i)
  | query _ _ ih => exact bind (ofProg _) fun r => ih r (h r)
  | gate _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | qquery _ _ _ _ ih => exact ih h

theorem simulate {p : QProg S m d α} (h : p.Unitary) (g : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov s) : (p.simulate g ov s).Unitary := by
  induction p generalizing s with
  | pure a => trivial
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i) s
  | query _ _ ih => exact bind (ofProg _) fun r => ih r.1 (h _) _
  | gate _ _ _ ih => exact ⟨h.1, ih h.2 s⟩
  | qquery _ _ _ _ ih => exact ih h s

theorem reflect_eq (ψ : QState (d + d)) : qnorm (applyGate reflect ψ) = qnorm ψ := by
  simp only [qnorm_eq]; rw [sum_join, sum_join]
  refine lsum_congr fun v _ => ?_
  simp only [reflect_join, Bool.false_eq_true, ite_false, ite_true]; grind

theorem watching {p : QProg C.PreSig C.P.M d α} (h : p.Unitary) (od pk cs s) : (watch C od pk cs p s).Unitary := by
  induction p generalizing s with
  | pure a => exact ⟨reflect_eq, fun _ => trivial⟩
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i) s
  | gate _ _ _ ih => exact ⟨fun ψ => by rw [qnorm_half, qnorm_half ψ, half_onRest, half_onRest, h.1, h.1], ih h.2 s⟩
  | qquery _ _ _ _ ih => exact ih h s
  | query q _ ih =>
    cases q with
    | ro q =>
      rw [watch]; intro y0 y1
      have : ∀ (c : Prop) [Decidable c] {a b : QProg C.O C.P.M (d + d) Bool}, a.Unitary → b.Unitary → (if c then a else b).Unitary :=
        fun c _ _ _ _ _ => by split <;> assumption
      exact this _ (ih _ (h _) s) fun _ => ih _ (h _) s
    | _ => simp only [watch]; exact bind (ofProg _) fun r => ih r.1 (h _) _

theorem tests {A : Family C d} (h : ∀ k pk, (A k pk).Unitary) (qp w l dc od) : (testing C A qp w l dc od).Unitary := by
  refine bind (ofProg _) fun kp => bind (ofProg _) fun cs => lift ?_ _
  unfold runAt runOn; split
  · trivial
  · exact ⟨reflect_eq, watching (h _ _) ..⟩

theorem norm_eq (H : Fn m) {p : QProg (RO m) m d α} (hp : p.Unitary) (ψ) : p.runK H ψ (fun _ χ => qnorm χ) = qnorm ψ := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => rw [QProg.runK_unif, avg_congr fun i => ih i (hp i) ψ, avg_const]
  | query q k ih => exact ih _ (hp _) ψ
  | gate U h k ih => rw [QProg.runK_gate, ih hp.2, hp.1]
  | measure b k ih => rw [QProg.runK_measure, ih _ (hp _), ih _ (hp _)]; exact qnorm_cut b ψ
  | qquery x put hk k ih => rw [QProg.runK_qquery, ih hp]; exact qnorm_put hk H ψ

theorem opposite {p : QProg S m d Bool} (h : p.Unitary) (g : (q : S.Q) → Prog (RO m) (S.R q)) :
    probQROM (p.lift g) + probQROM ((p.bind fun b => .pure (!b)).lift g) = qnorm (qinit d) := by
  have hp := lift h g
  rw [QProg.lift_bind]; generalize p.lift g = p at hp
  show _ + probQROM (p.bind fun b => .pure (!b)) = _
  obtain ⟨L, _, _, a, b⟩ := exists_list p (p.bind fun b => .pure (!b)) 0
  rw [probQROM_eq a, probQROM_eq b, E0, E0, ← Es_add]
  refine (Es_congr fun H => ?_).trans (Es_const L _ _)
  rw [run_bind, QProg.run, ← runK_add, ← norm_eq H hp]
  congr 1; funext a χ
  show b2r a * qnorm χ + b2r (!a) * qnorm χ = _
  cases a <;> simp [b2r]

theorem static {G : Group} (E : Static.Setup G) {A : Static.QuantumForger G} (h : ∀ pk l, (A.run pk l).Unitary) (pk) :
    ((Static.quantumReduction E A).run pk).Unitary :=
  bind (ofProg _) fun _ => bind (simulate (simulate (simulate (h ..) ..) ..) ..) fun _ => trivial

end Faest.Tight.Total
