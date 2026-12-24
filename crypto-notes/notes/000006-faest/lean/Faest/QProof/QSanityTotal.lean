import Faest.QProof.Run
import Faest.Spec.QStatement
namespace Faest
variable {m d : Nat} {α : Type}

theorem runK_norm_eq (H : Fn m) {p : QProg (RO m) m d α} (hp : p.Unitary) (ψ) :
    p.runK H ψ (fun _ χ => qnorm χ) = qnorm ψ := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => rw [QProg.runK_unif, avg_congr fun i => ih i (hp i) ψ, avg_const]
  | query q k ih => exact ih _ (hp _) ψ
  | gate U h k ih => rw [QProg.runK_gate, ih hp.2, hp.1]
  | measure b k ih => rw [QProg.runK_measure, ih _ (hp _), ih _ (hp _)]; exact qnorm_cut b ψ
  | qquery x put hk k ih => rw [QProg.runK_qquery, ih hp]; exact qnorm_put hk H ψ

theorem qTotal : QTotal := fun m d p hp => by
  obtain ⟨L, _, _, a, b⟩ := exists_list p (p.bind fun b => .pure (!b)) 0
  rw [probQROM_eq a, probQROM_eq b, E0, E0, ← Es_add]
  refine (Es_congr fun H => ?_).trans (Es_const L 1 _)
  rw [run_bind, QProg.run, ← runK_add]
  have e : (fun (a : Bool) (χ : QState (d + 1)) => b2r a * qnorm χ +
      (QProg.pure (!a) : QProg (RO m) m (d + 1) Bool).run H χ b2r) = fun _ χ => qnorm χ := by
    funext a χ
    show b2r a * qnorm χ + b2r (!a) * qnorm χ = _
    cases a <;> simp [b2r]
  rw [e, runK_norm_eq H hp]
  rw [qnorm_eq, List.finRange_succ]
  simp [lsum_map, qinit, Fin.succ_ne_zero, lsum_zero]

end Faest
