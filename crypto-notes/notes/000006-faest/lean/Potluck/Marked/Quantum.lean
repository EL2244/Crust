import Potluck.Marked.Main
import Faest.QProof.Run
import Faest.Proof.CSMain
/-! The marked-key hybrid for a quantum test `T` of one presignature. -/
namespace Faest.Quantum.Marked
open Ctx Enum
open Prog hiding pure bind
variable {C : Ctx} {d : Nat} {α : Type}

theorem probQROM_scale {m} {p p' : QProg (RO m) m d Bool} {c e : Rat}
    (h : ∀ H, p.run H (qinit d) b2r ≤ c * p'.run H (qinit d) b2r + e) : probQROM p ≤ c * probQROM p' + e := by
  obtain ⟨L, -, -, h1, h2⟩ := exists_list p p' 0
  rw [probQROM_eq h1, probQROM_eq h2]
  refine Rat.le_trans (Es_mono h) ?_
  rw [Es_add, Es_mul_left, Es_const]; exact Rat.le_refl

theorem qlift_real (κ) (p : QProg C.O C.P.M d α) : (p.lift (S := C.O) C.prpRO).lift (C.qPrpRealOracle κ) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (QProg.unif n) (funext ih)
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | gate U h k ih => exact congrArg (QProg.gate U h) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put h k ih => exact congrArg (QProg.qquery x put h) ih

theorem qsim_ideal (p : QProg C.O C.P.M d α) (t) :
    (p.lift (S := C.O) C.prpRO).simulate C.qPrpIdealOracle (fun _ _ => none) t = p.bind fun a => .pure (a, t) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (QProg.unif n) (funext ih)
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | gate U h k ih => exact congrArg (QProg.gate U h) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put h k ih => exact congrArg (QProg.qquery x put h) ih

theorem keyGen_prp : C.keyGen = (C.keyGen (S := C.O)).lift (S := C.O) C.prpRO := rfl

theorem marked_hop_abstract (hP : ParamsOK C.P) (hM : OK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective)
    (T : C.Key → PK C.P → C.Pub × Vector C.K 7 → QProg C.O C.P.M d Bool) {N : Rat}
    (hN : ∀ H k pk pub, lsum elems (fun a => (T k pk (pub, a)).run H (qinit d) b2r) ≤ N) :
    probQROM ((QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (C.freshPresig kp.1 kp.2)).bind fun p =>
      T kp.1 kp.2 (p.pub, p.a)) ≤
    51 / 50 * (sumTo C.nMarked (fun J => C.advQPRP (1 / 2 ^ 14) ((QProg.ofProg C.keyGen).bind fun kp =>
      (QProg.ofProg (C.markedPresig J kp.1 kp.2)).bind fun x => (T kp.1 kp.2 x).lift (S := C.O) C.prpRO))
      + N / 2 ^ (5 * C.P.lam)) := by
  let G (J) := (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (hybrid C J kp.1 kp.2)).bind (T kp.1 kp.2)
  let B (J) := (QProg.ofProg C.keyGen).bind fun kp =>
    (QProg.ofProg (C.markedPresig J kp.1 kp.2)).bind fun x => (T kp.1 kp.2 x).lift (S := C.O) C.prpRO
  have nn (H k pk x) : 0 ≤ (T k pk x).run H (qinit d) b2r := (run_QF H _ b2r_range).nonneg _
  have real (J) (hJ : J < C.nMarked) : C.qPrpReal (B J) = probQROM (G J) := probQROM_congr fun H => by
    simp only [B, G, keyGen_prp, QProg.lift_bind, QProg.lift_ofProg, lift_real, qlift_real, run_bind, runK_ofProg, ev_bits]
    rw [← ev_avg]
    simp only [marked_real hP hM hJ]
  have ideal (J) (hJ : J < C.nMarked) : C.qPrpIdeal (B J) ≤ gamma * probQROM (G (J + 1)) := by
    rw [← Rat.add_zero (gamma * _)]
    refine probQROM_scale fun H => ?_
    simp only [B, G, keyGen_prp, QProg.simulate_bind, QProg.simulate_ofProg, sim_ideal, qsim_ideal, QProg.bind_assoc,
      QProg.pure_bind, QProg.bind_pure]
    simp only [run_bind, runK_ofProg, ev_bind, ev_pure, Rat.add_zero]
    rw [← ev_mul_left]
    refine ev_mono _ _ fun kp => ?_
    have h := marked_ideal hM hJ H kp.1 kp.2 (nn H kp.1 kp.2)
    with_reducible exact h
  have last : probQROM (G C.nMarked) ≤ 0 * probQROM (G 0) + N / 2 ^ (5 * C.P.lam) := probQROM_scale fun H => by
    simp only [G, run_bind, runK_ofProg, Rat.zero_mul, Rat.zero_add]
    exact ev_le _ _ fun kp => hybrid_last hP hM hT hW H _ _ (nn H _ _) (hN H _ _)
  rw [probQROM_congr (p' := G 0) fun H => by simp only [G, run_bind, runK_ofProg, hybrid_zero hP hM]]
  have hadv (J) : 0 ≤ C.advQPRP (1 / 2 ^ 14) (B J) := by unfold advQPRP; grind
  have h := chain_le (P := fun J => probQROM (G J)) (c := (1 + 1 / 2 ^ 14) * gamma) (by decide +kernel) hadv C.nMarked
    fun J hJ => by rw [← real J hJ]; exact le_of_adv (by decide +kernel) gamma_range.1 (ideal J hJ)
  refine Rat.le_trans h (mul_le_mul' (factor_le hM.count.2.1).1 ?_
    (Rat.add_nonneg (probQROM_nonneg _) (sumTo_nonneg hadv _)) (by decide +kernel))
  rw [Rat.zero_mul, Rat.zero_add] at last
  rw [Rat.add_comm]; exact Rat.add_le_add_left.2 last

end Faest.Quantum.Marked
