import Faest.QProof.IcmForgeBase
import Faest.QProof.QSanityExt
import Faest.QProof.Concrete
import Faest.Proof.IdealForgeSane
/-! The games of `QLevelsIdeal` can be won, and its hypotheses can be met. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {d : Nat} {α : Type}

theorem sim_noSign (rho rho' : Prog C.O C.Key) (k pk) {p : Prog C.WSig α} (h : p.AtMost WQ.isSign 0) (s) :
    p.simulate (C.qOracles rho k pk) s = p.simulate (C.qOracles rho' k pk) s := by
  induction p generalizing s with
  | pure a => rfl
  | unif n g ih => simp only [Prog.simulate]; congr 1; funext i; exact ih i (h i) s
  | query q g ih =>
    cases q with
    | ro q => simp only [Prog.simulate, qOracles]; congr 1; funext r; exact ih r.1 (h r.1) r.2
    | sign m => exact absurd h.1 (by decide)

theorem secret_eq {A : C.WForger} (h : ∀ pk, (A pk).AtMost WQ.isSign 0) :
    C.advQEUFSecret ⟨1, fun pk => .ofProg (A pk)⟩ = C.advQEUFDet 0 ⟨1, fun pk => .ofProg (A pk)⟩ := by
  unfold advQEUFSecret advQEUFDet
  rw [probQROM_keyGen, probQROM_keyGen]
  congr 1; funext kp
  show probQROM ((QProg.ofProg (bits _)).bind _) = _
  rw [probQROM_bits, avg_congr (g := fun _ => probQROM (C.qEufWith (.pure 0) ⟨1, fun pk => .ofProg (A pk)⟩ kp.1 kp.2)),
    avg_const]
  intro ρ
  simp only [qEufWith, ext_ofProg_simulate, sim_noSign (.pure ρ) (.pure 0) kp.1 kp.2 (h kp.2)]

noncomputable def winnerQ (C : Ctx) : C.QIForger := ⟨1, fun pk => .ofProg (upQ (Ideal.Sane.winner C pk))⟩

theorem given_winnerQ (E : C.Ciph) :
    (winnerQ C).given E = ⟨1, fun pk => .ofProg ((C.withE E).wireForger pk)⟩ := by
  rw [← Ideal.Sane.given_winner]
  exact congrArg (QForger.mk 1) (funext fun pk => given_upQ _ E)

theorem winnerQ_bounded {Q t} (h : C.IBounded (Ideal.Sane.winner C) Q 0 t) (ht : t ≤ Q) : (winnerQ C).Bounded Q 0 := fun pk => by
  refine ⟨fun g => QProg.atMost_ofProg (AtMost.lift (S := C.WSig.cipher C.P.lam 128) (fun q => ?_)
      (((h pk).1 g).mono (by cases g <;> exact Nat.le_refl _))),
    asks_upQ (h pk).2.1, calls_mono (calls_upQ (h pk).2.2) (Nat.zero_le _)
      (Nat.le_trans ht (Nat.le_trans (Nat.le_mul_self _) (Nat.le_add_right ..)))⟩
  cases q <;> exact atMost_ask (S := C.WSig.qcipher C.P.lam 128 1) _

theorem prob_false {m} {p : QProg (RO m) m d Bool} (h : ∀ H, p.AllH H (· = false)) : probQROM p ≤ 0 := by
  obtain ⟨N, hN⟩ := probQROM_large p
  obtain ⟨L, _, hL⟩ := exists_covers N
  rw [hN L hL]
  refine Es_le fun H => ?_
  unfold QProg.run
  rw [runK_congr_on (h H) (K' := fun _ _ => 0) fun a ψ e => by subst e; exact Rat.zero_mul _, runK_zero]
  exact Rat.le_refl

/-- A family whose members end at once with an output that the test refuses. -/
theorem prg_zero {η : Rat} (hη : 0 ≤ η) {F : C.QFam d α} {fin : C.Final α}
    (h : ∀ sel pk H ov, (C.qSimGame ov pk (F sel pk) (fin pk)).AllH H (· = false)) :
    C.advQPrg η (C.qPrgAdv F fin) = 0 := by
  have a : probQROM ((QProg.ofProg C.keyGen).bind fun (_, pk) => C.qPrgAdv F fin pk) ≤ 0 :=
    prob_false fun H => QProg.allH_bind.2 (QProg.allH_of_forall (fun kp => fun s =>
      QProg.allH_bind.2 (QProg.allH_of_forall (fun _ => QProg.allH_bind.2 (QProg.allH_of_forall
        (fun _ => h _ _ H _) _)) _)) _)
  have b := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) (probQROM_nonneg ((QProg.ofProg (bits _)).bind fun x =>
    (QProg.ofProg (bits _)).bind fun y => C.qPrgAdv F fin ⟨x, y⟩))
  unfold advQPrg
  exact Rat.max_def .. ▸ (by split <;> grind)

theorem allH_qrun {H ov st} {P : α → Prop} {p : Prog C.O α} (h : All P p) :
    (C.qrun (ask (S := C.O)) ov st p).AllH H P := by
  refine All.allH ?_ H
  induction p with
  | pure a => exact h
  | unif n g ih => exact fun i => ih i (h i)
  | query q g ih => exact all_bind.2 (all_of_forall (fun r => ih r (h r)) _)

theorem verify_nil (h : C.P.sigLen ≠ 0) (pk msg) : C.verifyBits pk msg [] = .pure false := by
  unfold verifyBits Signature.parse
  rw [ite_eq_right fun e => h e.symm]

theorem fin_nil (h : C.P.sigLen ≠ 0) (pk v) :
    All (· = false) (C.finEuf pk ([], []) v) ∧ All (· = false) (C.finSuf pk ([], []) v) := by
  unfold finEuf finSuf
  simp only [verify_nil h, bind_eq, pure_eq, pure_bind']
  exact ⟨all_bind.2 (all_of_forall (fun _ => rfl) _), all_bind.2 (all_of_forall (fun _ => rfl) _)⟩

theorem qLevelsIdealSane : QLevelsIdealSane := by
  intro s T b hT
  have hC := faest_OK s T b hT
  refine ⟨⟨winnerQ _, winnerQ_bounded (Ideal.Sane.winner_bounded hC.params fun t => ?_) ?_, fun adv ha => ?_⟩,
    ⟨0, fun _ => .pure ([], [])⟩, fun _ => ⟨fun _ => trivial, trivial, trivial, trivial⟩, fun η hη => ⟨?_, ?_⟩⟩
  · have h1 : (faest s T b).P.tau + 1 ≤ 2 ^ 32 := by
      show s.params.tau + 1 ≤ _; clear hC hT T; cases s <;> decide
    have h2 : 2 * (faest s T b).P.nmult ≤ 2 ^ 32 := by
      show 2 * s.params.nmult ≤ _; clear h1 hC hT T; cases s <;> decide
    cases t <;> simp only [signCost] <;> omega
  · show (faest s (tab0 _) false).W ≤ _
    clear hC hT T; cases s <;> decide +kernel
  · rw [pAdm_eq]
    refine le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E _ => ?_
    have w := fun det => (wireForger_wins (Ideal.Forge.ok_withE hC E) det).1
    have x := qExtends ((faest s T b).withE E) (Ctx.wireForger _) (fun _ => 0) 0
    rw [given_winnerQ]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have y := (qSufExtends ((faest s T b).withE E)).1 ⟨1, fun pk => .ofProg (Ctx.wireForger _ pk)⟩
    have a1 := Rat.le_trans (w false) (Std.le_of_eq x.1.symm)
    have a2 := Rat.le_trans (w true) (Std.le_of_eq x.2.1.symm)
    have a3 := Rat.le_trans a2 (Std.le_of_eq (secret_eq fun pk => (wireForger_bounded pk).2).symm)
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact Rat.le_trans a1 y.1
    · exact Rat.le_trans a2 (y.2.1 0)
    · exact Rat.le_trans a3 y.2.2
  · have hl : (faest s T b).P.sigLen ≠ 0 := by unfold Params.sigLen; omega
    intro F hF fin hf
    refine Eq.trans (congrArg icm (funext fun E => prg_zero hη fun sel pk H ov => ?_)) Ideal.Forge.icm_zero
    have := fin_nil (C := (faest s T b).withE E) hl pk []
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF hf
    rcases hF with rfl | rfl | rfl <;> rcases hf with rfl | rfl <;>
      first | exact QProg.allH_ofProg.2 (allH_qrun this.1) | exact QProg.allH_ofProg.2 (allH_qrun this.2)
  · intro n F hF
    refine Eq.trans (congrArg icm (funext fun E => prg_zero hη fun sel pk H ov => ?_)) Ideal.Forge.icm_zero
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact fun _ => rfl
    · exact rfl

end Faest.QI.Forge
