import Faest.QProof.SufDefsQ
import Faest.QProof.QCount
import Faest.QProof.QSanityExt
import Faest.QProof.QSanityNum
import Faest.QProof.HopCollA
import Faest.QProof.HopKey
import Faest.QProof.Run
/-! Small facts about the strong games. -/
namespace Faest
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {pk : PK C.P}

theorem atMost_finSuf {t : Tag} (pk r v) :
    AtMost (S := C.O) (hasTag t) (C.finSuf pk r v) (C.costVerify t + tg .H20 t) := by
  unfold finSuf
  simp only [bind_eq, pure_eq]
  exact (atMost_verifyBits ..).bind fun _ => (atMost_hash ..).map _

theorem noH3_finSuf : NoH3 (C.finSuf pk) := fun a v =>
  (atMost_finSuf (t := .H3) pk a v).mono (by simp [costVerify, costBody, costRec, tg])

theorem setFin_finSuf : SetFin (C.finSuf pk) := fun a v v' h => by
  have e : ∀ f, v.all f = v'.all f := fun f => Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, h])
  unfold finSuf; simp only [e]

theorem sm_runK {d α} (H : Fn C.P.M) (rho : Prog C.O C.Key) (k pk) (p : QProg C.WSig C.P.M d α)
    (s : List (Bits × Option Bits)) (ψ) (K : α × List Bits → QState d → Rat) :
    (p.simulate (C.qOracles rho k pk) (fun _ _ => none) (s.map (·.1))).runK H ψ K =
      (p.simulate (C.qSufOracles rho k pk) (fun _ _ => none) s).runK H ψ fun r => K (r.1, r.2.map (·.1)) := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif n kk ih => exact avg_congr fun i => ih i s ψ
  | gate U _ kk ih => exact ih s _
  | measure b kk ih => simp only [QProg.simulate, QProg.runK, ih]
  | qquery x put _ kk ih => exact ih s _
  | query x kk ih =>
    simp only [QProg.simulate, HC.runK_bind, HC.runK_ofProg]
    cases x with
    | ro x => exact ih _ s ψ
    | sign msg =>
      simp only [qOracles, qSufOracles, HC.ev_bind]
      exact congrArg _ (funext fun ρ => congrArg _ (funext fun σ => ih _ ((msg, _) :: s) ψ))

theorem sm_le (rho : Prog C.O C.Key) (A : C.QForger) (k pk) :
    probQROM (C.qEufWith rho A k pk) ≤ probQROM (C.qSufWith rho A k pk) := by
  refine probQROM_mono fun H => ?_
  have e := sm_runK H rho k pk (A.run pk) [] (qinit _)
  simp only [List.map_nil] at e
  simp only [qEufWith, qSufWith, QProg.run, HC.runK_bind, e, bind_eq, pure_eq, HC.runK_ofProg, HC.ev_bind]
  refine Faest.runK_mono H _ (fun r χ => HC.ev_mono H _ fun ok => ?_) _
  show b2r _ * _ ≤ b2r _ * _
  refine Rat.mul_le_mul_of_nonneg_right ?_ (HC.qnorm_nn χ)
  by_cases h : (r.1.1, some r.1.2) ∈ r.2
  · have : r.1.1 ∈ r.2.map (·.1) := List.mem_map.2 ⟨_, h, rfl⟩
    simp [h, this]
  · cases ok <;> cases (r.2.map (·.1)).contains r.1.1 <;> simp [h, b2r] <;> decide +kernel

theorem sm_oracles (det k) (pk : PK C.P) : C.qSufOracles (C.pickRho det) k pk = C.wireOracles det k pk := by
  funext x s
  cases x with
  | ro q => rfl
  | sign msg => simp only [qSufOracles, wireOracles, signBits, bind_eq, pure_eq, bind_assoc', pure_bind']

theorem sm_game (A : C.WForger) (det : Bool) :
    probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) =>
      C.qSufWith (C.pickRho det) ⟨1, fun pk => .ofProg (A pk)⟩ k pk) = C.advSUFWire det A := by
  have e : ∀ k pk, C.qSufWith (C.pickRho det) ⟨1, fun pk => .ofProg (A pk)⟩ k pk = QProg.ofProg
      (((A pk).simulate (C.wireOracles det k pk) []).bind fun r =>
        (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !r.2.contains (r.1.1, some r.1.2))) := by
    intro k pk
    simp only [qSufWith, ext_ofProg_simulate, sm_oracles]
    exact ext_ofProg_bind _ _
  unfold advSUFWire
  simp only [e]
  rw [ext_ofProg_bind]
  exact probQROM_ofProg _

theorem sm_spr (B) : C.advQSPR (d := 1) (.ofProg B) = C.advSPR B := by
  unfold advQSPR advSPR
  rw [ext_ofProg_simulate, ext_ofProg_bind]
  exact probQROM_ofProg _

theorem qSufExtends : QSufExtends := fun C =>
  ⟨fun A => ⟨by
      unfold advQEUF advQSUF; rw [hk_keyGen, hk_keyGen]; exact expect_mono _ fun _ => sm_le _ A _ _,
    fun ρ => by
      unfold advQEUFDet advQSUFDet; rw [hk_keyGen, hk_keyGen]; exact expect_mono _ fun _ => sm_le _ A _ _,
    by
      unfold advQEUFSecret advQSUFSecret; rw [hk_keyGen, hk_keyGen]
      refine expect_mono _ fun kp => ?_
      exact (hk_bits _ _).symm ▸ (hk_bits _ _).symm ▸ avg_mono fun ρ => sm_le _ A _ _⟩,
   sm_spr, fun A => ⟨sm_game A false, sm_game A true⟩⟩

end Faest
