import Faest.QProof.IcmForgeInjBody
import Faest.QProof.IcmForgeSim
/-! The adversary for A3, as a program that calls the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {d : Nat} {α : Type}

theorem qlift_ask {S : Sig} {m : Nat} (p : QProg S m d α) : p.lift (fun q => ask q) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.lift, ih]
  | query q k ih => simp only [QProg.lift, ih]; rfl
  | gate U h k ih => simp only [QProg.lift, ih]
  | measure b k ih => simp only [QProg.lift, ih]
  | qquery x put h k ih => simp only [QProg.lift, ih]

theorem inj_adv (hP : ParamsOK C.P) {F : (E : C.Ciph) → (C.withE E).QFam d (Bits × Bits)} {p qs}
    (hF : FamOK C F p qs) {fin} (hf : FinOK C fin) : ∃ B : C.QAdv C.O d (BitVec 128 × C.Mu × List (Nat × C.Com)),
    (∀ E, B.given E = (C.withE E).qInjAdv (F E) (fin _)) ∧ B.Calls p (p * p + C.work 0 qs + (qs + 3) * C.W) := by
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice (hF fun _ => false)
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice fun x : PK C.P × (Bits × Bits) × C.View => inj_fin hP hf x.1 x.2.1 x.2.2
  let R (pk : PK C.P) := simRunQ C (ask (S := C.O)) pk (fun _ _ => .pure ())
    (fun mu δ c1 c2 _ => qSimBodyO C pk mu δ c1 c2) (A pk) fun a v => t (pk, a, v)
  have e (E : C.Ciph) (pk : PK C.P) : QProg.given E (R pk) =
      (C.withE E).qSimRun (ask (S := C.O)) ((C.withE E).override fun _ => false) pk
        (fun mu δ c1 c2 => .pure ((C.withE E).qSimBody pk mu δ c1 c2)) (F E (fun _ => false) pk)
        (injFin (C.withE E) (fin _) pk) := by
    have := simRunQ_eq (C := C) (ro := ask (S := C.O)) (pk := pk) (outer := fun _ _ => .pure ())
      (inner := fun mu δ c1 c2 _ => qSimBodyO C pk mu δ c1 c2) E (fun q => ask q) (ro' := ask (S := C.O)) (fun _ => rfl)
      (body := fun mu δ c1 c2 => .pure ((C.withE E).qSimBody pk mu δ c1 c2))
      (fun mu δ c1 c2 => ⟨fun _ => (C.withE E).qSimBody pk mu δ c1 c2, rfl, fun _ => qSimBodyO_maps E ..⟩) (A pk)
      fun a v => t (pk, a, v)
    rw [qlift_ask, (hA _).1] at this
    simp only [(ht _).1] at this
    exact this
  have h (pk) : QProg.Calls (R pk) p (p * p + C.work 0 qs + (qs + 3) * C.W) :=
    calls_mono (simRunQ_calls (a := C.W) (nf := 3 * C.W) (fun mu δ c1 c2 _ => calls_qSimBodyO hP pk mu δ c1 c2)
      (hA pk).2.1 (hA pk).2.2 fun a v => (ht (pk, a, v)).2)
      (Nat.le_refl _) (by rw [Nat.add_mul, Nat.mul_comm qs]; omega)
  clear_value R
  refine ⟨.unif (2 ^ C.P.nx - 1) fun x => .unif (2 ^ C.P.ny - 1) fun y => R ⟨.ofNat _ x.val, .ofNat _ y.val⟩,
    fun E => ?_, fun _ _ => (h _).1, fun _ _ => (h _).2⟩
  rw [qInjAdv_eq]
  exact congrArg (QProg.unif _) (funext fun x => congrArg (QProg.unif _) (funext fun y => e E _))

end Faest.QI.Forge
