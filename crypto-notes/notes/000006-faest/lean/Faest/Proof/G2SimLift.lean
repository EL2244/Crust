import Faest.Proof.G2SimW
import Faest.Proof.Events
/-! The simulated run commutes with `lift` and respects equivalence of bodies. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q))

theorem logged_lift (ro : Query → Prog S C.Ans) (q : Query) (st : St C) :
    (C.logged ro q st).lift g = C.logged (fun q => (ro q).lift g) q st := by
  unfold logged; split <;> simp

theorem run_lift {α : Type} (ro : Query → Prog S C.Ans) (p : Prog C.O α) (st : St C) :
    (C.run ro p st).lift g = C.run (fun q => (ro q).lift g) p st := by
  unfold run; rw [lift_simulate]; congr 1; funext q s; exact logged_lift g ro q s

theorem sampleUntil_lift (n : Nat) : (C.sampleUntil (S := S) n).lift g = C.sampleUntil n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sampleUntil, lift_bind, lift_bits]
    congr 1; funext a; split <;> simp [ih]

abbrev Body (C : Ctx) (S : Sig) := C.Mu → C.Chal → C.Ch1 → C.Ch2 → St C → Prog S (Transcript C × St C)

theorem simSign_lift (ro : Query → Prog S C.Ans) (pk : PK C.P) (body : Body C S) (msg rho) (st : St C) :
    (C.simSign ro pk body msg rho st).lift g =
      C.simSign (fun q => (ro q).lift g) pk (fun mu δ c1 c2 st => (body mu δ c1 c2 st).lift g) msg rho st := by
  simp only [simSign, bind_eq, pure_eq, lift_bind, run_lift]
  congr 1; funext r
  split
  · rfl
  · simp only [lift_bind, lift_bits, sampleUntil_lift, lift_pure]

theorem simRun_lift (ro : Query → Prog S C.Ans) (pk : PK C.P) (body : Body C S) (A : C.Forger) :
    (C.simRun ro pk body A).lift g =
      C.simRun (fun q => (ro q).lift g) pk (fun mu δ c1 c2 st => (body mu δ c1 c2 st).lift g) A := by
  simp only [simRun, bind_eq, pure_eq, lift_bind, run_lift, lift_pure, lift_simulate]
  congr 2
  funext q s
  cases q with
  | ro q => exact logged_lift g ro q s
  | sign m r => exact simSign_lift g ro pk body m r s

theorem simSign_equiv (ro : Query → Prog S C.Ans) (pk : PK C.P) {b b' : Body C S}
    (e : ∀ mu δ c1 c2 st, HEquiv (b mu δ c1 c2 st) (b' mu δ c1 c2 st)) (msg rho) (st : St C) :
    HEquiv (C.simSign ro pk b msg rho st) (C.simSign ro pk b' msg rho st) := by
  simp only [simSign, bind_eq, pure_eq]
  refine (HEquiv.refl _).bind fun r => ?_
  split
  · exact HEquiv.refl _
  · exact (HEquiv.refl _).bind fun _ => (HEquiv.refl _).bind fun _ => (HEquiv.refl _).bind fun _ =>
      (e _ _ _ _ _).bind fun _ => HEquiv.refl _

theorem simRun_equiv (ro : Query → Prog S C.Ans) (pk : PK C.P) {b b' : Body C S}
    (e : ∀ mu δ c1 c2 st, HEquiv (b mu δ c1 c2 st) (b' mu δ c1 c2 st)) (A : C.Forger) :
    HEquiv (C.simRun ro pk b A) (C.simRun ro pk b' A) := by
  simp only [simRun, bind_eq, pure_eq]
  refine (HEquiv.handlers (fun q s => ?_) _ _).bind fun _ => HEquiv.refl _
  cases q with
  | ro q => exact HEquiv.refl _
  | sign m r => exact simSign_equiv ro pk e m r s

theorem keyGen_lift : (C.keyGen (S := S)).lift g = C.keyGen := by
  simp [keyGen]

theorem wp_keyGen_bind {α : Type} (k : C.Key × PK C.P → Prog C.O α) (c f) :
    wp (C.keyGen.bind k) c f = (C.keyGen (S := Sig.empty)).expect fun kp => wp (k kp) c f := by
  simp only [keyGen, unif_bind, bind_assoc', pure_bind', wp_unif, wp_bind, wp_bits, expect_unif,
    expect_bind, expect_bits, expect_pure]

/-- Keys produced by `keyGen` are valid for their public key. -/
theorem keyGen_valid_g2 :
    All (fun kp => C.validKey kp.2 kp.1 = true) (C.keyGen (S := S)) := by
  intro t i j
  have ht := t.isLt
  simp only [pure_bind', all_pure, validKey, Bool.and_eq_true, beq_self_eq_true,
    and_true, BitVec.getLsbD_ofNat]
  generalize (BitVec.ofNat (C.P.lam - 2) i.val).toNat = a
  have h0 : (4 * a + t.val).testBit 0 = decide (t.val % 2 = 1) := by
    rw [Nat.testBit_zero]; congr 1; apply propext; omega
  have h1 : (4 * a + t.val).testBit 1 = decide (t.val / 2 % 2 = 1) := by
    rw [Nat.testBit_succ, Nat.testBit_zero]; congr 1; apply propext; omega
  rw [h0, h1]
  have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases this with e | e | e <;> simp [e]

end Ctx
end Faest
