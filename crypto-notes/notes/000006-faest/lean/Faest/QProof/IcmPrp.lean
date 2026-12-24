import Faest.QProof.IcmAvg
import Faest.QProof.IcmCipher
import Faest.Proof.IdealPrp
/-! Single-key PRP security of the ideal cipher against quantum adversaries. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {d : Nat} {H : Fn C.P.M}

def prpWith (C : Ctx) (π : Block → Block) : (q : QPrpQ) → Prog C.O (C.QPrpSig.R q)
  | .ro q => ask (S := C.O) q
  | .prp x => .pure (π x)

noncomputable def prpVal (H : Fn C.P.M) (B : C.QAdv C.QPrpSig d Bool) (π : Block → Block) (E : C.Ciph) : Rat :=
  runC H (flat H (prpWith C π)) (ans E) (ans E) B () (qinit d) Kb

theorem fix_noOracle {α : Type} {m : Nat} {g : (q : (RO m).Q) → Prog Sig.empty ((RO m).R q)} (p : Prog Sig.empty α) :
    p.noOracle.lift g = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg _ (funext ih)
  | query q => exact nomatch q

theorem close_init {x y a b : Rat} (h : Close x y (a * qnorm (qinit d))) (h0 : 0 ≤ a) (e : a ≤ b) : Close x y b := by
  have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) h0
  exact ⟨Rat.le_trans h.1 (by grind), Rat.le_trans h.2 (by grind)⟩

theorem prp_lazy (G : C.Ciph) (B : C.QAdv C.QPrpSig d Bool) {T : Tab C.P.lam 128} (hT : WF T) (ψ) :
    cexp T (fun E => runC H (flat H (prpWith C (E.enc 0))) (ans G) (ans G) B () ψ Kb) =
      runC H (fun q s => fixH H (C.qPrpIdealOracle q s)) (ans G) (ans G) B (Prp.own 0 T) ψ Kb := by
  induction B generalizing T ψ with
  | pure a => exact cexp_const hT _
  | unif j k ih => simp only [runC]; rw [cexp_avg]; exact avg_congr fun i => ih i hT ψ
  | query x k ih =>
    cases x with
    | ask x =>
      cases x with
      | ro q => exact ih (H q) hT ψ
      | prp x =>
        refine (cexp_step hT ⟨true, 0, x⟩ fun y E =>
          runC H (flat H (prpWith C (E.enc 0))) (ans G) (ans G) (k y) () ψ Kb).trans ?_
        have e : fixH H (C.qPrpIdealOracle (.prp x) (Prp.own 0 T)) = lazyPerm x (Prp.own 0 T) := by
          simp only [fixH, qPrpIdealOracle]
          exact fix_noOracle _
        simp only [runC]
        rw [e, Prp.lazy_own]
        exact expect_congr_on (all_lazyE hT _) fun r hr => ih _ hr.1 ψ
    | call c => exact ih _ hT _
    | super u => exact ih _ hT _
  | gate _ _ k ih => exact ih hT _
  | measure b k ih => simp only [runC]; rw [cexp_add, ih _ hT, ih _ hT]
  | qquery _ _ _ k ih => exact ih hT _

theorem rare_setKey (E E' : C.Ciph) :
    Rare (σ := Unit) (bits C.P.lam) (fun k => ans (setKey E k E' 0)) (ans E) (1 / 2 ^ C.P.lam) := fun _ c => by
  have := avg_ind_eq c.key
  rw [card_bitVec, Rat.natCast_pow] at this
  rw [expect_bits]
  refine Rat.le_trans (avg_mono fun k => ind_mono fun e => Classical.byContradiction fun h => e ?_) (Std.le_of_eq this)
  simp only [Cipher.answer, setKey, ite_eq_right (Ne.symm h)]

theorem close_expect {Ω : Type} (μ : Prog Sig.empty Ω) {f g : Ω → Rat} {a} (h : ∀ ω, Close (f ω) (g ω) a) :
    Close (μ.expect f) (μ.expect g) a := by
  have h1 := expect_mono μ (f := f) (g := fun ω => g ω + a) fun ω => by have := (h ω).1; grind
  have h2 := expect_mono μ (f := g) (g := fun ω => f ω + a) fun ω => by have := (h ω).2; grind
  rw [expect_add, expect_const] at h1 h2
  constructor <;> grind

theorem close_E0 {m : Nat} (L) {f g : Fn m → Rat} {a} (h : ∀ H, Close (f H) (g H) a) : Close (E0 L f) (E0 L g) a :=
  ⟨Es_sub L f g _ ▸ Es_le fun H => (h H).1, Es_sub L g f _ ▸ Es_le fun H => (h H).2⟩

theorem prp_fixed {B : C.QAdv C.QPrpSig d Bool} {p c : Nat} (hB : B.Calls p c) :
    Close (icm fun E => avg fun k => prpVal H B (E.enc k) E)
      (icm fun E => icm fun E' : C.Ciph => prpVal H B (E'.enc 0) E) 
      ((if c = 0 then 8 * p * p else 16 * p * p + 2 * c : Rat) / 2 ^ C.P.lam) := by
  have e : (icm fun E => avg fun k => prpVal H B (E.enc k) E) =
      icm fun E => icm fun E' : C.Ciph => avg fun k => prpVal H B (E'.enc 0) (setKey E k E' 0) := by
    simp only [icm, expect_avg_comm]
    refine avg_congr fun k => (icm_setKey k (0 : C.Key) fun E => prpVal H B (E.enc k) E).symm.trans ?_
    simp only [icm, setKey, ite_true]
  rw [e]
  refine close_expect _ fun E => close_expect _ fun E' => ?_
  have := o2h (H := H) (h := flat H (prpWith C (E'.enc 0))) (rare_setKey E E') hB () (qinit d)
  rw [expect_bits] at this
  have hN : (0 : Rat) ≤ 1 / 2 ^ C.P.lam := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))
  have pp := Rat.mul_nonneg hN (sq_pos (p : Rat))
  have cc := Rat.mul_nonneg hN (Rat.natCast_nonneg (a := c))
  have e (x : Rat) : x / 2 ^ C.P.lam = x * (1 / 2 ^ C.P.lam) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [e (ite ..)]
  generalize (1 : Rat) / 2 ^ C.P.lam = z at *
  exact close_init this (by split <;> grind) (by split <;> grind)

theorem qIdealPRP : QIdealPRP := fun s T b d B p c hB => by
  generalize faest s T b = C at B hB
  obtain ⟨N, h1⟩ := expect_large (idealCipher C.P.lam 128) fun E =>
    (QProg.ofProg (bits C.P.lam)).bind fun k => (B.given E).lift (prpWith C (E.enc k))
  obtain ⟨N', h2⟩ := expect_large (idealCipher C.P.lam 128) fun E =>
    ((B.given E).simulate C.qPrpIdealOracle (fun _ _ => none) []).bind fun r => .pure r.1
  obtain ⟨L, -, hL⟩ := exists_covers (N + N')
  have e : ∀ E k, (C.withE E).qPrpRealOracle k = prpWith C (Cipher.enc E k) := fun E k => funext fun q => by cases q <;> rfl
  simp only [qPrpReal, qPrpIdeal, e]
  unfold icm
  rw [h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  refine close_E0 L fun H => ?_
  have := prp_fixed (H := H) hB
  simp only [QProg.run, runK_ofProg, ev_bits, run_lift, runK_bind, run_sim, QProg.runK_pure]
  have e2 := fun G => prp_lazy (H := H) G B WF.nil (qinit d)
  simp only [cexp_nil] at e2
  simp only [prpVal, e2] at this
  exact this

end Faest.QI
