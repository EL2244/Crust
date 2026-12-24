import Quant.Real.Num
import Quant.Q.Alg
namespace Skel.QL
open Skel Skel.Q Skel.Dist Skel.Prog Sig Sig.Real Lean.Grind
open Sig.Ordered (mul_le_left mul_nonneg' inv_pos')
variable {X Y : Type} {R : Reg X Y} {Q A Q' A' α β τ σ ι : Type}

noncomputable def toReal : QP R Q A α → RP R Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => toReal (k a)
  | .coin d k => .coin d fun b => toReal (k b)
  | .meas I k => .meas ⟨I.l, fun o => upM (I.M o), valid_real I⟩ fun o => toReal (k o)
  | .qry ov k => .qry ov (toReal k)
noncomputable def InsR.round (I : InsR R β) (δ : Rat) : Ins R β :=
  if h : 0 < δ then Classical.choose (exists_round I h) else ⟨[], fun _ _ _ => 0, fun v => R.nrm_nonneg v⟩
def dl (ε : Rat) : Rat := ε / 4 * (1 + (ε / 4)⁻¹)⁻¹
noncomputable def approx : RP R Q A α → Rat → QP R Q A α
  | .ret x, _ => .ret x
  | .ask q k, ε => .ask q fun a => approx (k a) ε
  | .coin d k, ε => .coin d fun b => approx (k b) ε
  | .meas I k, ε => .meas (I.round (dl ε)) fun o => approx (k o) (ε / 2)
  | .qry ov k, ε => .qry ov (approx k ε)

theorem approx_budget {c : Q → Nat} {cq : Nat} {T : RP R Q A α} {n : Nat} (h : T.Budget c cq n) (ε : Rat) :
    (approx T ε).Budget c cq n := by
  induction T generalizing n ε with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a) ε⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) ε
  | meas I k ih => exact fun o => ih o (h o) _
  | qry ov k ih => exact ⟨h.1, ih h.2 ε⟩

theorem rsum4 {f g p q r : ι → ℝ} {a b c : ℝ} {u : List ι} (h : ∀ o ∈ u, f o ≤ g o + (a * p o + b * q o + c * r o)) :
    rsum u f ≤ rsum u g + (a * rsum u p + b * rsum u q + c * rsum u r) := by
  induction u with
  | nil => simp only [rsum]; grind
  | cons x u ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x (List.mem_cons_self ..); simp only [rsum]; grind

section run
variable [DecidableEq X] (h : X → Y) (st : Step σ Q A) {g : α × σ → Rat} (hg : Test g)
include hg
theorem run_le (T : RP R Q A α) (v : VR R) (s : σ) : RP.run h st g T v s ≤ nrmR R v := by
  induction T generalizing v s with
  | ret x => have := mul_le_left (nrmR_nn v) (up_le_one (hg (x, s)).2); simp only [RP.run]; grind
  | ask q k ih =>
    have := ER_lin (st s q) (g := fun _ => 0) (a := 0) (nrmR_nn v) fun r => (by have := ih r.1 v r.2; grind :
      RP.run h st g (k r.1) v r.2 ≤ 0 * 0 + nrmR R v)
    simp only [RP.run]; grind
  | coin d k ih =>
    have := ER_lin d (g := fun _ => 0) (a := 0) (nrmR_nn v) fun b => (by have := ih b v s; grind :
      RP.run h st g (k b) v s ≤ 0 * 0 + nrmR R v)
    simp only [RP.run]; grind
  | meas I k ih => exact Std.le_trans (rsum_le fun o _ => ih o _ s) (I.le v)
  | qry ov k ih => have := ih (orcR R (over ov h) v) s; rwa [nrmR_orc] at this
theorem run_near {η : ℝ} (hη : 0 < η) (T : RP R Q A α) (v w : VR R) (s : σ) :
    RP.run h st g T v s ≤ (1 + η) * RP.run h st g T w s + (1 + η⁻¹) * nrmR R (fun b => v b - w b) := by
  have i : 0 ≤ 1 + η⁻¹ := by have := inv_pos' hη; grind
  induction T generalizing v w s with
  | ret x =>
    have a := mul_le_left (up_nn (hg (x, s)).1) (nrmR_near hη v w)
    have b := mul_le_left (mul_nonneg' i (nrmR_nn fun b => v b - w b)) (up_le_one (hg (x, s)).2)
    simp only [RP.run]; grind
  | ask q k ih => exact ER_lin _ (mul_nonneg' i (nrmR_nn _)) fun r => ih r.1 v w r.2
  | coin d k ih => exact ER_lin _ (mul_nonneg' i (nrmR_nn _)) fun b => ih b v w s
  | meas I k ih =>
    have a := rsum_le (u := I.l) fun o _ => ih o (appR R (I.M o) v) (appR R (I.M o) w) s
    simp only [← appR_sub] at a
    rw [rsum_lin] at a
    have b := mul_le_left i (I.le fun b => v b - w b)
    simp only [RP.run]; grind
  | qry ov k ih =>
    have a := ih (orcR R (over ov h) v) (orcR R (over ov h) w) s
    rwa [show (fun b => orcR R (over ov h) v b - orcR R (over ov h) w b) = orcR R (over ov h) (fun b => v b - w b) from rfl,
      nrmR_orc] at a
theorem run_close (T : RP R Q A α) {ε : Rat} (hε : 0 < ε) (v : VR R) (s : σ) :
    RP.run h st g T v s ≤ 1 * RP.run h st g (toReal (approx T ε)) v s + ofRat ε * nrmR R v ∧
    RP.run h st g (toReal (approx T ε)) v s ≤ 1 * RP.run h st g T v s + ofRat ε * nrmR R v := by
  have z : ∀ {ε : Rat}, 0 < ε → ∀ v : VR R, 0 ≤ ofRat ε * nrmR R v := fun e v => mul_nonneg' (up_nn (Rat.le_of_lt e)) (nrmR_nn v)
  induction T generalizing ε v s with
  | ret x => have := z hε v; simp only [approx, toReal, RP.run]; grind
  | ask q k ih => exact ⟨ER_lin _ (z hε v) fun r => (ih r.1 hε v r.2).1, ER_lin _ (z hε v) fun r => (ih r.1 hε v r.2).2⟩
  | coin d k ih => exact ⟨ER_lin _ (z hε v) fun b => (ih b hε v s).1, ER_lin _ (z hε v) fun b => (ih b hε v s).2⟩
  | qry ov k ih => have := ih hε (orcR R (over ov h) v) s; rwa [nrmR_orc] at this
  | meas I k ih =>
    have e4 : (0 : Rat) < ε / 4 := by grind
    have e2 : (0 : Rat) < ε / 2 := by grind
    have i4 : (0 : Rat) < 1 + (ε / 4)⁻¹ := by have := inv_pos' e4; grind
    have d0 : 0 < dl ε := Rat.mul_pos e4 (inv_pos' i4)
    have p := up_pos e4
    have i : 0 ≤ 1 + (ofRat (ε / 4))⁻¹ := by have := inv_pos' p; grind
    have k1 : (1 + (ofRat (ε / 4))⁻¹) * ofRat (dl ε) = ofRat (ε / 4) := by
      rw [← ofRat_inv, ← ofRat_one, ← ofRat_add, ← ofRat_mul]
      have := Rat.mul_inv_cancel _ (show 1 + (ε / 4)⁻¹ ≠ 0 by grind)
      congr 1; unfold dl; grind
    have k2 : ofRat ε = ofRat (ε / 2) + ofRat (ε / 4) + ofRat (ε / 4) := by rw [← ofRat_add, ← ofRat_add]; congr 1; grind
    obtain ⟨hl, hd⟩ : (I.round (dl ε)).l = I.l ∧ ∀ v, rsum I.l (fun o => nrmR R fun b =>
        appR R (I.M o) v b - appR R (upM ((I.round (dl ε)).M o)) v b) ≤ ofRat (dl ε) * nrmR R v := by
      unfold InsR.round; rw [dif_pos d0]; exact Classical.choose_spec (exists_round I d0)
    have a1 := mul_le_left (up_nn (Rat.le_of_lt e2)) (I.le v)
    have a2 := mul_le_left (Std.le_of_lt p) (I.le v)
    have a3 := mul_le_left (Std.le_of_lt p) (valid_real (I.round (dl ε)) v)
    have a4 := mul_le_left i (hd v)
    have k3 : (1 + (ofRat (ε / 4))⁻¹) * (ofRat (dl ε) * nrmR R v) = ofRat (ε / 4) * nrmR R v := by rw [← k1]; grind
    simp only [approx, toReal, RP.run]
    rw [hl] at a3 ⊢
    rw [k3] at a4
    generalize (I.round (dl ε)).M = M at *
    have b1 := rsum4 (u := I.l) (f := fun o => RP.run h st g (k o) (appR R (I.M o) v) s)
      (g := fun o => RP.run h st g (toReal (approx (k o) (ε / 2))) (appR R (upM (M o)) v) s)
      (p := fun o => nrmR R (appR R (I.M o) v)) (q := fun o => nrmR R (appR R (upM (M o)) v))
      (r := fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b)
      (a := ofRat (ε / 2)) (b := ofRat (ε / 4)) (c := 1 + (ofRat (ε / 4))⁻¹) fun o _ => by
        have x1 := (ih o e2 (appR R (I.M o) v) s).1
        have x2 := run_near h st hg p (toReal (approx (k o) (ε / 2))) (appR R (I.M o) v) (appR R (upM (M o)) v) s
        have x3 := mul_le_left (Std.le_of_lt p) (run_le h st hg (toReal (approx (k o) (ε / 2))) (appR R (upM (M o)) v) s)
        generalize (ofRat (ε / 4))⁻¹ = j at *
        grind
    have b2 := rsum4 (u := I.l) (g := fun o => RP.run h st g (k o) (appR R (I.M o) v) s)
      (f := fun o => RP.run h st g (toReal (approx (k o) (ε / 2))) (appR R (upM (M o)) v) s)
      (p := fun o => nrmR R (appR R (I.M o) v)) (q := fun o => nrmR R (appR R (I.M o) v))
      (r := fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b)
      (a := ofRat (ε / 2)) (b := ofRat (ε / 4)) (c := 1 + (ofRat (ε / 4))⁻¹) fun o _ => by
        have x1 := (ih o e2 (appR R (I.M o) v) s).2
        have x2 := run_near h st hg p (toReal (approx (k o) (ε / 2))) (appR R (upM (M o)) v) (appR R (I.M o) v) s
        have x3 := mul_le_left (Std.le_of_lt p) (run_le h st hg (toReal (approx (k o) (ε / 2))) (appR R (I.M o) v) s)
        rw [nrmR_comm] at x2
        generalize (ofRat (ε / 4))⁻¹ = j at *
        grind
    rw [k2]
    clear ih hd k1 k2 k3 z
    generalize (ofRat (ε / 4))⁻¹ = j at *
    grind
omit hg in
theorem run_toReal (g : α × σ → Rat) (T : QP R Q A α) (w : R.V) (s : σ) :
    RP.run h st g (toReal T) (up R w) s = ofRat (R.nrm w * ((T.born h w).run st s).E g) := by
  induction T generalizing w s with
  | ret x => simp only [toReal, RP.run, QP.born, Prog.run, E_pure, nrmR_up, ofRat_mul]
  | ask q k ih => simp only [toReal, RP.run, QP.born, Prog.run, E_bind, ih]; rw [ER_up, E_mul_left]
  | coin d k ih => simp only [toReal, RP.run, QP.born, Prog.run, E_bind, ih]; rw [ER_up, E_mul_left]
  | qry ov k ih =>
    have e : R.nrm (R.orc (over ov h) w) = R.nrm w := ofRat_inj (by rw [← nrmR_up, ← nrmR_up]; exact nrmR_orc _ (up R w))
    have := ih (R.orc (over ov h) w) s
    rw [e] at this; exact this
  | meas I k ih =>
    simp only [toReal, RP.run, QP.born, Prog.run, E_bind, appR_up, ih]
    rw [rsum_up]
    refine congrArg ofRat ?_
    show _ = R.nrm w * lsum (I.l.map _) _
    rw [lsum_map, ← lsum_mul_left]
    refine lsum_congr fun o ho => ?_
    by_cases h0 : R.nrm w = 0
    · have h1 := le_lsum_of_mem (f := fun o => R.nrm (R.app (I.M o) w)) (fun _ _ => R.nrm_nonneg _) ho
      have h2 := I.le w; have h3 := R.nrm_nonneg (R.app (I.M o) w)
      have : R.nrm (R.app (I.M o) w) = 0 := by grind
      rw [this, h0]; simp
    · have := Rat.mul_inv_cancel _ h0
      show _ = R.nrm w * ((R.nrm w)⁻¹ * R.nrm (R.app (I.M o) w) * _)
      grind
end run

section games
variable [DecidableEq X] (lift : Prog X Y (X → Y) → Prog Q A (X → Y))
theorem valR_toReal (C : Ctx ι Q A α) (T : ι → QP R Q A α) :
    C.valR lift (fun i => toReal (T i)) = ofRat (C.val fun i => (T i).den lift) := by
  simp only [Ctx.valR, Ctx.val, QP.den, E_run_bind, run_toReal, Reg.nrm_v0, Rat.one_mul, ER_up]
theorem valR_close (C : Ctx ι Q A α) (T : ι → RP R Q A α) {ε : Rat} (hε : 0 < ε) :
    C.valR lift T ≤ ofRat (C.val fun i => (approx (T i) ε).den lift) + ofRat ε ∧
    ofRat (C.val fun i => (approx (T i) ε).den lift) ≤ C.valR lift T + ofRat ε := by
  have e0 := up_nn (Rat.le_of_lt hε)
  have n1 : ofRat ε * nrmR R (up R R.v0) = ofRat ε := by rw [nrmR_up, Reg.nrm_v0, ofRat_one]; grind
  have a := ER_lin C.D e0 fun ω => ER_lin ((lift (readAll R.y0 R.pts)).run (C.st ω) (C.s0 ω)) e0 fun r =>
    n1 ▸ (run_close r.1 (C.st ω) (C.test ω) (T (C.idx ω)) hε (up R R.v0) r.2).1
  have b := ER_lin C.D e0 fun ω => ER_lin ((lift (readAll R.y0 R.pts)).run (C.st ω) (C.s0 ω)) e0 fun r =>
    n1 ▸ (run_close r.1 (C.st ω) (C.test ω) (T (C.idx ω)) hε (up R R.v0) r.2).2
  rw [← valR_toReal]
  unfold Ctx.valR
  grind
variable {G : (ι → Prog Q A α) → Rat}
theorem realVal_close (hG : ∃ C, Rep G C) (T : ι → RP R Q A α) {ε : Rat} (hε : 0 < ε) :
    realVal G lift T ≤ ofRat (G fun i => (approx (T i) ε).den lift) + ofRat ε ∧
    ofRat (G fun i => (approx (T i) ε).den lift) ≤ realVal G lift T + ofRat ε := by
  unfold realVal; rw [dif_pos hG, Classical.choose_spec hG]; exact valR_close lift _ T hε
theorem realVal_eq {C : Ctx ι Q A α} (hC : Rep G C) (T : ι → RP R Q A α) : realVal G lift T = C.valR lift T := by
  have k := fun t (t0 : 0 < t) => And.intro (realVal_close lift ⟨C, hC⟩ T t0) (valR_close lift C T t0)
  simp only [← hC _] at k
  exact Std.le_antisymm (le_of_small (c := 2) fun t t0 _ => by have := k t t0; grind)
    (le_of_small (c := 2) fun t t0 _ => by have := k t t0; grind)
end games

end Skel.QL
