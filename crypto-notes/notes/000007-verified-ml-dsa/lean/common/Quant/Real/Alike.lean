import Quant.Real.Wrap
/-! A real and a rational algorithm that take the same steps with instruments that are close. Wrappers keep this relation. -/
namespace Skel.QL
open Skel Skel.Q Skel.Dist Skel.Prog Sig Sig.Real Lean.Grind
open Sig.Ordered (mul_le_left mul_nonneg' inv_pos')
variable {X Y : Type} {R : Reg X Y} {Q A Q' A' α β τ σ ι : Type}

inductive Alike {R : Reg X Y} {Q A α : Type} : Rat → RP R Q A α → QP R Q A α → Prop
  | ret {ε} (x) : Alike ε (.ret x) (.ret x)
  | ask {ε} (q) {k k'} : (∀ a, Alike ε (k a) (k' a)) → Alike ε (.ask q k) (.ask q k')
  | coin {ε} {β : Type} (d : Dist β) {k k'} : (∀ b, Alike ε (k b) (k' b)) → Alike ε (.coin d k) (.coin d k')
  | qry {ε} (ov) {k k'} : Alike ε k k' → Alike ε (.qry ov k) (.qry ov k')
  | same {ε} {β : Type} (J : Ins R β) {k k'} : (∀ o, Alike ε (k o) (k' o)) →
      Alike ε (.meas ⟨J.l, fun o => upM (J.M o), valid_real J⟩ k) (.meas J k')
  | near {ε} {β : Type} (I : InsR R β) (J : Ins R β) {k k'} : J.l = I.l →
      (∀ v, rsum I.l (fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (J.M o)) v b) ≤ ofRat (dl ε) * nrmR R v) →
      (∀ o, Alike (ε / 2) (k o) (k' o)) → Alike ε (.meas I k) (.meas J k')

namespace Alike
theorem approx (T : RP R Q A α) {ε : Rat} (hε : 0 < ε) : Alike ε T (approx T ε) := by
  induction T generalizing ε with
  | ret x => exact .ret x
  | ask q k ih => exact .ask q fun a => ih a hε
  | coin d k ih => exact .coin d fun b => ih b hε
  | qry ov k ih => exact .qry ov (ih hε)
  | meas I k ih =>
    have e4 : (0 : Rat) < ε / 4 := by grind
    have i4 : (0 : Rat) < 1 + (ε / 4)⁻¹ := by have := inv_pos' e4; grind
    have d0 : 0 < dl ε := Rat.mul_pos e4 (inv_pos' i4)
    obtain ⟨hl, hd⟩ : (I.round (dl ε)).l = I.l ∧ ∀ v, rsum I.l (fun o => nrmR R fun b =>
        appR R (I.M o) v b - appR R (upM ((I.round (dl ε)).M o)) v b) ≤ ofRat (dl ε) * nrmR R v := by
      unfold InsR.round; rw [dif_pos d0]; exact Classical.choose_spec (exists_round I d0)
    exact .near I _ hl hd fun o => ih o (by grind)
theorem toReal (T : QP R Q A α) (ε : Rat) : Alike ε (toReal T) T := by
  induction T with
  | ret x => exact .ret x
  | ask q k ih => exact .ask q ih
  | coin d k ih => exact .coin d ih
  | qry ov k ih => exact .qry ov ih
  | meas I k ih => exact .same I ih
theorem bind {ε : Rat} {U : RP R Q A α} {T : QP R Q A α} (h : Alike ε U T) {f : α → RP R Q A β} {g : α → QP R Q A β}
    (hf : ∀ x e, Alike e (f x) (g x)) : Alike ε (U.bind f) (T.bind g) := by
  induction h with
  | ret x => exact hf x _
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | qry ov _ ih => exact .qry ov ih
  | same J _ ih => exact .same J ih
  | near I J a b _ ih => exact .near I J a b ih
theorem map {ε : Rat} {U : RP R Q A α} {T : QP R Q A α} (h : Alike ε U T) (f : α → β) : Alike ε (U.map f) (T.map f) :=
  h.bind fun _ _ => .ret _
theorem first {ε : Rat} (P : Prog Q A α) {f : α → RP R Q A β} {g : α → QP R Q A β} (hf : ∀ x, Alike ε (f x) (g x)) :
    Alike ε ((RP.ofProg P).bind f) ((QP.ofProg P).bind g) := by
  induction P with
  | ret x => exact hf x
  | ask q k ih => exact .ask q ih
  | coin d k ih => exact .coin d ih
theorem ofProg (ε : Rat) (P : Prog Q A α) : Alike (R := R) ε (RP.ofProg P) (QP.ofProg P) := by
  induction P with
  | ret x => exact .ret x
  | ask q k ih => exact .ask q ih
  | coin d k ih => exact .coin d ih
theorem via {ε : Rat} {U : RP R Q A α} {T : QP R Q A α} (h : Alike ε U T) (impl : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y)
    (t : τ) : Alike ε (U.via impl ov t) (T.via impl ov t) := by
  induction h generalizing t with
  | ret x => exact .ret _
  | ask q _ ih => exact first _ fun r => ih r.1 r.2
  | coin d _ ih => exact .coin d fun b => ih b t
  | qry u _ ih => exact .qry _ (ih t)
  | same J _ ih => exact .same J fun o => ih o t
  | near I J a b _ ih => exact .near I J a b fun o => ih o t
theorem budget {ε : Rat} {U : RP R Q A α} {T : QP R Q A α} (h : Alike ε U T) (c : Q → Nat) (cq n : Nat) :
    U.Budget c cq n ↔ T.Budget c cq n := by
  induction h generalizing n with
  | ret x => exact Iff.rfl
  | ask q _ ih => exact and_congr_right fun _ => forall_congr' fun a => ih a _
  | coin d _ ih => exact forall_congr' fun b => imp_congr_right fun _ => ih b _
  | qry u _ ih => exact and_congr_right fun _ => ih _
  | same J _ ih => exact forall_congr' fun o => ih o _
  | near I J a b _ ih => exact forall_congr' fun o => ih o _

theorem run [DecidableEq X] (h : X → Y) (st : Step σ Q A) {g : α × σ → Rat} (hg : Test g) {ε : Rat} {U : RP R Q A α} {T : QP R Q A α}
    (H : Alike ε U T) (hε : 0 < ε) (v : VR R) (s : σ) :
    RP.run h st g U v s ≤ 1 * RP.run h st g (QL.toReal T) v s + ofRat ε * nrmR R v ∧
    RP.run h st g (QL.toReal T) v s ≤ 1 * RP.run h st g U v s + ofRat ε * nrmR R v := by
  have z : ∀ {ε : Rat}, 0 < ε → ∀ v : VR R, 0 ≤ ofRat ε * nrmR R v := fun e v => mul_nonneg' (up_nn (Rat.le_of_lt e)) (nrmR_nn v)
  induction H generalizing v s with
  | ret x => have := z hε v; simp only [QL.toReal, RP.run]; grind
  | ask q _ ih => exact ⟨ER_lin _ (z hε v) fun r => (ih r.1 hε v r.2).1, ER_lin _ (z hε v) fun r => (ih r.1 hε v r.2).2⟩
  | coin d _ ih => exact ⟨ER_lin _ (z hε v) fun b => (ih b hε v s).1, ER_lin _ (z hε v) fun b => (ih b hε v s).2⟩
  | qry ov _ ih => have := ih hε (orcR R (over ov h) v) s; rwa [nrmR_orc] at this
  | @same ε β J k k' _ ih =>
    have a := mul_le_left (up_nn (Rat.le_of_lt hε)) (valid_real J v)
    have b := rsum_le (u := J.l) fun o _ => (ih o hε (appR R (upM (J.M o)) v) s).1
    have c := rsum_le (u := J.l) fun o _ => (ih o hε (appR R (upM (J.M o)) v) s).2
    rw [rsum_lin] at b c
    simp only [QL.toReal, RP.run]
    grind
  | @near ε β I J k k' hl hd _ ih =>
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
    have a1 := mul_le_left (up_nn (Rat.le_of_lt e2)) (I.le v)
    have a2 := mul_le_left (Std.le_of_lt p) (I.le v)
    have a3 := mul_le_left (Std.le_of_lt p) (valid_real (J) v)
    have a4 := mul_le_left i (hd v)
    have k3 : (1 + (ofRat (ε / 4))⁻¹) * (ofRat (dl ε) * nrmR R v) = ofRat (ε / 4) * nrmR R v := by rw [← k1]; grind
    simp only [QL.toReal, RP.run]
    rw [hl] at a3 ⊢
    rw [k3] at a4
    generalize J.M = M at *
    have b1 := rsum4 (u := I.l) (f := fun o => RP.run h st g (k o) (appR R (I.M o) v) s)
      (g := fun o => RP.run h st g (QL.toReal (k' o)) (appR R (upM (M o)) v) s)
      (p := fun o => nrmR R (appR R (I.M o) v)) (q := fun o => nrmR R (appR R (upM (M o)) v))
      (r := fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b)
      (a := ofRat (ε / 2)) (b := ofRat (ε / 4)) (c := 1 + (ofRat (ε / 4))⁻¹) fun o _ => by
        have x1 := (ih o e2 (appR R (I.M o) v) s).1
        have x2 := run_near h st hg p (QL.toReal (k' o)) (appR R (I.M o) v) (appR R (upM (M o)) v) s
        have x3 := mul_le_left (Std.le_of_lt p) (run_le h st hg (QL.toReal (k' o)) (appR R (upM (M o)) v) s)
        generalize (ofRat (ε / 4))⁻¹ = j at *
        grind
    have b2 := rsum4 (u := I.l) (g := fun o => RP.run h st g (k o) (appR R (I.M o) v) s)
      (f := fun o => RP.run h st g (QL.toReal (k' o)) (appR R (upM (M o)) v) s)
      (p := fun o => nrmR R (appR R (I.M o) v)) (q := fun o => nrmR R (appR R (I.M o) v))
      (r := fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b)
      (a := ofRat (ε / 2)) (b := ofRat (ε / 4)) (c := 1 + (ofRat (ε / 4))⁻¹) fun o _ => by
        have x1 := (ih o e2 (appR R (I.M o) v) s).2
        have x2 := run_near h st hg p (QL.toReal (k' o)) (appR R (upM (M o)) v) (appR R (I.M o) v) s
        have x3 := mul_le_left (Std.le_of_lt p) (run_le h st hg (QL.toReal (k' o)) (appR R (I.M o) v) s)
        rw [nrmR_comm] at x2
        generalize (ofRat (ε / 4))⁻¹ = j at *
        grind
    rw [k2]
    clear ih hd k1 k2 k3 z
    generalize (ofRat (ε / 4))⁻¹ = j at *
    grind

theorem val [DecidableEq X] (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) {G : (ι → Prog Q A α) → Rat} (hG : ∃ C, Rep G C)
    {U : ι → RP R Q A α} {T : ι → QP R Q A α} {ε : Rat} (H : ∀ i, Alike ε (U i) (T i)) (hε : 0 < ε) :
    realVal G lift U ≤ ofRat (G fun i => (T i).den lift) + ofRat ε ∧ ofRat (G fun i => (T i).den lift) ≤ realVal G lift U + ofRat ε := by
  obtain ⟨C, hC⟩ := hG
  have e0 := up_nn (Rat.le_of_lt hε)
  have n1 : ofRat ε * nrmR R (up R R.v0) = ofRat ε := by rw [nrmR_up, Reg.nrm_v0, ofRat_one]; grind
  have a := ER_lin C.D e0 fun ω => ER_lin ((lift (readAll R.y0 R.pts)).run (C.st ω) (C.s0 ω)) e0 fun r =>
    n1 ▸ (run r.1 (C.st ω) (C.test ω) (H (C.idx ω)) hε (up R R.v0) r.2).1
  have b := ER_lin C.D e0 fun ω => ER_lin ((lift (readAll R.y0 R.pts)).run (C.st ω) (C.s0 ω)) e0 fun r =>
    n1 ▸ (run r.1 (C.st ω) (C.test ω) (H (C.idx ω)) hε (up R R.v0) r.2).2
  rw [realVal_eq lift hC, hC, ← valR_toReal]
  unfold Ctx.valR
  grind
end Alike

/-! Games that have a context. -/
theorem has_run (i : ι) (st : Step σ Q A) (s : σ) {g : α × σ → Rat} (hg : Test g) :
    ∃ C, Rep (fun P : ι → Prog Q A α => ((P i).run st s).E g) C :=
  ⟨⟨Unit, .pure (), fun _ => i, fun _ => σ, fun _ => st, fun _ => s, fun _ => g, fun _ => hg⟩, fun P => (E_pure () fun _ => _).symm⟩
theorem has_E {Ω : Type} (D : Dist Ω) {G : Ω → (ι → Prog Q A α) → Rat} (h : ∀ ω, ∃ C, Rep (G ω) C) :
    ∃ C, Rep (fun P => D.E fun ω => G ω P) C := by
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice h
  refine ⟨⟨(ω : Ω) × (C ω).Ω, D.bind fun ω => (C ω).D.map (⟨ω, ·⟩), fun z => (C z.1).idx z.2, fun z => (C z.1).σ z.2,
    fun z => (C z.1).st z.2, fun z => (C z.1).s0 z.2, fun z => (C z.1).g z.2, fun z => (C z.1).test z.2⟩, fun P => ?_⟩
  simp only [Ctx.val, E_bind, E_map]
  exact E_congr _ fun ω => hC ω P
theorem has_congr {G G' : (ι → Prog Q A α) → Rat} (e : ∀ P, G P = G' P) (h : ∃ C, Rep G' C) : ∃ C, Rep G C :=
  (funext e : G = G') ▸ h
end Skel.QL
