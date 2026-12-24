import Model.Lighter.AsB4
/-! The norm of the difference of the densities, joined. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

theorem cut_sq {i j g : ℝ} (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) : i * j * g * (i * j * g) = i * j * (g * g) := by
  rcases hi with h | h <;> rcases hj with h' | h' <;> rw [h, h'] <;> grind
section
variable {p : Part} {L : Rat} {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat} {P : p.Poly L κ τ f r z Bt s}
  {ν : Bool → Nat → Int} {b : Pat} {N : Nat} {l m : Bool → ℝ} {ro : ℝ}
noncomputable def Sh1 (ν : Bool → Nat → Int) (b : Pat) (N : Nat) (P : p.Poly L κ τ f r z Bt s) (k : Nat → Int) : ℝ :=
  inI p L ν b N k * iv (gd b N P false (sub p L ν b (ptp p L N k))) * Ga (E1p p L N) (vis p.d b) (Fr N P) (sub p L ν b (ptp p L N k))
theorem n_S (H : PartAt ν b N P l m ro) (h : 0 ≤ ro + e0) : N2 (EAp p L N) (Sh1 ν b N P) (ro + e0) := by
  refine ⟨h, Std.le_trans (Std.le_of_eq ?_) H.rsh⟩
  congr 1; funext k; exact cut_sq (inI_cases _ _ _ _ _ _) (iv_or _)
theorem n_Q (H : PartAt ν b N P l m ro) (h : 0 ≤ ro + e0) :
    N2 (EAp p L N) (fun k => Ga (E1p p L N) (vis p.d b) (Fr N P) (ptp p L N k)) (ro + e0) :=
  N2_Ga (mE p L N) ((p.gr L).E_merge p.n N _) ⟨h, H.r0⟩
theorem Sh1_eq {k : Nat → Int} (h : inI p L ν b N k = 1) (g : gd b N P false (sub p L ν b (ptp p L N k))) :
    Sh1 ν b N P k = Ga (E1p p L N) (vis p.d b) (Fr N P) (sub p L ν b (ptp p L N k)) := by
  unfold Sh1; rw [h, iv_true g, Semiring.one_mul, Semiring.one_mul]
end
variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A' : Acc} {N : Nat} {v : Vs} {b : Pat}
variable (hC : RF C) {P1 : R.Poly1 C} {P2 : R.Poly2 C} (hP : Parts N P1 P2 ν b) (hN : NearAt R N C ν p A' v b)
/-- The bound on the difference at a point. -/
noncomputable def Tot (ν : Sh) (b : Pat) (N : Nat) (P1 : R.Poly1 C) (P2 : R.Poly2 C) (k : XI) : ℝ :=
  ofRat (C.X0 (cnt b)) + 2 * e0 + ((ofRat (C.om (cnt b)) + ofRat C.X1 + e0) * Ga2 R N b (Fm P1 P2) (sub2 R ν b (R.pt N k))
    + (Ga2 R N b (fun y => Fm P1 P2 (sub2 R ν b y) - Fm P1 P2 y) (R.pt N k) + ((1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0))
      * (Sh1 (n1 ν) b N P1 k.1 + ((1 + ofRat (C.κ false false)) * Sh1 (n2 ν) b N P2 k.2
        + ofRat (C.κ false false) * Ga (E1p R.p2 R.L N) (vis R.p2.d b) P2.F0 (sub R.p2 R.L (n2 ν) b (ptp R.p2 R.L N k.2))))
      + (Ga (E1p R.p1 R.L N) (vis R.p1.d b) (Fr N P1) (ptp R.p1 R.L N k.1) + ((1 + ofRat (C.κ false false)) * Ga (E1p R.p2 R.L N) (vis R.p2.d b) (Fr N P2) (ptp R.p2 R.L N k.2)
        + ofRat (C.κ false false) * Ga (E1p R.p2 R.L N) (vis R.p2.d b) P2.F0 (ptp R.p2 R.L N k.2))))))
include hC hP
theorem n_Tot : N2 (R.EA N) (Tot ν b N P1 P2) (ofRat (C.g (cnt b))) := by
  have M := mean_EA2 R N
  have e := hC.e1
  have c := cnt_le b
  have o := hC.om _ c
  have x := hC.X0 _ c
  have x1 := hC.X1
  have k := hC.lev false false
  have r1 := (hC.part false).2.2.2.2.1
  have r2 := (hC.part true).2.2.2.2.1
  have s := hC.sj _ c
  have c0 : 0 ≤ ofRat (C.om (cnt b)) + ofRat C.X1 + e0 := by grind
  have k0 : 0 ≤ 1 + ofRat (C.κ false false) := by grind
  have q3 : N2 (EAp R.p2 R.L N) (fun k => Ga (E1p R.p2 R.L N) (vis R.p2.d b) P2.F0 (ptp R.p2 R.L N k)) (ofRat C.fj + e0) :=
    N2_Ga (mE R.p2 R.L N) ((R.p2.gr R.L).E_merge R.p2.n N _) (n_f2 hC hP)
  have t2 : N2 (R.EA N) (fun k => Ga2 R N b (fun y => Fm P1 P2 (sub2 R ν b y) - Fm P1 P2 y) (R.pt N k)) (ofRat (C.sj (cnt b)) + 4 * e0) :=
    N2_Ga2 R N b (n_D hC hP)
  have S := (N2_fst R N (n_S hP.1 (by grind))).add M (((N2_snd R N (n_S hP.2 (by grind))).smul M k0).add M
    ((N2_snd R N (n_S3 hC hP)).smul M k.1))
  have Q := (N2_fst R N (n_Q hP.1 (by grind))).add M (((N2_snd R N (n_Q hP.2 (by grind))).smul M k0).add M ((N2_snd R N q3).smul M k.1))
  have T := (N2.const M (c := ofRat (C.X0 (cnt b)) + 2 * e0) (by grind)).add M (((n_T1 hC hP).smul M c0).add M
    (t2.add M ((S.smul M (c := 1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0)) (by grind)).add M Q)))
  refine N2.le T ?_
  rw [(hC.g _ c).1, hC.oth]
  exact u_num e.2.1 (by grind) e.1 ⟨o.1, o.2.1, by grind⟩ ⟨x1.2.1, by grind⟩ ⟨hC.fj.1, hC.small.1⟩ ⟨s.2.2.1, s.2.2.2.1, hC.small.2.1⟩
    ⟨r1, (hC.small.2.2.1 false).1⟩ ⟨r2, (hC.small.2.2.1 true).1⟩ ⟨k.1, by grind⟩
include hN
theorem tot_pt (k : XI) (i1 : inI R.p1 R.L (n1 ν) b N k.1 = 1) (i2 : inI R.p2 R.L (n2 ν) b N k.2 = 1) (h : gg N P1 P2 ν b false k = 1) :
    ab (Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k)) ≤ Tot ν b N P1 P2 k := by
  obtain ⟨⟨a1, a2⟩, a3, _⟩ := (gg_iff N P1 P2 ν b false k).2.1 h
  have e := hC.e1
  have o := hC.om _ (cnt_le b)
  have x1 := hC.X1
  have n1' := (hN (R.pt N k)).1
  have n2' := (hN (R.pt N k)).2
  rw [ER_split P1 P2] at n1' n2'
  have g := Ga2_add R N b (Fm P1 P2) (Rr N P1 P2) (sub2 R ν b (R.pt N k))
  rw [← FF_split P1 P2] at g
  have d : ER2 R N b (fun y => Fm P1 P2 (sub2 R ν b y) - Fm P1 P2 y) (R.pt N k)
      = ER2 R N b (Fm P1 P2) (sub2 R ν b (R.pt N k)) - ER2 R N b (Fm P1 P2) (R.pt N k) := by
    rw [ER2_sub]; unfold ER2; exact lin_sub (mean_EE R N).toLinExp _ _
  unfold Tot
  rw [Sh1_eq i1 a1, Sh1_eq i2 a2]
  exact u_pt n1' n2' d (ab_ER2_le R N b _ _) (ab_ER2_le R N b _ _) (ab_ER2_le R N b _ _) g (by grind)
    (rest_le hC hP _ a1) (rest_le hC hP _ a3)
theorem u_sq' : R.EA N (fun k => in2 R N ν b k * gg N P1 P2 ν b false k *
    ((Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k)) * (Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k))))
    ≤ ofRat (C.g (cnt b)) * ofRat (C.g (cnt b)) := by
  refine Std.le_trans ((mean_EA2 R N).mono _ _ fun k => ?_) (n_Tot hC hP).2
  have z := sq_nn (Tot ν b N P1 P2 k)
  have g : gg N P1 P2 ν b false k = 0 ∨ gg N P1 P2 ν b false k = 1 := (gg_iff N P1 P2 ν b false k).1
  unfold in2
  rcases inI_cases R.p1 R.L (n1 ν) b N k.1 with i1 | i1
  · rw [i1, Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul]; exact z
  rcases inI_cases R.p2 R.L (n2 ν) b N k.2 with i2 | i2
  · rw [i2, Semiring.mul_zero, Semiring.zero_mul, Semiring.zero_mul]; exact z
  rcases g with g | g
  · rw [g, Semiring.mul_zero, Semiring.zero_mul]; exact z
  have t := tot_pt hC hP hN k i1 i2 g
  rw [i1, i2, g, Semiring.one_mul, Semiring.one_mul, Semiring.one_mul, ← ab_sq]
  exact Noise.mul_le_mul4 (ab_nonneg _) t (ab_nonneg _) t
end Lighter.As
