import QuantumEngine.CutFunctionCollisions
/-! The collapsing game with k sessions. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {Dg : Type} [Fintype Dg] {cut : Y → Dg} {p κ r : ℝ} {k : ℕ}
variable (cut) in
/-- The class of each cell for the digests d. -/
def cfg (d : Fin k → Dg) (D : DB X Y) (x : X) (i : Fin k) : Prop := Ct cut D x (d i)
def Sole (c : X → Fin k → Prop) : Prop := ∀ i, ∃ x, ∀ x', c x' i ↔ x' = x
def Is (x : Fin k → X) (c : X → Fin k → Prop) : Prop := ∀ i x', c x' i ↔ x' = x i
namespace Stage
variable (𝒮 : Stage W X Y)
variable (cut) in
def C0 (d : Fin k → Dg) (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y :=
  cq0 (𝒮.Q t) (𝒮.O t) (pj fun b => ∃ i, cfg cut d b.1.2 (𝒮.ad t b.1.1) i)
theorem off (d : Fin k → Dg) (t : ℕ) (F : (X → Fin k → Prop) → Prop) :
    (pj fun b : B1 W X Y => F (cfg cut d b.1.2)) * (1 - pj fun b => ∃ i, cfg cut d b.1.2 (𝒮.ad t b.1.1) i)
      = (pj fun b => F (cfg cut d (Function.update b.1.2 (𝒮.ad t b.1.1) none)))
        * (1 - pj fun b => ∃ i, cfg cut d b.1.2 (𝒮.ad t b.1.1) i) := by
  rw [← pj_not, pj_mul, pj_mul]
  refine pj_congr fun b => and_congr_left fun n => ?_
  rw [show cfg cut d (Function.update b.1.2 (𝒮.ad t b.1.1) none) = cfg cut d b.1.2 from funext fun x => funext fun i =>
    propext (Ct_none.trans (and_iff_right_of_imp fun c e => n ⟨i, e ▸ c⟩))]
theorem C0_comm (d : Fin k → Dg) (F : (X → Fin k → Prop) → Prop) (t : ℕ) :
    Commute (pj fun b : B1 W X Y => F (cfg cut d b.1.2)) (𝒮.C0 cut d t) :=
  cq0_comm (pj_comm _ _) (𝒮.pj_O t fun _ D => F (cfg cut d D)) (pj_comm _ _) (𝒮.pj_Q t fun D => F (cfg cut d D))
    (𝒮.pj_O t fun a D => F (cfg cut d (Function.update D a none))) (𝒮.off d t F)
variable {𝒮}
theorem second (h : 𝒮.Bal κ) (f : Flat cut p) (r0 : 0 ≤ r) (r1 : 3 * (k * p) ≤ r ^ 2)
    (r2 : (2 * κ ^ 2 + 1) * (k * p) + (3 * (k * p)) ^ 2 + √((2 * κ ^ 2 + 1) * (k * p)) * (3 * (k * p)) ≤ r ^ 2)
    (acc : W → Prop) (d : Fin k → Dg) {g : S1 W X Y} (hg : pj (fun b => Sole (cfg cut d b.1.2)) g = g) (b : S1 W X Y) :
    -(2 * (‖g‖ * (𝒮.q * (𝒮.q + 1) / 2 * r ^ 2 * ‖g‖ + ‖pj (fun b => Sole (cfg cut d b.1.2)) b‖ + 𝒮.q * r * ‖b‖)))
      ≤ ‖pj (fun b => acc b.1.1) (prd 𝒮.V 𝒮.C 𝒮.q (g + b))‖ ^ 2 - ‖pj (fun b => acc b.1.1) (prd 𝒮.V (𝒮.C0 cut d) 𝒮.q g)‖ ^ 2 ∧
    ‖pj (fun b => acc b.1.1) (prd 𝒮.V 𝒮.C 𝒮.q (g + b))‖ ^ 2 - ‖pj (fun b => acc b.1.1) (prd 𝒮.V (𝒮.C0 cut d) 𝒮.q g)‖ ^ 2
      ≤ 2 * (‖g‖ * (𝒮.q * (𝒮.q + 1) / 2 * r ^ 2 * ‖g‖ + ‖pj (fun b => Sole (cfg cut d b.1.2)) b‖ + 𝒮.q * r * ‖b‖))
        + (𝒮.q * r * ‖g‖ + ‖b‖) ^ 2 := by
  have ϱ0 : 0 ≤ k * p := mul_nonneg (Nat.cast_nonneg k) f.p0
  have th := fun t => 𝒮.thin t (fun a D => ∃ i, cfg cut d D a i) ϱ0 (fun a D ⟨_, c⟩ => c.fn.1) fun a D =>
    f.many univ d (by simp) fun y ⟨i, c⟩ => ⟨i, mem_univ _, (Ct_some _ _ _ _).1 c⟩
  have s : 6 * √(k * p / 2) ^ 2 = 3 * (k * p) := by rw [Real.sq_sqrt (by positivity)]; ring
  have z : ∀ (D : DB X Y) a, Sole (cfg cut d D) → (∃ i, cfg cut d D a i) → ¬ Sole (cfg cut d (Function.update D a none)) :=
    fun D a o ⟨i, c⟩ o' => by
      obtain ⟨x, e⟩ := o i
      obtain ⟨x', e'⟩ := o' i
      have := Ct_none.1 ((e' x').2 rfl)
      exact this.1 (((e x').1 this.2).trans ((e a).1 c).symm)
  exact verdict 𝒮.V_bd (fun t => (h.qry t).cq_bd) (fun t => (th t).cq0_bd (h.qry t)) r0
    (fun t => (th t).rest_bd (h.qry t) r0 (by rwa [s, root_eq _ _ ϱ0, Real.sq_sqrt (by positivity)])) (pj_proj _)
    (fun t => 𝒮.pj_V t fun D => Sole (cfg cut d D)) (𝒮.C0_comm d Sole)
    (fun t => ((th t).iri (h.qry t) (pj_comm _ _) (𝒮.pj_O t fun _ D => Sole (cfg cut d D)) (pj_comm _ _)
      (𝒮.pj_Q t fun D => Sole (cfg cut d D)) (𝒮.pj_O t fun a D => Sole (cfg cut d (Function.update D a none)))
      (𝒮.off d t Sole) (pj_proj _) (by rw [pj_mul, pj_mul]; exact pj_false fun b c => z _ _ c.1.1 c.1.2 c.2)
      (by rw [pj_mul, pj_mul]; exact pj_false fun b c => z _ _ c.2 c.1.2 c.1.1)).mono (s ▸ r1))
    (pj_proj _) (pj_comm _ _) _ hg b
end Stage

section game
variable (o : (X → Y) → W → ℂ) (acc : W → Prop)
/-- Take the state o H, measure sel, apply m H: the chance of acc over a uniform H. -/
def accPr (m : (X → Y) → Matrix W W ℂ) {ι : Type} [Fintype ι] (sel : W → ι) : ℝ :=
  (∑ H : X → Y, ∑ j, ∑ w, if acc w then ‖(m H *ᵥ fun w' => if sel w' = j then o H w' else 0) w‖ ^ 2 else 0)
    / Fintype.card (X → Y)
variable (cut) in
/-- The registers tup of the state o H hold preimages of the digests dg. -/
def Pre (dg : W → Fin k → Dg) (tup : W → Fin k → X) : Prop := ∀ H w, o H w ≠ 0 → ∀ j, cut (H (tup w j)) = dg w j
variable {o} {φ : S1 W X Y} (ho : Call univ φ = lift o) {m : (X → Y) → Matrix W W ℂ} {M : S1 W X Y →ₗ[ℂ] S1 W X Y}
  (hm : ∀ x g, Call univ x = lift g → Call univ (M x) = lift fun H => m H *ᵥ g H)
include ho
include hm in
theorem accPr_eq {ι : Type} [Fintype ι] (sel : W → ι) : accPr o acc m sel
    = ∑ j, ‖pj (fun b => acc b.1.1) (M (pj (fun b => sel b.1.1 = j) φ))‖ ^ 2 := by
  have c : ∀ (q : W → Prop) (x : S1 W X Y), Call univ (pj (fun b => q b.1.1) x) = pj (fun b => q b.1.1) (Call univ x) :=
    fun q x => (LinearMap.congr_fun (Call_comm fun x _ => pjW_Cs (fun w _ => q w) _).eq x).symm
  rw [accPr, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Call_uni univ).norm, c, hm _ _ (by rw [c fun w => sel w = j, ho, pj_lift fun _ w => sel w = j]),
    pj_lift fun _ w => acc w, lift_norm]
  congr 1
  exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
variable {dg : W → Fin k → Dg} {tup : W → Fin k → X} (pre : Pre cut o dg tup) (f : Flat cut p)
include pre f
theorem first (j : Fin k) {N : B1 W X Y → Prop} (hN : ∀ b v, N ((at' fun w => tup w j).set b v) ↔ N b) :
    ‖pj (fun b => ¬ Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j)) (pj N φ)‖ ^ 2 ≤ 2 * p * ‖pj N φ‖ ^ 2 := by
  have t : Bd (Qd (at' fun w => tup w j) * pj fun b : B1 W X Y => Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j)) √(p / 2) :=
    Qd_thin _ f.p0 (fun b c => (Ct_none.1 c).1 rfl) fun b => (f.many {()} (fun _ => dg b.1.1 j) (m := 1) (by simp)
      fun y c => ⟨(), by simp, (Ct_some _ _ _ _).1 c⟩).trans_eq (by rw [one_mul])
  have z := call_loc (fun w => tup w j) (fun b => ¬ Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j)) (Cs fun w => tup w j)
    (fun x _ => ⟨Cx x, univ.erase x, Cs_at _ x (p := fun w => tup w j = x) fun _ e => e, Call_erase x, fun z hz b v e => by
      simp only [at', Ct_upd (e ▸ (mem_erase.1 hz).1.symm : tup b.1.1 j ≠ z)]⟩) φ
  rw [ho, pj_supp (x := lift o) (q := fun _ => False) fun b hb => iff_false_intro (not_not.2
    ⟨_, (lift_supp hb).1 _, pre _ _ (lift_supp hb).2 j⟩), pj_false fun _ => not_false, LinearMap.zero_apply, norm_zero,
    zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero, pj_not, LinearMap.sub_apply, sub_eq_zero] at z
  have c := LinearMap.congr_fun ((at' fun w => tup w j).pj_op hN sw).eq φ
  have a := sw_fix _ t (x := pj N φ) (by
    rw [← Module.End.mul_apply _ (pj N), ← c, ← Module.End.mul_apply, ← mul_assoc, pj_comm, mul_assoc]
    exact congrArg (pj N) z.symm)
  rw [pj_not]
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by have := f.p0; positivity)]; ring
include hm in
theorem clp_core (p1 : p ≤ 1 / 6) (r0 : 0 ≤ r) (r1 : 3 * (k * p) ≤ r ^ 2) (n : ‖φ‖ ^ 2 ≤ 1) {α β c u : ℝ}
    (a : ‖pj (fun b => Co cut b.1.2) φ‖ ^ 2 ≤ α) (β0 : 0 ≤ β) (β2 : β ^ 2 = α + k * (2 * p)) (c0 : 0 ≤ c) (u0 : 0 ≤ u)
    (M0 : (Fin k → Dg) → S1 W X Y →ₗ[ℂ] S1 W X Y)
    (cm0 : ∀ d (F : (X → Fin k → Prop) → Prop), Commute (pj fun b : B1 W X Y => F (cfg cut d b.1.2)) (M0 d))
    (ver : ∀ d g, pj (fun b => Sole (cfg cut d b.1.2)) g = g → ∀ b,
      -(2 * (‖g‖ * (c * ‖g‖ + ‖pj (fun b => Sole (cfg cut d b.1.2)) b‖ + u * ‖b‖)))
        ≤ ‖pj (fun b => acc b.1.1) (M (g + b))‖ ^ 2 - ‖pj (fun b => acc b.1.1) (M0 d g)‖ ^ 2 ∧
      ‖pj (fun b => acc b.1.1) (M (g + b))‖ ^ 2 - ‖pj (fun b => acc b.1.1) (M0 d g)‖ ^ 2
        ≤ 2 * (‖g‖ * (c * ‖g‖ + ‖pj (fun b => Sole (cfg cut d b.1.2)) b‖ + u * ‖b‖)) + (u * ‖g‖ + ‖b‖) ^ 2) :
    |accPr o acc m dg - accPr o acc m fun w => (dg w, tup w)| ≤ 4 * (c + r * β + u * β) + (u + β) ^ 2 := by
  have p0 := f.p0
  have fi := fun j {N} => first ho pre f j (N := N)
  simp only [accPr_eq acc ho hm]
  set G : B1 W X Y → Prop := fun b => Is (tup b.1.1) (cfg cut (dg b.1.1) b.1.2) with hG
  have b1 : ‖pj (fun b => ¬ G b) φ‖ ^ 2 ≤ β ^ 2 := by
    refine (pj_le_or (q := fun b => Co cut b.1.2) (r := fun b => ∃ j, ¬ Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j))
      (fun b c => ?_) φ).trans (β2 ▸ add_le_add a ((pj_union (fun b c => c) φ).trans ?_))
    · by_contra e
      push Not at e
      exact c fun j x => ⟨fun k => by_contra fun ne => e.1 ⟨_, _, _, ne, k, e.2 j⟩, fun k => k ▸ e.2 j⟩
    · refine (Finset.sum_le_card_nsmul _ _ (2 * p) fun j _ => ?_).trans (by simp)
      have := fi j (N := fun _ => True) fun _ _ => Iff.rfl
      rw [pj_true fun _ => trivial] at this
      exact this.trans (mul_le_of_le_one_right (by positivity) n)
  have b2 : ‖pj (fun b => Sole (cfg cut (dg b.1.1) b.1.2) ∧ ¬ G b) φ‖ ^ 2 ≤ (r * β) ^ 2 := by
    refine (pj_union (r := fun j b => ¬ Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j) ∧
      ∃ x, x ≠ tup b.1.1 j ∧ Ct cut b.1.2 x (dg b.1.1 j)) (fun b c => ?_) φ).trans
      ((Finset.sum_le_card_nsmul _ _ (3 * p * β ^ 2) fun j _ => ?_).trans ?_)
    · by_contra e
      refine c.2 fun j => ?_
      obtain ⟨x, o⟩ := c.1 j
      obtain rfl : x = tup b.1.1 j := by_contra fun ne => e ⟨j, fun k => ne ((o _).1 k).symm, x, ne, (o x).2 rfl⟩
      exact o
    · have k1 := fi j (N := fun b => ∃ x, x ≠ tup b.1.1 j ∧ Ct cut b.1.2 x (dg b.1.1 j)) fun b v =>
        exists_congr fun x => and_congr_right fun ne => Ct_upd ne _ _
      rw [← Module.End.mul_apply, pj_mul] at k1
      have k2 := pj_le_or (p := fun b : B1 W X Y => ∃ x, x ≠ tup b.1.1 j ∧ Ct cut b.1.2 x (dg b.1.1 j))
        (q := fun b => Co cut b.1.2) (r := fun b => ¬ Ct cut b.1.2 (tup b.1.1 j) (dg b.1.1 j) ∧
          ∃ x, x ≠ tup b.1.1 j ∧ Ct cut b.1.2 x (dg b.1.1 j)) (fun b ⟨x, ne, c⟩ => (Classical.em _).imp
            (fun e => ⟨_, _, _, ne, c, e⟩) fun e => ⟨e, x, ne, c⟩) φ
      have k3 : 0 ≤ k * (2 * p) := by positivity
      have k4 := mul_le_mul_of_nonneg_right p1 (sq_nonneg
        ‖pj (fun b : B1 W X Y => ∃ x, x ≠ tup b.1.1 j ∧ Ct cut b.1.2 x (dg b.1.1 j)) φ‖)
      refine k1.trans ((mul_le_mul_of_nonneg_left (show _ ≤ 3 / 2 * β ^ 2 by linarith) (by positivity)).trans_eq (by ring))
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right r1 (sq_nonneg β)]
  have run := fun (ι : Type) [Fintype ι] (sel : W → ι) (dd : ι → Fin k → Dg) (hd : ∀ w, dd (sel w) = dg w) =>
    fam (β := β) (γ := r * β) _ _ _ _ c0 u0 β0 (by positivity)
      ((pj_parts (fun b : B1 W X Y => sel b.1.1) _).trans_le (((pj_proj G).le φ).trans n))
      ((pj_parts (fun b : B1 W X Y => sel b.1.1) _).trans_le b1)
      (le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
        simp only [← Module.End.mul_apply, pj_mul]
        congr 3
        exact pj_congr fun b => ⟨fun c => ⟨c.2.1, by rw [← hd, c.2.1]; exact c.1, c.2.2⟩,
          fun c => ⟨by rw [← c.1, hd]; exact c.2.1, c.1, c.2.2⟩⟩))
        ((pj_parts (fun b : B1 W X Y => sel b.1.1) _).trans_le b2))
      fun j => ver (dd j) (pj (fun b => sel b.1.1 = j) (pj G φ)) (by
        rw [← Module.End.mul_apply _ (pj G), pj_mul, ← Module.End.mul_apply, pj_mul_of' fun b c l =>
          ⟨_, by rw [← c.1, hd]; exact c.2 l⟩]) (pj (fun b => sel b.1.1 = j) (pj (fun b => ¬ G b) φ))
  have sp : pj G φ + pj (fun b => ¬ G b) φ = φ := by rw [pj_not]; simp
  have g2 := run _ dg (fun d => d) fun _ => rfl
  have g1 := run _ (fun w => (dg w, tup w)) Prod.fst fun _ => rfl
  clear run fi
  simp only [← map_add, sp, Finset.sum_sub_distrib] at g1 g2
  have e : ∑ d, ‖pj (fun b => acc b.1.1) (M0 d (pj (fun b => dg b.1.1 = d) (pj G φ)))‖ ^ 2
      = ∑ j : (Fin k → Dg) × (Fin k → X), ‖pj (fun b => acc b.1.1) (M0 j.1
        (pj (fun b => (dg b.1.1, tup b.1.1) = j) (pj G φ)))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    have uq : ∀ (x x' : Fin k → X) c, Is x c → Is x' c → x = x' := fun x x' c a a' =>
      funext fun l => (a' l _).1 ((a l _).2 rfl)
    have cm : ∀ (F : (X → Fin k → Prop) → Prop) y, pj (fun b : B1 W X Y => F (cfg cut d b.1.2))
        (pj (fun b => acc b.1.1) (M0 d y))
        = pj (fun b => acc b.1.1) (M0 d (pj (fun b => F (cfg cut d b.1.2)) y)) := fun F =>
      LinearMap.congr_fun (Commute.mul_right (show Commute (pj fun b : B1 W X Y => F (cfg cut d b.1.2))
        (pj fun b => acc b.1.1) from pj_comm _ _)
        (cm0 d F)).eq
    have s := (pj_orth (p := fun x (b : B1 W X Y) => Is x (cfg cut d b.1.2)) fun x x' b => uq x x' _).norm_sum univ
      (pj (fun b => acc b.1.1) (M0 d (pj (fun b => dg b.1.1 = d) (pj G φ))))
    rw [pj_sum univ (p := fun x (b : B1 W X Y) => Is x (cfg cut d b.1.2)) fun x _ x' _ b => uq x x' _,
      cm fun c => ∃ x ∈ univ, Is x c] at s
    simp only [fun x => cm (Is x), ← Module.End.mul_apply (pj _) (pj _) φ, pj_mul] at s ⊢
    rw [pj_congr (p := fun b : B1 W X Y => (∃ x ∈ univ, Is x (cfg cut d b.1.2)) ∧ dg b.1.1 = d ∧ G b)
      (q := fun b => dg b.1.1 = d ∧ G b) fun b => and_iff_right_of_imp fun c => ⟨tup b.1.1, mem_univ _, by rw [← c.1]; exact c.2⟩] at s
    refine s.trans (Finset.sum_congr rfl fun x _ => ?_)
    congr 5
    exact pj_congr fun b => ⟨fun c => ⟨Prod.ext c.2.1 (uq _ _ _ (by rw [← c.2.1]; exact c.2.2) c.1), c.2.2⟩, fun c => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj c.1
      exact ⟨by rw [← e1, ← e2]; exact c.2, e1, c.2⟩⟩
  rw [e] at g2
  rw [abs_le]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
end game

/-- The collapsing bound with k sessions, single queries. -/
theorem clp_le {𝒮 𝒯 : Stage W X Y} {i : W → ℂ} (acc : W → Prop) {dg : W → Fin k → Dg} {tup : W → Fin k → X}
    (pre : Pre cut (𝒮.out i) dg tup) (f : Flat cut p) (h : 𝒮.Bal κ) (h' : 𝒯.Bal κ) (hi : ∑ w, ‖i w‖ ^ 2 = 1)
    (p1 : p ≤ 1 / 6) (r0 : 0 ≤ r) (r1 : 3 * (k * p) ≤ r ^ 2)
    (r2 : (2 * κ ^ 2 + 1) * (k * p) + (3 * (k * p)) ^ 2 + √((2 * κ ^ 2 + 1) * (k * p)) * (3 * (k * p)) ≤ r ^ 2)
    {β u : ℝ} (hβ : β = √((4 / 9 * (2 * κ ^ 2 + 1) * 𝒮.q ^ 3 + 2 * k) * p)) (hu : u = (𝒯.q + 1) * r) :
    |accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)|
      ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 := by
  have p0 := f.p0
  have β0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
  have a := pow_le_pow_left₀ (norm_nonneg _) (Stage.co_le h hi f) 2
  rw [Real.sq_sqrt (by positivity)] at a
  refine (clp_core acc (𝒮.call_ψ i) (fun x g e => 𝒯.exact e 𝒯.q) pre f p1 r0 r1
    (pow_le_one₀ (norm_nonneg _) (Stage.ψ_le h hi 𝒮.q)) a β0 (by rw [hβ, Real.sq_sqrt (by positivity)]; ring)
    (by positivity) (by positivity) _ (fun d F => prd_comm (fun t => 𝒯.pj_V t fun D => F (cfg cut d D)) (𝒯.C0_comm d F) _)
    fun d g hg b => Stage.second h' f r0 r1 r2 acc d hg b).trans ?_
  have q0 : (0 : ℝ) ≤ 𝒯.q := Nat.cast_nonneg _
  have m1 : 0 ≤ 𝒯.q * r ^ 2 := by positivity
  have m2 : 0 ≤ r * β := by positivity
  rw [hu]
  nlinarith [sq_nonneg r]

end QueryEngine
