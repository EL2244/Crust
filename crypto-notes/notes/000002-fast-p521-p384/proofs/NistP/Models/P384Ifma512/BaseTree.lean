import NistP.Models.P384Ifma512.BaseModel
import NistP.Formulas.OverRep
import NistP.Scalar.WindowGroup
import Mathlib.Tactic.IntervalCases

/-!
# The tree and the join of `[k]G` add points

The statements hold on any curve over any field of characteristic not 2.
-/
namespace NistP.Models.P384Ifma512

variable {F : Type} [Field F] [DecidableEq F] {a b : F}

theorem den_ne {A B : Pt a b} {f X₁ N₁ X₂ N₂ : F} (hf : f ≠ 0) (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (ok : AddOk A B) : X₁ - X₂ ≠ 0 :=
  (Over.sub_ne_zero_iff hf h₁ h₂).2 ⟨sub_ne_zero.2 ok.ne, ok.add_ne⟩

omit [DecidableEq F] in
theorem over_one {A : Pt a b} {x y : F} (h : IsAff A x y) : Over A 1 x (2 * y) :=
  .of_isAff h (by ring) (by ring)

/-- A sum of the first level, from affine points. -/
theorem sum_affine (h2 : (2 : F) ≠ 0) {A B : Pt a b} {x₁ y₁ x₂ y₂ l p u v : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (hp : p = (x₁ - x₂) * l) (h0 : p ≠ 0) (hu : u = l * (y₂ - y₁))
    (hv : v = p * p * (-x₁ - x₂)) :
    Over (A + B) p (u * u + v) (u * (2 * (u * u) + 3 * v) + (-y₁ - y₂) * (p * (p * p))) := by
  subst hu hv
  exact (Over.chord h2 (over_one h₁) (over_one h₂) l p (-2 * (l * (y₂ - y₁))) h0 (by ring) hp (by ring)
    (by ring) (by subst hp; ring)).1

/-- A sum of a later level, from twice the y-coordinates: the scale grows by `2 c`. -/
theorem sum_over (h2 : (2 : F) ≠ 0) {A B : Pt a b} {f X₁ N₁ X₂ N₂ l c u v : F} (h₁ : Over A f X₁ N₁)
    (h₂ : Over B f X₂ N₂) (hc : c = (X₁ - X₂) * l) (hf : f ≠ 0) (h0 : c ≠ 0) (hu : u = (N₂ - N₁) * l)
    (hv : v = (-X₁ - X₂) * (4 * (c * c))) :
    Over (A + B) (f * (2 * c)) (u * u + v) (u * (2 * (u * u) + 3 * v) + (-N₁ - N₂) * (c * (4 * (c * c)))) := by
  subst hu hv
  exact (Over.chord h2 h₁ h₂ (2 * l) (2 * c) (-2 * ((N₂ - N₁) * l)) (mul_ne_zero hf (mul_ne_zero h2 h0)) rfl
    (by rw [hc]; ring) (by ring) (by ring) (by subst hc; ring)).1

/-- No addition in the tree over the eight points `Q 0, .., Q 7` is exceptional. -/
structure TreeOk {G : Type*} [AddCommGroup G] (Q : ℕ → G) : Prop where
  a0 : AddOk (Q 0) (Q 1)
  a1 : AddOk (Q 2) (Q 3)
  a2 : AddOk (Q 4) (Q 5)
  a3 : AddOk (Q 6) (Q 7)
  b0 : AddOk (Q 0 + Q 1) (Q 2 + Q 3)
  b1 : AddOk (Q 4 + Q 5) (Q 6 + Q 7)
  c : AddOk (Q 0 + Q 1 + (Q 2 + Q 3)) (Q 4 + Q 5 + (Q 6 + Q 7))

/-- The sum of the eight points. -/
def treeSum {G : Type*} [AddCommGroup G] (Q : ℕ → G) : G :=
  Q 0 + Q 1 + (Q 2 + Q 3) + (Q 4 + Q 5 + (Q 6 + Q 7))

variable {t : Tree F} {x y : ℕ → ℕ → F}

/-- One lane: the product `g` of its denominators is not zero, and for any factor `W ≠ 0` from the other lanes the
result is the sum over the scale `4 g W`. -/
theorem Tree.Lane.sum (h2 : (2 : F) ≠ 0) {l : ℕ} (e : t.Lane x y l) (h3 : t.P3 l = t.P l * t.P2 l)
    {Q : ℕ → Pt a b} (hQ : ∀ r < 8, IsAff (Q r) (x r l) (y r l)) (ok : TreeOk Q) :
    t.g l ≠ 0 ∧ (t.W l ≠ 0 → Over (treeSum Q) (4 * (t.g l * t.W l)) (t.X l) (t.Y l)) := by
  have q0 := hQ 0 (by decide); have q1 := hQ 1 (by decide); have q2 := hQ 2 (by decide)
  have q3 := hQ 3 (by decide); have q4 := hQ 4 (by decide); have q5 := hQ 5 (by decide)
  have q6 := hQ 6 (by decide); have q7 := hQ 7 (by decide)
  have n0 : t.h0 l ≠ 0 := e.h0 ▸ den_ne one_ne_zero (over_one q0) (over_one q1) ok.a0
  have n1 : t.h1 l ≠ 0 := e.h1 ▸ den_ne one_ne_zero (over_one q2) (over_one q3) ok.a1
  have n2 : t.h2 l ≠ 0 := e.h2 ▸ den_ne one_ne_zero (over_one q4) (over_one q5) ok.a2
  have n3 : t.h3 l ≠ 0 := e.h3 ▸ den_ne one_ne_zero (over_one q6) (over_one q7) ok.a3
  have ep : t.p l = t.h0 l * t.h1 l * t.h2 l * t.h3 l := by rw [e.p, e.l3, e.h01]
  have np : t.p l ≠ 0 := ep ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3
  have s0 := sum_affine h2 q0 q1 (l := t.l0 l) (u := t.u0 l) (v := t.v0 l)
    (by rw [← e.h0, ep, e.l0, e.h23]; ring) np (by rw [e.u0, e.d0]) (by rw [e.v0, e.p2, e.s0])
  have s1 := sum_affine h2 q2 q3 (l := t.l1 l) (u := t.u1 l) (v := t.v1 l)
    (by rw [← e.h1, ep, e.l1, e.h23]; ring) np (by rw [e.u1, e.d1]) (by rw [e.v1, e.p2, e.s1])
  have s2 := sum_affine h2 q4 q5 (l := t.l2 l) (u := t.u2 l) (v := t.v2 l)
    (by rw [← e.h2, ep, e.l2, e.h01]; ring) np (by rw [e.u2, e.d2]) (by rw [e.v2, e.p2, e.s2])
  have s3 := sum_affine h2 q6 q7 (l := t.l3 l) (u := t.u3 l) (v := t.v3 l)
    (by rw [← e.h3, e.p]; ring) np (by rw [e.u3, e.d3]) (by rw [e.v3, e.p2, e.s3])
  rw [← e.p2, ← e.p3] at s0 s1 s2 s3
  rw [← e.r0, ← e.w0, ← e.X0, ← e.N0] at s0
  rw [← e.r1, ← e.w1] at s1
  rw [← e.r2, ← e.w2, ← e.X2, ← e.N2] at s2
  rw [← e.r3, ← e.w3] at s3
  have eH0 : t.H0 l = t.X0 l - (t.u1 l * t.u1 l + t.v1 l) := by rw [e.H0]; ring
  have eH1 : t.H1 l = t.X2 l - (t.u3 l * t.u3 l + t.v3 l) := by rw [e.H1]; ring
  have m0 : t.H0 l ≠ 0 := eH0 ▸ den_ne np s0 s1 ok.b0
  have m1 : t.H1 l ≠ 0 := eH1 ▸ den_ne np s2 s3 ok.b1
  have nP : t.P l ≠ 0 := e.P ▸ mul_ne_zero m0 m1
  have e3 : t.P3 l = t.P l * (4 * (t.P l * t.P l)) := by rw [h3, e.P2, e.PP]
  have z0 := sum_over h2 s0 s1 (l := t.H1 l) (u := t.U0 l) (v := t.V0 l) (by rw [← eH0, e.P]) np nP
    (by rw [e.U0, e.E0]) (by rw [e.V0, e.S0, e.P2, e.PP]; ring)
  have z1 := sum_over h2 s2 s3 (l := t.H0 l) (u := t.U1 l) (v := t.V1 l) (by rw [← eH1, e.P]; ring) np nP
    (by rw [e.U1, e.E1]) (by rw [e.V1, e.S1, e.P2, e.PP]; ring)
  replace z0 := z0.congr rfl rfl e.Y0 (N' := t.M0 l) (by rw [e.M0, e.W0, e.R0, e3]; ring)
  replace z1 := z1.congr rfl rfl rfl (N' := t.U1 l * t.W1 l + t.R1 l * t.P3 l) (by rw [e.W1, e.R1, e3]; ring)
  have nf : t.p l * (2 * t.P l) ≠ 0 := mul_ne_zero np (mul_ne_zero h2 nP)
  have eh : t.h l = t.Y0 l - (t.U1 l * t.U1 l + t.V1 l) := by rw [e.h]; ring
  have nh : t.h l ≠ 0 := eh ▸ den_ne nf z0 z1 ok.c
  refine ⟨by rw [e.g, e.pP]; exact mul_ne_zero (mul_ne_zero np nP) nh, fun hW => ?_⟩
  have := sum_over h2 z0 z1 (l := t.W l) (c := t.C l) (u := t.U l) (v := t.V l) (by rw [← eh, e.C]; ring) nf
    (e.C ▸ mul_ne_zero hW nh) (by rw [e.U, e.e]; ring) (by rw [e.V, e.s, e.c2, e.CC]; ring)
  exact this.congr rfl (by rw [e.g, e.pP, e.C]; ring) e.X (by rw [e.Y, e.w, e.r, e.c3, e.c2, e.CC]; ring)

omit [DecidableEq F] in
/-- The moves between lanes: the idle lanes make `P P2`, and `g W` is the product of `g` over all lanes. -/
theorem Tree.across (e : ∀ l < 8, t.Lane x y l) :
    (∀ l < 8, t.P3 l = t.P l * t.P2 l) ∧ (∀ l < 8, t.g l * t.W l = t.k2 0 * t.k2 4) ∧
      t.k2 0 * t.k2 4 = t.g 0 * t.g 1 * t.g 2 * t.g 3 * t.g 4 * t.g 5 * t.g 6 * t.g 7 := by
  have g1 := fun l h => (e l h).g1
  have pb := fun l h => (e l h).pb
  have k2 := fun l h => (e l h).k2
  have A : ∀ l < 8, t.A l = blend t.g t.P l * blend t.g1 t.P2 l := fun l h => by
    rw [(e l h).A, (e l h).oa, (e l h).ob]
  have B : ∀ l < 8, t.B l = blend t.P (perm t.A [0, 0, 2, 2, 4, 4, 6, 6]) l * blend t.P2 t.pb l := fun l h => by
    rw [(e l h).B, (e l h).pa, (e l h).pq]
  have k0 : t.k2 0 = t.g 4 * t.g 5 * (t.g 6 * t.g 7) := by simp [k2, B, A, pb, g1, perm, blend]
  have k4 : t.k2 4 = t.g 0 * t.g 1 * (t.g 2 * t.g 3) := by simp [k2, B, A, pb, g1, perm, blend]
  refine ⟨fun l h => ?_, fun l h => ?_, by rw [k0, k4]; ring⟩
  · rw [(e l h).P3]
    interval_cases l <;> simp [A, B, blend]
  · rw [(e l h).W, (e l h).v, k0, k4]
    interval_cases l <;> simp only [k2, B, A, pb, g1, perm, blend, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceMod, Nat.reduceLT, reduceIte, Nat.ofNat_pos, Nat.one_lt_ofNat, zero_ne_one, Nat.zero_mod] <;>
      ring

/-- STATUS: If no addition in the trees of the eight lanes is exceptional, the scale `4 k2₀ k2₄` is not zero and
every lane holds the sum of its eight points over it. -/
theorem Tree.correct (h2 : (2 : F) ≠ 0) (e : ∀ l < 8, t.Lane x y l) {Q : ℕ → ℕ → Pt a b}
    (hQ : ∀ l < 8, ∀ r < 8, IsAff (Q l r) (x r l) (y r l)) (ok : ∀ l < 8, TreeOk (Q l)) :
    4 * (t.k2 0 * t.k2 4) ≠ 0 ∧ ∀ l < 8, Over (treeSum (Q l)) (4 * (t.k2 0 * t.k2 4)) (t.X l) (t.Y l) := by
  obtain ⟨h3, hW, hk⟩ := Tree.across e
  have s := fun l h => (e l h).sum h2 (h3 l h) (hQ l h) (ok l h)
  have nk : t.k2 0 * t.k2 4 ≠ 0 := by
    rw [hk]; simp only [ne_eq, mul_eq_zero, not_or]
    simp [fun l h => (s l h).1]
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  exact ⟨mul_ne_zero h4 nk, fun l h => hW l h ▸ (s l h).2 (right_ne_zero_of_mul (hW l h ▸ nk))⟩

/-- STATUS: One step of the join takes `R` and `-A` to `2 R + A`, unless `A = R` or the result is the point at
infinity. -/
theorem joinStep_correct (h2 : (2 : F) ≠ 0) {R A : Pt a b} {s X Y Z v w : F} (hz : s * Z ≠ 0)
    (hR : Over R (s * Z) X Y) (hA : Over (-A) (s * Z) v w) (h₁ : R ≠ A) (h₂ : R + R + A ≠ 0) :
    s * (joinStep X Y Z v w).2.2 ≠ 0 ∧
      Over (R + R + A) (s * (joinStep X Y Z v w).2.2) (joinStep X Y Z v w).1 (joinStep X Y Z v w).2.1 := by
  have hA' := hA.neg
  rw [neg_neg] at hA'
  have hE := (Over.twice_add_ne_zero_iff h2 hz hR hA').2 ⟨sub_ne_zero.2 h₁.symm, h₂⟩
  have e : s * (joinStep X Y Z v w).2.2 =
      s * Z * (((-w - Y) ^ 2 - 4 * (v - X) ^ 2 * (v + 2 * X)) * 1) := by simp only [joinStep]; ring
  have hz' : s * (joinStep X Y Z v w).2.2 ≠ 0 := by rw [e, mul_one]; exact mul_ne_zero hz hE
  exact ⟨hz', Over.twice_add h2 hR hA' _ 1 _ hz' e rfl rfl (by simp only [joinStep]; ring)
    (by simp only [joinStep]; ring)⟩

/-- STATUS: Horner's rule across the lanes: from `R 0` in lane 7 and `-A j` in lane `j < 7`, all over one scale, the join
gives Jacobian coordinates of `R 7`, where `R (i + 1) = 2 R i + A (6 - i)`, if no step is exceptional. -/
theorem join_correct (h2 : (2 : F) ≠ 0) {R A : ℕ → Pt a b} {x y k2 : ℕ → F} (hs : 4 * (k2 0 * k2 4) ≠ 0)
    (h7 : Over (R 0) (4 * (k2 0 * k2 4)) (x 7) (y 7)) (hA : ∀ j < 7, Over (-A j) (4 * (k2 0 * k2 4)) (x j) (y j))
    (hR : ∀ i < 7, R (i + 1) = R i + R i + A (6 - i) ∧ R i ≠ A (6 - i) ∧ R (i + 1) ≠ 0) :
    Rep.jac (R 7) (join x y k2).1 (join x y k2).2.1 (join x y k2).2.2 := by
  have key : ∀ i ≤ 7, 4 * (k2 0 * k2 4) * (joinState x y i).2.2 ≠ 0 ∧
      Over (R i) (4 * (k2 0 * k2 4) * (joinState x y i).2.2) (joinState x y i).1 (joinState x y i).2.1 := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa only [joinState, mul_one] using ⟨hs, h7⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨b1, b2, b3⟩ := hR i (by omega)
      rw [b1] at b3 ⊢
      exact joinStep_correct h2 a1 a2 ((hA _ (by omega)).lift _ rfl (by ring) (by ring)) b2 b3
  obtain ⟨a1, a2⟩ := key 7 le_rfl
  refine Over.jac h2 (a2.lift 2 ?_ ?_ ?_) ?_ <;> simp only [join]
  · ring
  · ring
  · ring
  · intro h; exact mul_ne_zero a1 h2 (by linear_combination h)

end NistP.Models.P384Ifma512
