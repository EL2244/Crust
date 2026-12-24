import Model.Lighter.AsHid3
/-! Norms over hidden coordinates on both grids, and a small calculus of norms. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

/-- The norm of F is at most a. -/
def N2 {α : Type} (E : (α → ℝ) → ℝ) (F : α → ℝ) (a : ℝ) : Prop := 0 ≤ a ∧ E (fun x => F x * F x) ≤ a * a
section
variable {α : Type} {E : (α → ℝ) → ℝ} {F G : α → ℝ} {a c : ℝ}
theorem N2.add (hE : Mean E) (h : N2 E F a) (k : N2 E G c) : N2 E (fun x => F x + G x) (a + c) := by
  have m := (Pos.of_mean hE).mink 1 (by omega) F G h.1 k.1 (by simp only [pow21]; exact h.2) (by simp only [pow21]; exact k.2)
  simp only [pow21] at m
  exact ⟨by have := h.1; have := k.1; grind, m⟩
theorem N2.smul (hE : Mean E) (hc : 0 ≤ c) (h : N2 E F a) : N2 E (fun x => c * F x) (c * a) := by
  refine ⟨mul_nonneg' hc h.1, ?_⟩
  have e : (fun x => c * F x * (c * F x)) = fun x => (c * c) * (F x * F x) := by funext x; grind
  rw [e, hE.smul]
  have := mul_le_left (sq_nn c) h.2
  grind
theorem N2.const (hE : Mean E) (hc : 0 ≤ c) : N2 E (fun _ => c) c := ⟨hc, by rw [hE.const]; exact Std.le_refl _⟩
theorem N2.le (h : N2 E F a) (hc : a ≤ c) : N2 E F c :=
  ⟨Std.le_trans h.1 hc, Std.le_trans h.2 (Noise.mul_le_mul4 h.1 hc h.1 hc)⟩
theorem N2.of_sq (hE : Mean E) (h : N2 E G a) (hF : ∀ x, F x * F x ≤ G x * G x) : N2 E F a :=
  ⟨h.1, Std.le_trans (hE.mono _ _ hF) h.2⟩
end

theorem mE (p : Part) (L : Rat) (N : Nat) : Mean (E1p p L N) := (p.gr L).mean_E p.n N
theorem mEA (p : Part) (L : Rat) (N : Nat) : Mean (EAp p L N) := mean_EA _ _ _
theorem sqrt_eq_of {x y : ℝ} (hy : 0 ≤ y) (h : x = y * y) : sqrt x = y := by rw [h]; exact sqrt_mul_self hy

section
variable {E : ((Nat → ℝ) → ℝ) → ℝ} {vs : Nat → Bool}
theorem Ga_add (hE : Mean E) (G H : (Nat → ℝ) → ℝ) (y : Nat → ℝ) : Ga E vs (fun z => G z + H z) y ≤ Ga E vs G y + Ga E vs H y := by
  have g := Ga_spec (vs := vs) hE G y
  have h := Ga_spec (vs := vs) hE H y
  have s := Ga_spec (vs := vs) hE (fun z => G z + H z) y
  have k := N2.add hE (F := fun y' => G (merge vs y y')) (G := fun y' => H (merge vs y y'))
    ⟨g.1, by rw [g.2]; exact Std.le_refl _⟩ ⟨h.1, by rw [h.2]; exact Std.le_refl _⟩
  apply le_of_sq k.1
  rw [s.2]; exact k.2
theorem N2_Ga (hE : Mean E) (hm : ∀ G, E (fun y => E (fun y' => G (merge vs y y'))) = E G) {G : (Nat → ℝ) → ℝ} {a : ℝ}
    (h : N2 E G a) : N2 E (Ga E vs G) a := ⟨h.1, Std.le_trans (E_Ga_sq hE hm G) h.2⟩
end

theorem merge_sub (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (y y' : Nat → ℝ) :
    merge (vis p.d b) (sub p L ν b y) y' = sub p L ν b (merge (vis p.d b) y y') := by
  funext i
  unfold merge sub vis Part.dh selI
  dsimp only
  generalize b (i / p.d) = o
  cases o with
  | some j => rfl
  | none =>
    show y' i = y' i - ((0 : Int) : ℝ) * _ / _
    rw [Ring.intCast_zero, Semiring.zero_mul, Field.div_eq_mul_inv, Semiring.zero_mul]
    grind
theorem Ga_sub (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (E : ((Nat → ℝ) → ℝ) → ℝ) (G : (Nat → ℝ) → ℝ) (y : Nat → ℝ) :
    Ga E (vis p.d b) G (sub p L ν b y) = Ga E (vis p.d b) (fun u => G (sub p L ν b u)) y := by
  unfold Ga ER; simp only [merge_sub]

variable (R : Row) (N : Nat) (b : Pat)
theorem mg_sub (ν : Sh) (y y' : XR) : mg R b (sub2 R ν b y) y' = sub2 R ν b (mg R b y y') := by
  unfold mg sub2; simp only [merge_sub]
theorem ER2_sub (ν : Sh) (G : XR → ℝ) (y : XR) : ER2 R N b G (sub2 R ν b y) = ER2 R N b (fun u => G (sub2 R ν b u)) y := by
  unfold ER2; simp only [mg_sub]
theorem Ga2_sub (ν : Sh) (G : XR → ℝ) (y : XR) : Ga2 R N b G (sub2 R ν b y) = Ga2 R N b (fun u => G (sub2 R ν b u)) y := by
  unfold Ga2; rw [ER2_sub]
theorem Ga2_spec (G : XR → ℝ) (y : XR) : 0 ≤ Ga2 R N b G y ∧ Ga2 R N b G y * Ga2 R N b G y = ER2 R N b (fun z => G z * G z) y :=
  sqrt_spec ((Pos.of_mean (mean_EE R N)).nonneg (fun _ => sq_nn _))
theorem ab_ER2_le (G : XR → ℝ) (y : XR) : ab (ER2 R N b G y) ≤ Ga2 R N b G y := by
  have s := Ga2_spec R N b G y
  apply le_of_sq s.1
  rw [ab_sq, s.2]
  exact jensen_sq (mean_EE R N) (fun y' => G (mg R b y y'))
theorem Ga2_add (G H : XR → ℝ) (y : XR) : Ga2 R N b (fun z => G z + H z) y ≤ Ga2 R N b G y + Ga2 R N b H y := by
  have g := Ga2_spec R N b G y
  have h := Ga2_spec R N b H y
  have s := Ga2_spec R N b (fun z => G z + H z) y
  have k := N2.add (mean_EE R N) (F := fun y' => G (mg R b y y')) (G := fun y' => H (mg R b y y'))
    ⟨g.1, by rw [g.2]; exact Std.le_refl _⟩ ⟨h.1, by rw [h.2]; exact Std.le_refl _⟩
  apply le_of_sq k.1
  rw [s.2]; exact k.2
theorem Ga2_mul (G H : (Nat → ℝ) → ℝ) (y : XR) : Ga2 R N b (fun z => G z.1 * H z.2) y
    = Ga (E1p R.p1 R.L N) (vis R.p1.d b) G y.1 * Ga (E1p R.p2 R.L N) (vis R.p2.d b) H y.2 := by
  have g := Ga_spec (vs := vis R.p1.d b) (mE R.p1 R.L N) G y.1
  have h := Ga_spec (vs := vis R.p2.d b) (mE R.p2 R.L N) H y.2
  have t := EE_two R N (fun u => G (merge (vis R.p1.d b) y.1 u) * G (merge (vis R.p1.d b) y.1 u))
    (fun u => H (merge (vis R.p2.d b) y.2 u) * H (merge (vis R.p2.d b) y.2 u))
  apply sqrt_eq_of (mul_nonneg' g.1 h.1)
  have e : ER2 R N b (fun z => G z.1 * H z.2 * (G z.1 * H z.2)) y = EE R N (fun u =>
      G (merge (vis R.p1.d b) y.1 u.1) * G (merge (vis R.p1.d b) y.1 u.1) * (H (merge (vis R.p2.d b) y.2 u.2) * H (merge (vis R.p2.d b) y.2 u.2))) := by
    unfold ER2 mg; congr 1; funext u; grind
  rw [e, t]
  have g2 : E1p R.p1 R.L N (fun u => G (merge (vis R.p1.d b) y.1 u) * G (merge (vis R.p1.d b) y.1 u)) = _ := g.2.symm
  have h2 : E1p R.p2 R.L N (fun u => H (merge (vis R.p2.d b) y.2 u) * H (merge (vis R.p2.d b) y.2 u)) = _ := h.2.symm
  rw [g2, h2]; grind
theorem Ga_one {E : ((Nat → ℝ) → ℝ) → ℝ} (hE : Mean E) (vs : Nat → Bool) (y : Nat → ℝ) : Ga E vs (fun _ => 1) y = 1 := by
  apply sqrt_eq_of (by grind)
  unfold ER; rw [hE.const]
theorem Ga2_fst (G : (Nat → ℝ) → ℝ) (y : XR) : Ga2 R N b (fun z => G z.1) y = Ga (E1p R.p1 R.L N) (vis R.p1.d b) G y.1 := by
  have t := Ga2_mul R N b G (fun _ => 1) y
  rw [Ga_one (mE R.p2 R.L N)] at t
  simpa only [Semiring.mul_one] using t
theorem Ga2_snd (H : (Nat → ℝ) → ℝ) (y : XR) : Ga2 R N b (fun z => H z.2) y = Ga (E1p R.p2 R.L N) (vis R.p2.d b) H y.2 := by
  have t := Ga2_mul R N b (fun _ => 1) H y
  rw [Ga_one (mE R.p1 R.L N)] at t
  simpa only [Semiring.one_mul] using t
theorem Ga2_three (G G' H H' : (Nat → ℝ) → ℝ) (y : XR) : Ga2 R N b (fun z => G z.1 + (H z.2 + G' z.1 * H' z.2)) y
    ≤ Ga (E1p R.p1 R.L N) (vis R.p1.d b) G y.1 + (Ga (E1p R.p2 R.L N) (vis R.p2.d b) H y.2
      + Ga (E1p R.p1 R.L N) (vis R.p1.d b) G' y.1 * Ga (E1p R.p2 R.L N) (vis R.p2.d b) H' y.2) := by
  have a := Ga2_add R N b (fun z => G z.1) (fun z => H z.2 + G' z.1 * H' z.2) y
  have c := Ga2_add R N b (fun z => H z.2) (fun z => G' z.1 * H' z.2) y
  rw [Ga2_fst] at a
  rw [Ga2_snd, Ga2_mul] at c
  grind
theorem N2_Ga2 {G : XR → ℝ} {a : ℝ} (h : N2 (EE R N) G a) : N2 (EE R N) (Ga2 R N b G) a := by
  refine ⟨h.1, Std.le_trans (Std.le_of_eq ?_) h.2⟩
  rw [← EE_merge R N b (fun z => G z * G z)]
  congr 1; funext y; exact (Ga2_spec R N b G y).2
theorem EA_fst (F : (Nat → Int) → ℝ) : R.EA N (fun k => F k.1) = EAp R.p1 R.L N F := by
  have t := EA_two R N F (fun _ => 1)
  rw [(mEA _ _ _).const] at t
  simpa only [Semiring.mul_one] using t
theorem EA_snd (F : (Nat → Int) → ℝ) : R.EA N (fun k => F k.2) = EAp R.p2 R.L N F := by
  have t := EA_two R N (fun _ => 1) F
  rw [(mEA _ _ _).const] at t
  simpa only [Semiring.one_mul] using t
theorem N2_fst {F : (Nat → Int) → ℝ} {a : ℝ} (h : N2 (EAp R.p1 R.L N) F a) : N2 (R.EA N) (fun k => F k.1) a :=
  ⟨h.1, by rw [EA_fst R N (fun k => F k * F k)]; exact h.2⟩
theorem N2_snd {F : (Nat → Int) → ℝ} {a : ℝ} (h : N2 (EAp R.p2 R.L N) F a) : N2 (R.EA N) (fun k => F k.2) a :=
  ⟨h.1, by rw [EA_snd R N (fun k => F k * F k)]; exact h.2⟩
theorem two_sq (G H : (Nat → ℝ) → ℝ) : EE R N (fun y => (G y.1 + H y.2) * (G y.1 + H y.2))
    = E1p R.p1 R.L N (fun u => G u * G u) + E1p R.p2 R.L N (fun u => H u * H u) + 2 * (E1p R.p1 R.L N G * E1p R.p2 R.L N H) := by
  have M := mean_EE R N
  have a := EE_two R N (fun u => G u * G u) (fun _ => 1)
  have c := EE_two R N (fun _ => 1) (fun u => H u * H u)
  have d := EE_two R N G H
  rw [(mE R.p2 R.L N).const] at a
  rw [(mE R.p1 R.L N).const] at c
  have e : (fun y : XR => (G y.1 + H y.2) * (G y.1 + H y.2))
      = fun y => (G y.1 * G y.1 * 1 + 1 * (H y.2 * H y.2)) + 2 * (G y.1 * H y.2) := by funext y; grind
  rw [e, M.add, M.add, M.smul 2, a, c, d]
  grind
theorem N2_two {G H : (Nat → ℝ) → ℝ} {a c x z s e : ℝ} (e0' : 0 ≤ e) (e1 : e ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hx : 0 ≤ x ∧ x ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) (h : a * a + c * c + 2 * (x * z) ≤ s * s) {η : ℝ} (hη : 0 ≤ η)
    (hη2 : 2 * ((x + η) * (z + η)) ≤ 2 * (x * z) + 6 * (e * e))
    (g1 : E1p R.p1 R.L N (fun u => G u * G u) ≤ (a + e) * (a + e)) (g2 : ab (E1p R.p1 R.L N G) ≤ x + η)
    (h1 : E1p R.p2 R.L N (fun u => H u * H u) ≤ (c + e) * (c + e)) (h2 : ab (E1p R.p2 R.L N H) ≤ z + η) :
    N2 (EE R N) (fun y => G y.1 + H y.2) (s + 4 * e) := by
  refine ⟨by grind, ?_⟩
  rw [two_sq]
  have m := Noise.mul_le_mul4 (ab_nonneg _) g2 (ab_nonneg _) h2
  rw [← ab_mul] at m
  have m2 := (le_ab (E1p R.p1 R.L N G * E1p R.p2 R.L N H)).1
  have xz := mul_nonneg' hx.1 hz.1
  have as : a ≤ s := le_of_sq hs (by have := sq_nn c; grind)
  have cs : c ≤ s := le_of_sq hs (by have := sq_nn a; grind)
  have t1 := mul_le_left e0' as
  have t2 := mul_le_left e0' cs
  have t3 := mul_nonneg' e0' hs
  have t4 := sq_nn e
  generalize E1p R.p1 R.L N G * E1p R.p2 R.L N H = w at *
  grind
end Lighter.As
