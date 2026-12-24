import Model.Lighter.TeDef
/-! Integer facts on the products of challenges and keys. -/
namespace Lighter.TeS
open Lean.Grind Sig Sig.NP E2E Lighter.Level Lighter.Row
attribute [local irreducible] sumTo

theorem shift_at (s : Nat → Int) (c : NP Int) (i : Nat) {n : Nat} (hn : n < 256) : shift s c (256 * i + n) = (c * polys s i).coeff n := by
  unfold shift
  rw [show (256 * i + n) / 256 = i by omega, show (256 * i + n) % 256 = n by omega]

theorem polys_shift (s : Nat → Int) (c : NP Int) (i : Nat) : polys (shift s c) i = c * polys s i :=
  ext_coeff fun n hn => by unfold polys; rw [coeff_ofCoeffs _ hn]; exact shift_at s c i hn

theorem flat_ip (x y : Nat → Int) (o m : Nat) :
    sumTo (256 * m) (fun t => x (256 * o + t) * y (256 * o + t)) = sumTo m fun i => ip (polys x (o + i)) (polys y (o + i)) := by
  rw [Nat.mul_comm 256 m, sumTo_mul_index]
  refine sumTo_congr fun i _ => ?_
  unfold ip
  refine sumTo_congr fun n hn => ?_
  unfold polys
  rw [coeff_ofCoeffs _ hn, coeff_ofCoeffs _ hn, show 256 * o + (i * 256 + n) = 256 * (o + i) + n by omega]

theorem ip_auto (c t : NP Int) : ip (c * t) (c * t) = ip (auto c) (auto t) := by
  rw [ip_eq, ip_eq]
  congr 1
  unfold auto
  simp only [conj_mul, conj_conj]
  grind

theorem sq_flat (s : Nat → Int) (c : NP Int) (o m : Nat) :
    sumTo (256 * m) (fun t => shift s c (256 * o + t) * shift s c (256 * o + t)) = sumTo m fun i => ip (auto c) (auto (polys s (o + i))) := by
  rw [flat_ip]
  exact sumTo_congr fun i _ => by rw [polys_shift, ip_auto]

variable {R : Row}
theorem sq_one (R : Row) (s : Nat → Int) (c : NP Int) : sumTo R.d1 (fun t => shift s c t * shift s c t) = ip (auto c) (R.Gam1 s) := by
  have h := sq_flat s c 0 R.l
  simp only [Nat.mul_zero, Nat.zero_add] at h
  unfold Gam1 Level.d1
  rw [ip_sumTo, h]

theorem sq_both (h : R.Ok) (s : Nat → Int) (c : NP Int) : R.p1.G * sumTo R.d1 (fun t => shift s c t * shift s c t)
    + R.p2.G * sumTo R.d2 (fun t => shift s c (R.d1 + t) * shift s c (R.d1 + t)) = 2 * ip (auto c) (R.Gam s) := by
  have a := sq_flat s c 0 R.l
  have b := sq_flat s c R.l R.k
  simp only [Nat.mul_zero, Nat.zero_add] at a
  have g1 := h.p1.num.2.2.2.2.1
  have g2 := h.p2.num.2.2.2.2.1
  unfold Gam Level.d1 Level.d2
  rw [a, b, ip_sumTo, sumTo_split, Semiring.left_distrib, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_mul_left]
  congr 1
  · refine sumTo_congr fun i hi => ?_
    rw [ip_C_mul, Row.part, if_pos (by unfold Level.d1; omega), ← Int.mul_assoc, show (2 : Int) * ((R.p1.G / 2 : Nat) : Int) = R.p1.G by omega]
  · refine sumTo_congr fun i hi => ?_
    rw [ip_C_mul, Row.part, if_neg (by unfold Level.d1; omega), ← Int.mul_assoc, show (2 : Int) * ((R.p2.G / 2 : Nat) : Int) = R.p2.G by omega]

theorem expo_eq (R : Row) (s x : Nat → Int) (c : NP Int) : R.expo s x c = -(sumTo R.d1 (fun t => x t * shift s c t)
    + sumTo R.d2 (fun t => x (R.d1 + t) * shift s c (R.d1 + t))) - ip (auto c) (R.Gam s) := by
  have a := flat_ip x (shift s c) 0 R.l
  have b := flat_ip x (shift s c) R.l R.k
  simp only [Nat.mul_zero, Nat.zero_add] at a
  unfold expo Level.d1 Level.d2
  have k : ∀ i, ip (polys x i) (polys (shift s c) i) = ip c (polys x i * (polys s i).conj) := fun i => by rw [polys_shift, ip_mul_right]
  simp only [k] at a b
  rw [a, b, ip_sumTo, sumTo_split]

theorem auto_conj (c : NP Int) : (auto c).conj = auto c := mul_conj_selfconj c
theorem ip_form (c : NP Int) {Γ : NP Int} (h : Γ.conj = Γ) : ip (auto c) Γ = (auto c).coeff 0 * Γ.coeff 0 + 2 * sum127 (auto c) Γ := by
  rw [ip_selfconj (auto_conj c) h, show (auto c).coeff 128 = 0 from mul_conj_128 c, sum127]; grind
theorem Gam_conj (R : Row) (s : Nat → Int) : (R.Gam s).conj = R.Gam s ∧ (R.Gam1 s).conj = R.Gam1 s := by
  unfold Gam Gam1
  rw [conj_sumTo, conj_sumTo]
  exact ⟨sumTo_congr fun i _ => by rw [conj_mul, conj_C, auto_conj], sumTo_congr fun i _ => auto_conj _⟩

theorem le_root {S M b : Int} (hb : 0 ≤ b) (h : S * S ≤ M) (hM : M ≤ b * b) : S ≤ b ∧ -b ≤ S :=
  ⟨le_isqrt hb h (by grind), by have := le_isqrt (S := -S) hb (M := M) (by grind) (by grind); omega⟩

theorem cs127 {a Γ : NP Int} {A B b : Int} (ha : sum127 a a ≤ A) (hΓ : sum127 Γ Γ ≤ B) (hb : 0 ≤ b) (h : A * B ≤ b * b) :
    sum127 a Γ ≤ b ∧ -b ≤ sum127 a Γ := by
  have hcs := cauchy_schwarz 127 (fun j => a.coeff (j + 1)) fun j => Γ.coeff (j + 1)
  have hA : 0 ≤ sum127 a a := sumSq_nonneg _ _
  have hB : 0 ≤ sum127 Γ Γ := sumSq_nonneg _ _
  exact le_root hb (Int.le_trans hcs (Int.mul_le_mul ha hΓ hB (by omega))) h

theorem two_le {S X G c r : Int} (h1 : S * S ≤ X * G) (h2 : X * G ≤ X * c) (h3 : 4 * c * X ≤ r * r) (hr : 0 ≤ r) : 2 * S ≤ r := by
  have e1 : 2 * S * (2 * S) = 4 * (S * S) := by grind
  have e2 : 4 * c * X = 4 * (X * c) := by grind
  exact (le_root hr (M := r * r) (by omega) (Int.le_refl _)).1

theorem ip_zero (Γ : NP Int) : ip (auto 0) Γ = 0 := by
  rw [show auto (0 : NP Int) = 0 by unfold auto; grind]
  unfold ip
  exact sumTo_eq_zero fun i _ => by unfold coeff; rw [zero_f]; omega

theorem shift_abs {s : Nat → Int} (hs : R.Short s) {c : NP Int} (hc : IsChallenge R.tau c) {t : Nat} (ht : t < R.d) :
    -((R.tau * R.eta : Nat) : Int) ≤ shift s c t ∧ shift s c t ≤ (R.tau * R.eta : Nat) := by
  have hs' : ∀ m : Int, -(R.eta : Int) ≤ (polys s (t / 256)).f m ∧ (polys s (t / 256)).f m ≤ R.eta := fun m => by
    have := hs (256 * (t / 256) + (m % 256).toNat) (by unfold Level.d Level.d1 Level.d2 at *; omega)
    simp only [polys, ofCoeffs]; split <;> omega
  have e : sumTo 256 (fun j => (iv (c.coeff j ≠ 0) : Int) * R.eta) = (R.tau * R.eta : Nat) := by
    rw [sumTo_mul_right, hc.2]; omega
  have k : ∀ i, i < 256 → -((iv (c.coeff i ≠ 0) : Int) * R.eta) ≤ c.f i * (polys s (t / 256)).f ((t % 256 : Nat) - (i : Int)) ∧
      c.f i * (polys s (t / 256)).f ((t % 256 : Nat) - (i : Int)) ≤ (iv (c.coeff i ≠ 0) : Int) * R.eta := fun i hi => by
    have := hs' ((t % 256 : Nat) - (i : Int))
    have e0 : c.f i = c.coeff i := rfl
    generalize (polys s (t / 256)).f ((t % 256 : Nat) - (i : Int)) = y at this ⊢
    rcases hc.1 i hi with e | e | e <;> rw [e0, e] <;> simp only [iv] <;> simp <;> omega
  rw [← e]
  refine ⟨?_, sumTo_le fun i hi => (k i hi).2⟩
  rw [← sumTo_neg]
  exact sumTo_le fun i hi => (k i hi).1

theorem shift_zero (s : Nat → Int) (t : Nat) : shift s 0 t = 0 := by
  unfold shift; rw [show (0 : NP Int) * polys s (t / 256) = 0 by grind]; exact zero_f _
theorem shift_add (s : Nat → Int) (c c' : NP Int) (t : Nat) : shift s (c + c') t = shift s c t + shift s c' t := by
  unfold shift; rw [Semiring.right_distrib]; rfl

/-- The integer bounds for one attempt. -/
structure IntB (R : Row) (s : Nat → Int) (c : NP Int × NP Int) (b b' : Int) : Prop where
  one : ∀ j, ip (auto (ch c j)) (R.Gam s) ≤ R.tau * R.cap0 + 2 * b ∧ ip (auto (ch c j)) (R.Gam1 s) ≤ R.tau * R.cap0' + 2 * b'
  diff : ip (auto c.1) (R.Gam s) - ip (auto c.2) (R.Gam s) ≤ 4 * b ∧ ip (auto c.2) (R.Gam s) - ip (auto c.1) (R.Gam s) ≤ 4 * b
  sum : ip (auto (c.1 + c.2)) (R.Gam s) ≤ R.capp
  coord : ∀ j t, t < R.d → shift s (ch c j) t * shift s (ch c j) t ≤ ((R.tau * R.eta) ^ 2 : Nat)

theorem passes_le {s : Nat → Int} {c Γ : NP Int} {c0 c1 b : Int} (hc : R.Passes c) (hΓ : Γ.conj = Γ) (h0 : Γ.coeff 0 ≤ c0) (h1 : sum127 Γ Γ ≤ c1)
    (hb : 0 ≤ b) (h : R.capc * c1 ≤ b * b) : ip (auto c) Γ ≤ R.tau * c0 + 2 * b ∧ ip (auto c) Γ ≤ R.tau * Γ.coeff 0 + 2 * b ∧
      R.tau * Γ.coeff 0 - 2 * b ≤ ip (auto c) Γ := by
  have a := cs127 hc.2 h1 hb h
  have e : (auto c).coeff 0 = R.tau := challenge_cc0 hc.1
  have l := Int.mul_le_mul_of_nonneg_left h0 (show (0 : Int) ≤ R.tau by omega)
  rw [ip_form c hΓ, e]; omega

theorem intB {s : Nat → Int} {c : NP Int × NP Int} {b b' : Nat} (hs : R.Short s) (hk : R.KeyTest s) (hc : R.Good c ∨ c = (0, 0))
    (h0 : 0 ≤ R.cap0) (h0' : 0 ≤ R.cap0') (hp : 0 ≤ R.capp) (hb : R.capc * R.cap1 ≤ b * b) (hb' : R.capc * R.cap1' ≤ b' * b') : IntB R s c b b' := by
  have g := Gam_conj R s
  rcases hc with ⟨p1, p2, p3⟩ | e
  · have a1 := passes_le (s := s) p1 g.1 hk.1 hk.2.1 (by omega) hb
    have a2 := passes_le (s := s) p2 g.1 hk.1 hk.2.1 (by omega) hb
    have b1 := passes_le (s := s) p1 g.2 hk.2.2.1 hk.2.2.2 (by omega) hb'
    have b2 := passes_le (s := s) p2 g.2 hk.2.2.1 hk.2.2.2 (by omega) hb'
    refine ⟨fun j => ?_, by omega, ?_, fun j t ht => ?_⟩
    · cases j
      · exact ⟨a1.1, b1.1⟩
      · exact ⟨a2.1, b2.1⟩
    · obtain ⟨q1, q2⟩ := p3
      have x0 : 0 ≤ (auto (c.1 + c.2)).coeff 0 := by unfold auto; rw [← ip_eq]; exact ip_self_nonneg _
      have l := Int.mul_le_mul_of_nonneg_left hk.1 x0
      have hcs := cauchy_schwarz 127 (fun j => (auto (c.1 + c.2)).coeff (j + 1)) fun j => (R.Gam s).coeff (j + 1)
      have hA : 0 ≤ sum127 (auto (c.1 + c.2)) (auto (c.1 + c.2)) := sumSq_nonneg _ _
      have l2 := Int.mul_le_mul_of_nonneg_left hk.2.1 hA
      have l3 : 2 * sum127 (auto (c.1 + c.2)) (R.Gam s) ≤ _ := two_le hcs l2 q2 q1
      rw [ip_form _ g.1]; omega
    · have := shift_abs hs (c := ch c j) (by cases j; exact p1.1; exact p2.1) ht
      rw [Int.natCast_pow, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact sq_le_of_abs_le this
  · subst e
    have t0 := Int.mul_nonneg (show (0 : Int) ≤ R.tau by omega) h0
    have t1 := Int.mul_nonneg (show (0 : Int) ≤ R.tau by omega) h0'
    have z : ∀ j, ch ((0 : NP Int), (0 : NP Int)) j = 0 := fun j => by cases j <;> rfl
    refine ⟨fun j => ?_, ?_, ?_, fun j t _ => ?_⟩
    · rw [z, ip_zero, ip_zero]; omega
    · simp only [ip_zero]; omega
    · rw [show ((0 : NP Int), (0 : NP Int)).1 + ((0 : NP Int), (0 : NP Int)).2 = 0 from Semiring.add_zero _, ip_zero]; exact hp
    · rw [z, shift_zero]; omega
end Lighter.TeS
