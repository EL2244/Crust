import Aggregate.Inner.Proof.BoolHalf.Defs
import Aggregate.Inner.Proof.BoolHalf.Rounds
/-! # The Boolean half: the linear check and the closing rounds

This module covers the end of section 8 of specs/aggregate-inner-proof.md: the linear check and the closing rounds.
It defines the true values that reach the linear check, and the summands that the two runs of Plain rounds reduce. If
one of these values is false, the closing refuses or leaves a false claim on O1 (group 0) or on the tables T and Kc,
except with chance 2/|E| a round. If all of them are true and 1 <= s <= 2^n, the true claims pass. Both results assume
`RowStmt`, `LinStmt`, `AffStmt` and `Form B.c`, that `B.A` is a root of x^8 + x^4 + x^3 + x + 1, and that the words of
each slot are zero from index 2^13 on. -/

open Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

theorem mix {E I J R : Type} [Field E] (sI : Finset I) (sJ : Finset J) (sR : Finset R) (e : I → E)
    (u : J → E) (w : R → E) (T : R → J → E) (z : I → J → E) (σ : I → E) (K : R → E) (kr : E)
    (ms : I → R → E) :
    ∑ i ∈ sI, e i * (∑ j ∈ sJ, u j * z i j +
      ∑ ρ ∈ sR, w ρ * (∑ j ∈ sJ, T ρ j * z i j + σ i * K ρ + ms i ρ) + σ i * kr) =
    ∑ j ∈ sJ, (u j + ∑ ρ ∈ sR, w ρ * T ρ j) * ∑ i ∈ sI, e i * z i j +
      ((∑ i ∈ sI, e i * σ i) * kr +
        ∑ ρ ∈ sR, w ρ * ((∑ i ∈ sI, e i * σ i) * K ρ + ∑ i ∈ sI, e i * ms i ρ)) := by
  have a1 : ∑ i ∈ sI, e i * ∑ j ∈ sJ, u j * z i j = ∑ j ∈ sJ, u j * ∑ i ∈ sI, e i * z i j := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have a2 : ∑ i ∈ sI, e i * ∑ ρ ∈ sR, w ρ * ∑ j ∈ sJ, T ρ j * z i j =
      ∑ j ∈ sJ, (∑ ρ ∈ sR, w ρ * T ρ j) * ∑ i ∈ sI, e i * z i j := by
    have : ∀ i, ∑ ρ ∈ sR, w ρ * ∑ j ∈ sJ, T ρ j * z i j = ∑ j ∈ sJ, (∑ ρ ∈ sR, w ρ * T ρ j) * z i j := by
      intro i; simp only [mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    simp only [mul_sum (s := sJ), mul_sum (s := sI)]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have a3 : ∑ i ∈ sI, e i * ∑ ρ ∈ sR, w ρ * (σ i * K ρ) =
      ∑ ρ ∈ sR, w ρ * ((∑ i ∈ sI, e i * σ i) * K ρ) := by
    simp only [mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have a4 : ∑ i ∈ sI, e i * ∑ ρ ∈ sR, w ρ * ms i ρ = ∑ ρ ∈ sR, w ρ * ∑ i ∈ sI, e i * ms i ρ := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have a5 : ∑ i ∈ sI, e i * (σ i * kr) = (∑ i ∈ sI, e i * σ i) * kr := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  simp only [mul_add, add_mul, sum_add_distrib]
  rw [a1, a2, a3, a4, a5]; ring

theorem split19 {E : Type} [Field E] (F : ℕ → E) : ∑ y ∈ range (2 ^ 19), F y =
    ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), F (2 ^ 13 * b + j) := sum_pow_add 13 6 F

theorem swap3 {E I J L : Type} [Field E] (sI : Finset I) (sJ : Finset J) (sL : Finset L) (e : I → E)
    (u : J → E) (v : L → E) (F : I → J → L → E) :
    ∑ j ∈ sJ, u j * ∑ l ∈ sL, v l * ∑ i ∈ sI, e i * F i j l =
      ∑ i ∈ sI, e i * ∑ j ∈ sJ, u j * ∑ l ∈ sL, v l * F i j l := by
  simp only [mul_sum]
  rw [sum_comm (s := sI)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := sI)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (n : ℕ) (Z : ℕ → ℕ → W)

noncomputable def xt (lag : ℕ → E) (k : Fin 5) (t y : ℕ) (p : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ n), eqv n p i * ∑ s ∈ range 64, lag s * facAt B i (Z i) k t y s

noncomputable def fT (lag zo zt zy : ℕ → E) (k : Fin 5) : E :=
  ∑ t ∈ range (2 ^ 8), eqv 8 zt t * ∑ y ∈ range (2 ^ 5), eqv 5 zy y * xt B n Z lag k t y zo
noncomputable def cbT (lag rt zo : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ 8), eqv 8 rt t * ∑ y ∈ range (2 ^ 5), B.zk y * xt B n Z lag 4 t y zo
def carried (w : (ℕ → E) → E) (i : ℕ) : E :=
  ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), w (bitsOf (2 ^ 13 * b + j)) * wb (Z i) j b
def mT (w : (ℕ → E) → E) (zo : ℕ → E) : E := ∑ i ∈ range (2 ^ n), eqv n zo i * carried Z w i

def InTrue (l₀ l₁ : Link E) (p1w : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E)
    (moved : Fin 3 → E) : Prop :=
  (∀ k : Fin 4, f k = fT B n Z (B.lag z) zo zt zy k.castSucc) ∧ cb = cbT B n Z (B.lag z) rt zo ∧
    moved 0 = mT n Z (Bool8.linkWeight 10 l₀) zo ∧ moved 1 = mT n Z (Bool8.linkWeight 9 l₁) zo ∧
    moved 2 = mT n Z (B.sampleWeight p1w) zo

/-- `zh n Z zo` is the multilinear extension, by `colExt`, of a table on the word and bit coordinates of the slot oracle
O1. At word `j` and bit `b`, the table holds the sum over the 2^n slots `i` of `eqv n zo i` times bit `b` of word `j`
of `Z i`. Its value at the point of the linear check is the honest value of v in section 8 of specs/aggregate-inner-proof.md. -/
def zh (zo : ℕ → E) : (ℕ → E) → E := colExt fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * wb (Z i) j b
noncomputable def tt (ρ : ℕ) : (ℕ → E) → E := colExt fun j b => slotTable E B.c ρ (64 * j + b)
def mv (zo zc : ℕ → E) : E := ∑ j ∈ range (2 ^ n), eqv n zo j * msgAt (B.msg j) zc

noncomputable def q4 (D : Drawn E) (kn : (ℕ → E) → E) (zo p : ℕ → E) : E :=
  (B.rr D p + kn p + ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * tt B ρ p) * zh n Z zo p +
    ((∑ j ∈ range B.s, eqv n zo j) * B.kr D + ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) *
      ((∑ j ∈ range B.s, eqv n zo j) * slotTable E B.c ρ (2 ^ 19) + mv B n zo (bitsOf ρ))) * eqv 19 p 0

noncomputable def q5 (D : Drawn E) (zo p : ℕ → E) (v : E) (zc : ℕ → E) : E :=
  B.wrow D zc * (v * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * tt B ρ p + eqv 19 p 0 *
    ((∑ j ∈ range B.s, eqv n zo j) * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * slotTable E B.c ρ (2 ^ 19) +
      mv B n zo zc))

variable [CharP E 2]

theorem lin_total (hRow : RowStmt) (hLin : LinStmt) (hF : Form B.c)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0)
    (hs : B.s ≤ 2 ^ n) (D : Drawn E) (zo : ℕ → E) (c₀ c₁ c₂ : E) (w₀ w₁ w₂ : (ℕ → E) → E) :
    D.al 0 * fT B n Z D.lag zo D.zt D.zy 0 + D.al 1 * fT B n Z D.lag zo D.zt D.zy 1 +
      D.al 2 * fT B n Z D.lag zo D.zt D.zy 2 + D.al 3 * fT B n Z D.lag zo D.zt D.zy 3 +
      D.al 4 * cbT B n Z D.lag D.rt zo + c₂ * mT n Z w₂ zo + (c₀ * mT n Z w₀ zo + c₁ * mT n Z w₁ zo) =
    ∑ y ∈ range (2 ^ 19), q4 B n Z D (fun p => c₀ * w₀ p + c₁ * w₁ p + c₂ * w₂ p) zo (bitsOf y) := by
  have hsel : ∑ j ∈ range B.s, eqv n zo j =
      ∑ i ∈ range (2 ^ n), eqv n zo i * if i < B.s then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    exact sum_congr (by ext i; simp only [mem_range, mem_filter]; omega) fun _ _ => rfl
  have key := mix (range (2 ^ n)) (range (2 ^ 6) ×ˢ range (2 ^ 13)) (range (2 ^ 20)) (eqv n zo)
    (fun x => B.rr D (bitsOf (2 ^ 13 * x.1 + x.2)) + (c₀ * w₀ (bitsOf (2 ^ 13 * x.1 + x.2)) +
      c₁ * w₁ (bitsOf (2 ^ 13 * x.1 + x.2)) + c₂ * w₂ (bitsOf (2 ^ 13 * x.1 + x.2))))
    (fun ρ => B.wrow D (bitsOf ρ)) (fun ρ x => slotTable E B.c ρ (64 * x.2 + x.1))
    (fun i x => wb (Z i) x.2 x.1) (fun i => if i < B.s then 1 else 0)
    (fun ρ => slotTable E B.c ρ (2 ^ 19)) (B.kr D) (fun i ρ => msgAt (B.msg i) (bitsOf ρ))
  have one : ∑ y ∈ range (2 ^ 19), eqv 19 (bitsOf y : ℕ → E) 0 = 1 := by
    rw [sum_eq_single 0, eqv_bits (by positivity) (by positivity), if_pos rfl]
    · intro y hy h0; rw [eqv_bits (mem_range.1 hy) (by positivity), if_neg h0]
    · intro h; exact absurd (mem_range.2 (by positivity)) h
  unfold q4 mv
  have one' : ∀ c : E, ∑ y ∈ range (2 ^ 19), c * eqv 19 (bitsOf y : ℕ → E) 0 = c :=
    fun c => by rw [← mul_sum, one, mul_one]
  rw [sum_add_distrib, one', hsel, split19]
  beta_reduce at key
  refine Eq.trans (Eq.trans ?_ key) ?_
  swap
  · rw [add_left_inj, sum_product]
    refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
    simp only [zh, tt, colExt_bits _ (mem_range.1 hb) (mem_range.1 hj)]
  · simp only [fT, cbT, xt, mT]
    rw [swap3 (range (2 ^ n)), swap3 (range (2 ^ n)), swap3 (range (2 ^ n)), swap3 (range (2 ^ n)),
      swap3 (range (2 ^ n))]
    rw [mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)),
      mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)),
      mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)), ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := hLin K E B D i (Z i) hA
    have hr : ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * rowv (B.inSlot i) (Z i) ρ =
        ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) *
          (∑ x ∈ range (2 ^ 6) ×ˢ range (2 ^ 13), slotTable E B.c ρ (64 * x.2 + x.1) * wb (Z i) x.2 x.1 +
          (if i < B.s then 1 else 0) * slotTable E B.c ρ (2 ^ 19) + msgAt (B.msg i) (bitsOf ρ)) :=
      sum_congr rfl fun ρ hρ => by
        rw [hRow K E B i (Z i) ρ hF (hZ i) (mem_range.1 hρ), sum_product, sum_comm,
          show (2 : ℕ) ^ 6 = 64 by norm_num]
    have hc : ∑ x ∈ range (2 ^ 6) ×ˢ range (2 ^ 13), (B.rr D (bitsOf (2 ^ 13 * x.1 + x.2)) +
        (c₀ * w₀ (bitsOf (2 ^ 13 * x.1 + x.2)) + c₁ * w₁ (bitsOf (2 ^ 13 * x.1 + x.2)) +
          c₂ * w₂ (bitsOf (2 ^ 13 * x.1 + x.2)))) * wb (Z i) x.2 x.1 =
        ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), B.rr D (bitsOf (2 ^ 13 * b + j)) * wb (Z i) j b +
          (c₀ * carried Z w₀ i + c₁ * carried Z w₁ i + c₂ * carried Z w₂ i) := by
      simp only [carried, mul_sum, ← sum_add_distrib]
      rw [sum_product]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hc, ← hr]
    simp only at h
    linear_combination eqv n zo i * h

omit [CharP E 2] in
theorem aff_mv (hAff : AffStmt) (zo : ℕ → E) : AffOn (Set.Iio 20) (mv B n zo) :=
  AffOn.sum _ fun j _ => ((hAff K E B ⟨0, 0, 0, 0, 0⟩).2.2.2.2 (B.msg j)).const_mul _

omit [CharP E 2] in
theorem q4_ok (hAff : AffStmt) (D : Drawn E) {kn : (ℕ → E) → E} (hk : AffOn (Set.Iio 19) kn)
    (zo : ℕ → E) : MDeg 2 (q4 B n Z D kn zo) ∧ Reads 19 (q4 B n Z D kn zo) := by
  have a1 := ((hAff K E B D).1.add hk).add (AffOn.sum (range (2 ^ 20)) fun ρ _ =>
    (aff_colExt fun j b => slotTable E B.c ρ (64 * j + b)).const_mul (B.wrow D (bitsOf ρ)))
  have a2 : AffOn (Set.Iio 19) (zh n Z zo) := aff_colExt _
  have a3 := fun c : E => (AffOn.eqv (E := E) 19 0).const_mul c
  refine ⟨((mdeg_of_aff a1).mul (mdeg_of_aff a2)).add fun p k => (mdeg_of_aff (a3 _) p k).mono (by norm_num),
    fun p p' h => ?_⟩
  have e1 := a1.reads p p' h
  unfold q4
  rw [a2.reads p p' h, eqv_congr h]
  exact congrArg (fun x => x * _ + _) e1

omit [CharP E 2] in
theorem q5_ok (hAff : AffStmt) (D : Drawn E) (zo p : ℕ → E) (v : E) :
    MDeg 2 (q5 B n D zo p v) ∧ Reads 20 (q5 B n D zo p v) := by
  have a1 := (hAff K E B D).2.1
  have a2 := ((aff_ext1 20 fun ρ => tt B ρ p).const_mul v).add
    ((((aff_ext1 20 fun ρ => slotTable E B.c ρ (2 ^ 19)).const_mul (∑ j ∈ range B.s, eqv n zo j)).add
      (aff_mv B n hAff zo)).const_mul (eqv 19 p 0))
  refine ⟨(mdeg_of_aff a1).mul (mdeg_of_aff a2), fun q q' h => ?_⟩
  exact congrArg₂ (· * ·) (a1.reads q q' h) (a2.reads q q' h)

theorem q5_total (D : Drawn E) (kn : (ℕ → E) → E) (zo p : ℕ → E) :
    q4 B n Z D kn zo p + (B.rr D p + kn p) * zh n Z zo p +
      (∑ j ∈ range B.s, eqv n zo j) * eqv 19 p 0 * B.kr D =
    ∑ ρ ∈ range (2 ^ 20), q5 B n D zo p (zh n Z zo p) (bitsOf ρ) := by
  have : ∑ ρ ∈ range (2 ^ 20), q5 B n D zo p (zh n Z zo p) (bitsOf ρ) =
      (∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * tt B ρ p) * zh n Z zo p +
      (∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * ((∑ j ∈ range B.s, eqv n zo j) *
        slotTable E B.c ρ (2 ^ 19) + mv B n zo (bitsOf ρ))) * eqv 19 p 0 := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun ρ hρ => ?_
    rw [q5, sum_eqv_bits (mem_range.1 hρ), sum_eqv_bits (mem_range.1 hρ)]; ring
  rw [this, q4]
  linear_combination ((B.rr D p + kn p) * zh n Z zo p +
    (∑ j ∈ range B.s, eqv n zo j) * eqv 19 p 0 * B.kr D) * (h2 (E := E))

variable [Fintype E]

theorem closing_doomed (hRow : RowStmt) (hLin : LinStmt) (hAff : AffStmt) (hF : Form B.c)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (lr0 : ℕ)
    {R : PointClaim E × Leaving E → Prop}
    (hR : ∀ zo p zc v lam x, R (⟨drop lr0 p, drop 13 p, fun k => if k < n then zo k else p (k - n), v⟩,
      ⟨0, zc, fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else lam, x⟩) ↔
      zh n Z zo p = v ∧ (1 + lam) * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * tt B ρ p +
        lam * eqv 19 p 0 * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * slotTable E B.c ρ (2 ^ 19) = x)
    {κ : ℚ} (hκ : (2 : ℚ) / Fintype.card E ≤ κ) (l₀ l₁ : Link E) (p1w : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 3 → E)
    (h : ¬ InTrue B n Z l₀ l₁ p1w z rt zo zt zy f cb moved) :
    Doomed (ENNReal.ofReal κ) R (B.closing n lr0 l₀ l₁ p1w z rt zo zt zy f cb moved) := by
  have hκ1 : (1 : ℚ) / Fintype.card E ≤ κ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) Front.card_pos.le) hκ
  by_cases hs : B.s ≤ 2 ^ n
  swap
  · refine all_draw fun a => all_bind _ fun s v => ?_
    exact doomed_check.2 fun hc => absurd hc.2 hs
  let g : Fin 8 → E := ![f 0 + fT B n Z (B.lag z) zo zt zy 0, f 1 + fT B n Z (B.lag z) zo zt zy 1,
    f 2 + fT B n Z (B.lag z) zo zt zy 2, f 3 + fT B n Z (B.lag z) zo zt zy 3,
    cb + cbT B n Z (B.lag z) rt zo, moved 2 + mT n Z (B.sampleWeight p1w) zo,
    moved 0 + mT n Z (Bool8.linkWeight 10 l₀) zo, moved 1 + mT n Z (Bool8.linkWeight 9 l₁) zo]
  have hg : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h ⟨fun k => ?_, CharTwo.add_eq_zero.1 (hc 4), CharTwo.add_eq_zero.1 (hc 6),
      CharTwo.add_eq_zero.1 (hc 7), CharTwo.add_eq_zero.1 (hc 5)⟩
    fin_cases k
    exacts [CharTwo.add_eq_zero.1 (hc 0), CharTwo.add_eq_zero.1 (hc 1), CharTwo.add_eq_zero.1 (hc 2),
      CharTwo.add_eq_zero.1 (hc 3)]
  refine doomed_draw_of _ ((chance_affine 0 g (Or.inr hg)).trans hκ1) fun a ha => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 9 l₁ p +
    a 5 * B.sampleWeight p1w p
  have hk : AffOn (Set.Iio 19) kn :=
    ((((hAff K E B D).2.2.1 10 (by norm_num) l₀).const_mul _).add
      (((hAff K E B D).2.2.1 9 (by norm_num) l₁).const_mul _)).add
      (((hAff K E B D).2.2.2.1 p1w).const_mul _)
  have tot := lin_total B n Z hRow hLin hF hA hZ hs D zo (a 6) (a 7) (a 5)
    (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 9 l₁) (B.sampleWeight p1w)
  obtain ⟨d4, r4⟩ := q4_ok B n Z hAff D hk zo
  refine Doomed.bind (fun s hs4 => ?_) (plain_doomed d4 r4 hκ fun e => ha ?_)
  swap
  · have e' := e.trans tot.symm
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_eight, g, zero_add]
    change a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 2 +
      (a 6 * moved 0 + a 7 * moved 1) = a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + a 5 * _ +
      (a 6 * _ + a 7 * _) at e'
    show a 0 * (f 0 + _) + a 1 * (f 1 + _) + a 2 * (f 2 + _) + a 3 * (f 3 + _) + a 4 * (cb + _) +
      a 5 * (moved 2 + _) + a 6 * (moved 0 + _) + a 7 * (moved 1 + _) = 0
    have := CharTwo.add_eq_zero.2 e'
    linear_combination this
  intro v
  refine doomed_check.2 fun _ => ?_
  by_cases hv : zh n Z zo s.2 = v
  swap
  · refine all_bind _ fun t m => doomed_check.2 fun _ => all_draw fun lam => ?_
    exact fun hr => hv ((hR _ _ _ _ _ _).1 hr).1
  subst hv
  obtain ⟨d5, r5⟩ := q5_ok B n hAff D zo s.2 (zh n Z zo s.2)
  refine Doomed.bind (fun t ht => ?_) (plain_doomed d5 r5 hκ fun e => hs4 ?_)
  swap
  · rw [← q5_total B n Z D kn zo s.2] at e
    exact add_right_cancel (add_right_cancel e)
  intro m
  refine doomed_check.2 fun hc => ?_
  set Tt := ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * tt B ρ s.2 with hTt
  set Kt := ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * slotTable E B.c ρ (2 ^ 19) with hKt
  have hne : m.1 + Tt ≠ 0 ∨ ∃ i : Fin 1, (fun _ => m.1 + Tt + eqv 19 s.2 0 * (m.2 + Kt)) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e1, e2⟩ := hcon
    have e2 := e2 0
    rw [e1, zero_add, mul_add] at e2
    apply ht
    rw [hc, q5, ← hTt, ← hKt, CharTwo.add_eq_zero.1 e1]
    have e3 := CharTwo.add_eq_zero.1 e2
    show B.wrow D t.2 * _ = _
    unfold mv
    linear_combination (B.wrow D t.2 * ∑ j ∈ range B.s, eqv n zo j) * e3
  have hdeg : Deg 1 fun lam : E => m.1 + Tt + lam * (m.1 + Tt + eqv 19 s.2 0 * (m.2 + Kt)) :=
    ((Deg.const 1 _).add (Deg.id.mul (Deg.const 0 _)))
  refine doomed_draw_of _ ((hdeg.chance_eq (Deg.const 1 0) fun e => ?_).trans (by exact_mod_cast hκ1))
    fun lam hl hr => hl ?_
  · have e0 := e 0
    have e1 := e 1
    rw [zero_mul, add_zero] at e0
    rw [e0, zero_add, one_mul] at e1
    rcases hne with h | ⟨_, h⟩
    · exact h e0
    · exact h (by rw [e0, zero_add]; simpa using e1)
  · have := CharTwo.add_eq_zero.2 ((hR _ _ _ _ _ _).1 hr).2
    show _ = (0 : E)
    linear_combination this

theorem closing_passes (hRow : RowStmt) (hLin : LinStmt) (hAff : AffStmt) (hF : Form B.c)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (lr0 : ℕ)
    {R : PointClaim E × Leaving E → Prop}
    (hR : ∀ zo p zc v lam x, R (⟨drop lr0 p, drop 13 p, fun k => if k < n then zo k else p (k - n), v⟩,
      ⟨0, zc, fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else lam, x⟩) ↔
      zh n Z zo p = v ∧ (1 + lam) * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * tt B ρ p +
        lam * eqv 19 p 0 * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * slotTable E B.c ρ (2 ^ 19) = x)
    {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs1 : 1 ≤ B.s) (hs : B.s ≤ 2 ^ n) (l₀ l₁ : Link E)
    (p1w : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 3 → E)
    (h : InTrue B n Z l₀ l₁ p1w z rt zo zt zy f cb moved) :
    ¬ Doomed (ENNReal.ofReal δ) R (B.closing n lr0 l₀ l₁ p1w z rt zo zt zy f cb moved) := by
  refine nd_all h0 h1 fun a => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 9 l₁ p +
    a 5 * B.sampleWeight p1w p
  have hk : AffOn (Set.Iio 19) kn :=
    ((((hAff K E B D).2.2.1 10 (by norm_num) l₀).const_mul _).add
      (((hAff K E B D).2.2.1 9 (by norm_num) l₁).const_mul _)).add
      (((hAff K E B D).2.2.2.1 p1w).const_mul _)
  have tot := lin_total B n Z hRow hLin hF hA hZ hs D zo (a 6) (a 7) (a 5)
    (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 9 l₁) (B.sampleWeight p1w)
  obtain ⟨d4, r4⟩ := q4_ok B n Z hAff D hk zo
  obtain ⟨hf, hcb, m0, m1, m2⟩ := h
  refine nd_bind (fun s hs4 => ?_) (plain_passes d4 r4 h0 h1 (Eq.trans ?_ tot))
  swap
  · have al : ∀ k : Fin 8, D.al k = a k := fun k => dif_pos k.2
    rw [hf 0, hf 1, hf 2, hf 3, hcb, m0, m1, m2, show D.al 0 = a 0 from al 0,
      show D.al 1 = a 1 from al 1, show D.al 2 = a 2 from al 2, show D.al 3 = a 3 from al 3,
      show D.al 4 = a 4 from al 4, show (0 : Fin 4).castSucc = 0 by decide,
      show (1 : Fin 4).castSucc = 1 by decide, show (2 : Fin 4).castSucc = 2 by decide,
      show (3 : Fin 4).castSucc = 3 by decide]
  refine nd_send (zh n Z zo s.2) (nd_check ⟨hs1, hs⟩ ?_)
  obtain ⟨d5, r5⟩ := q5_ok B n hAff D zo s.2 (zh n Z zo s.2)
  refine nd_bind (fun t ht => ?_) (plain_passes d5 r5 h0 h1 ?_)
  swap
  · rw [← q5_total B n Z D kn zo s.2, hs4]
  refine nd_send (∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * tt B ρ s.2,
    ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * slotTable E B.c ρ (2 ^ 19)) (nd_check (by simpa only [q5, mv] using ht) ?_)
  exact nd_all h0 h1 fun lam hn => hn ((hR _ _ _ _ _ _).2 ⟨rfl, by dsimp only⟩)

end Aggregate.Iop.Inner.BoolProof
