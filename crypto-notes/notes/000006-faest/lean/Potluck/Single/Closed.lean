import Potluck.Single.Main
import Potluck.Spec.SingleClosed
/-! Closed forms of `preUnforgeable`. -/
namespace Faest
namespace Closed
open Single

theorem term {a b b' U : Rat} (e : Nat) (k : Rat) (ha : 0 ≤ a) (hb : b ≤ b') (h : b' / 2 ^ e ≤ k * U) :
    a * b / 2 ^ e ≤ k * a * U := by
  have p : (0 : Rat) ≤ (2 ^ e)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
  rw [Rat.div_def] at h ⊢
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hb p) h) ha
  generalize ((2 : Rat) ^ e)⁻¹ = D at *
  grind

def unit (s : ParamSet) : Rat := 1 / 2 ^ s.params.lam
theorem add {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem addU {a b c d U : Rat} (h : a ≤ b * U) (h' : c ≤ d * U) : a + c ≤ (b + d) * U := by grind
theorem nn {n : Nat} : (0 : Rat) ≤ n := Rat.natCast_nonneg
theorem unit_pos (s) : 0 < unit s := by cases s <;> decide +kernel
set_option hygiene false in
macro "num" : tactic => `(tactic| (cases s <;> decide +kernel))

/-- Every oracle's coefficient, if each count is at most `x · 2^λ`. -/
def x (s : ParamSet) : Rat := if s.params.em then 1 / 8 else 1 / 16
def lin (s : ParamSet) (h : Tag → Nat) (n : Nat) : Rat :=
  701 / 100 * h .H23 + 103 / 100 * h .H22 + 3 / 100 * h .H21 + 3 * x s * h .H1 + x s * h .H20
    + (if s.params.em then (0 : Rat) else 33 / 2) * h .H0 + 4 * n + 2

theorem stat_le (s T b strong) (q : Tag → Nat) (qs qp : Nat) (hn : qs + qp ≤ 2 ^ 64)
    (hh : ∀ t, (counts (faest s T b) q (qs + qp) t : Rat) ≤ x s * 2 ^ s.params.lam) :
    stat (faest s T b) strong q qs qp ≤ lin s (counts (faest s T b) q (qs + qp)) (qs + qp) * unit s := by
  have h7 : (q .H7 : Rat) ≤ _ := hh .H7
  have hs : (qs : Rat) ≤ (qs + qp : Nat) := Rat.natCast_le_natCast.2 (by omega)
  simp only [stat, epsForge, epsProg, epsClash, epsIv, Ctx.epsMult, Ctx.epsSnd, Ctx.epsCol,
    show (faest s T b).P = s.params from rfl]
  generalize counts (faest s T b) q (qs + qp) = h at *
  generalize qs + qp = n at *
  clear T
  have hN : (n : Rat) ≤ (2 ^ 64 : Nat) := Rat.natCast_le_natCast.2 hn
  have U := Rat.le_of_lt (unit_pos s)
  have c20 := term (U := unit s) (2 * s.params.lam) (x s) (@nn (h .H20)) (hh .H20) (by num)
  have fat : (2 : Rat) ^ (2 * s.params.lam + 128) / (Ctx.fact (s.params.lam + 1) : Rat) ≤ 1 * unit s := by num
  have t1 := term (U := unit s) (b := 7 + s.params.tau / 2 ^ (4 * s.params.w)) s.params.lam (701/100) (@nn (h .H23)) Rat.le_refl (by num)
  have t2 := term (U := unit s) (b := 1 + 1 / 2 ^ 38) s.params.lam (101/100) (@nn (h .H22)) Rat.le_refl (by num)
  have t3 := term (U := unit s) (b := (1 + ((s.params.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * s.params.nD))
    (4 * s.params.lam) (1/100) (@nn (h .H21)) Rat.le_refl (by num)
  rw [← Rat.mul_assoc] at t3
  have t4 := term (U := unit s) (2 * s.params.lam) (2 * x s) (@nn (h .H1)) (add (hh .H1) (hh .H21)) (by num)
  have t5 := term (U := unit s) (8 * s.params.lam + 64) (1/100) (@nn (h .H21)) (add (hh .H21) (hh .H22)) (by num)
  have t6 := term (U := unit s) (3 * s.params.lam + 64) (1/100) (@nn (h .H22)) (add (hh .H22) (hh .H23)) (by num)
  have c1 := term (U := unit s) (2 * s.params.lam) (x s) (@nn (h .H1)) (hh .H1) (by num)
  have c21 := term (U := unit s) (8 * s.params.lam + 64) (1/100) (@nn (h .H21)) (hh .H21) (by num)
  have c22 := term (U := unit s) (3 * s.params.lam + 64) (1/100) (@nn (h .H22)) (hh .H22) (by num)
  have t7 : (if s.params.em then (0 : Rat) else (s.params.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (s.params.lam + 1))
      ≤ (if s.params.em then (0 : Rat) else 33 / 2) * h .H0 * unit s := by
    split
    · simp
    · rw [Nat.mul_comm, Rat.natCast_mul]
      exact Rat.le_trans (term (U := unit s) _ (33/2) nn Rat.le_refl (by num)) (Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.min_le_left ..)) (by decide +kernel)) U)
  have pick {a b c d e : Rat} (h : a + b + c + d ≤ e) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      (if strong = true then a + b + c + d else a) ≤ e := by
    clear t1 t2 t3 t4 t5 t6 t7 c1 c20 c21 c22 fat hh h7 hN; grind
  have sq {a e : Nat} : 0 ≤ (a : Rat) * a / 2 ^ e := Ctx.rat_div_nn (Rat.mul_nonneg nn nn) (Rat.pow_nonneg (by decide))
  have t8 := pick (addU (addU (addU c20 c1) c21) c22) sq sq sq
  have t9 := term (U := unit s) (6 * s.params.lam) 1 (@nn n) (add (hh .H23) hN) (by num)
  have t10 := term (U := unit s) (s.params.lam + 128) 1 (@nn n) (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hN (@nn s.params.nmult)) (@nn s.params.lam)) (by num)
  rw [← Rat.mul_assoc, ← Rat.mul_assoc] at t10
  have t11 : (n : Rat) ^ 7 * (s.params.lam / 2 ^ 128) ^ 6 ≤ n * unit s := by
    rw [Rat.pow_succ _ 6, Rat.mul_comm _ (n : Rat), Rat.mul_assoc, ← Rat.natCast_pow]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.2 (Nat.pow_le_pow_left hn 6)) (by num)) (by num)) nn
  have t12 := term (U := unit s) (2 * s.params.lam) 1 (@nn qs) (add h7 (Rat.le_trans hs hN)) (by num)
  refine Rat.le_trans (addU (addU (addU (addU (addU (addU (addU (addU (addU (addU (addU t1 t2) t3) t4) t5) t6) t7) t8) t9)
    (addU t10 fat)) (addU t11 fat)) t12) (Rat.mul_le_mul_of_nonneg_right ?_ U)
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 c1 c20 c21 c22 fat hh h7 hN pick sq hn
  unfold lin; grind

theorem counts_le (s T b) (q : Tag → Nat) (n t) :
    counts (faest s T b) q n t ≤ q t + (if t = .H5 then 704 else 34) * (n + 1) := by
  have a := Nat.mul_le_mul_right (n + 1) (show s.params.tau + 1 ≤ 34 by cases s <;> decide)
  have c := Nat.mul_le_mul_right (n + 1) (show s.params.nmult ≤ 704 by cases s <;> decide)
  cases t <;> simp [counts, Ctx.qhatS, Ctx.qhat, show (faest s T b).P = s.params from rfl] <;> omega

/-- `c = 9` or `25` for `Q` queries to each oracle (so for `Q` in all, divided adaptively); the paper's
`c = 8` or `17` if the budgets of the oracles are fixed in advance and add up to `Q`. The hypothesis `small` says
that the right side is at most 1. -/
theorem closed (s T b strong) (q : Tag → Nat) (qs qp Q : Nat) (c : Rat) (hn : qs + qp ≤ 2 ^ 64) (hq : ∀ t, q t ≤ Q)
    (hc : c = (if s.params.em then 9 else 25) ∨
      c = (if s.params.em then 8 else 17) ∧ q .H0 + q .H1 + q .H20 + q .H21 + q .H22 + q .H23 ≤ Q)
    (small : c * (Q + 1024 * (qs + qp + 1) : Nat) ≤ 2 ^ s.params.lam) :
    stat (faest s T b) strong q qs qp ≤ c * (Q + 1024 * (qs + qp + 1) : Nat) / 2 ^ s.params.lam := by
  have k := counts_le s T b q (qs + qp)
  refine Rat.le_trans (stat_le s T b strong q qs qp hn fun t => ?_) ?_
  · have : (counts (faest s T b) q (qs + qp) t : Rat) ≤ (Q + 1024 * (qs + qp + 1) : Nat) :=
      Rat.natCast_le_natCast.2 (Nat.le_trans (k t) (Nat.add_le_add (hq t) (Nat.mul_le_mul_right _ (by split <;> decide))))
    refine Rat.le_trans this ?_
    have z := @nn (Q + 1024 * (qs + qp + 1))
    clear this k hq hn
    generalize ((Q + 1024 * (qs + qp + 1) : Nat) : Rat) = y at *
    generalize (2 : Rat) ^ s.params.lam = w at *
    unfold x; generalize s.params.em = e at *
    rcases hc with rfl | ⟨rfl, -⟩ <;> cases e <;> simp at small ⊢ <;> grind
  · rw [Rat.div_def _ (2 ^ _), show ((2 : Rat) ^ s.params.lam)⁻¹ = unit s by rw [unit, Rat.div_def, Rat.one_mul]]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (unit_pos s))
    generalize counts (faest s T b) q (qs + qp) = h at *
    generalize qs + qp = n at *
    have f (t) (ht : t ≠ .H5) : (h t : Rat) ≤ q t + 34 * (n + 1) ∧ (q t : Rat) ≤ Q ∧ (0 : Rat) ≤ q t :=
      ⟨by simpa [ht] using Rat.natCast_le_natCast.2 (k t), Rat.natCast_le_natCast.2 (hq t), nn⟩
    have := f .H0 nofun; have := f .H1 nofun; have := f .H20 nofun
    have := f .H21 nofun; have := f .H22 nofun; have := f .H23 nofun; have := @nn n
    clear f k hq hn small
    unfold lin x; generalize s.params.em = e at *
    rcases hc with rfl | ⟨rfl, S⟩
    · cases e <;> simp <;> grind
    · replace S := Rat.natCast_le_natCast.2 S
      simp only [Rat.natCast_add] at S
      cases e <;> simp <;> grind

theorem prob_nn (p : Prog Sig.empty Bool) : 0 ≤ p.prob := by
  rw [Prog.prob_eq]; exact Prog.expect_nonneg _ fun _ => ind_nonneg _

theorem probROM_le_one {m} (p : Prog (RO m) Bool) : probROM p ≤ 1 := by
  rw [probROM_eq]; exact wp_le _ _ fun _ => ind_le_one _

theorem with_add (C : Ctx) (strong A) {η ε δ : Rat} (hη : 0 ≤ η) (hδ : 0 ≤ δ) {ε'} (h : ε + δ ≤ ε') :
    C.preBoundWith strong A η ε + δ ≤ C.preBoundWith strong A η ε' := by
  have := Rat.mul_le_mul_of_nonneg_left h hη
  have := Rat.mul_nonneg hη hδ
  unfold Ctx.preBoundWith; grind

theorem le_with (C : Ctx) (strong A) {η ε : Rat} (hη : 0 ≤ η) (h : 0 ≤ ε) : ε ≤ C.preBoundWith strong A η ε := by
  have h1 : 0 ≤ C.advOW (inverter C strong A) := prob_nn _
  have h2 : 0 ≤ binding C strong A := Rat.add_nonneg
    (by split; exact prob_nn _; exact Rat.le_refl) (by split; exact prob_nn _; exact Rat.le_refl)
  have h3 : 0 ≤ C.advTree η (treeAdv C strong A) := by unfold Ctx.advTree; grind
  have := Rat.mul_nonneg hη (Rat.add_nonneg (Rat.add_nonneg h1 h2) h)
  unfold Ctx.preBoundWith; grind

/-- A bound above 1 is trivial. -/
theorem of_small (C : Ctx) (strong A) {η x : Rat} (hη : 0 ≤ η) {m} (p : Prog (RO m) Bool)
    (h : x ≤ 2 ^ C.P.lam → probROM p ≤ C.preBoundWith strong A η (x / 2 ^ C.P.lam)) :
    probROM p ≤ C.preBoundWith strong A η (x / 2 ^ C.P.lam) := by
  rcases Rat.le_total (a := x) (b := 2 ^ C.P.lam) with l | l
  · exact h l
  have p2 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have := div_le_div_right' (Rat.le_of_lt p2) l
  rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt p2)] at this
  exact Rat.le_trans (Rat.le_trans (probROM_le_one p) this) (le_with C strong A hη (Rat.le_trans (by decide) this))

end Closed

open Closed in
theorem preUnforgeableClosed : PreUnforgeableClosed := by
  intro s T b strong hT A q qs qp hA η hη Q hn hq
  have key (c : Rat) (hc : c = (if s.params.em then 9 else 25) ∨
      c = (if s.params.em then 8 else 17) ∧ q .H0 + q .H1 + q .H20 + q .H21 + q .H22 + q .H23 ≤ Q) :=
    of_small (x := c * (Q + 1024 * (qs + qp + 1) : Nat)) (faest s T b) strong A hη ((faest s T b).preGame strong A) fun small => by
    have := with_add (faest s T b) strong A hη Rat.le_refl
      (Rat.le_trans (by rw [Rat.add_zero]; exact Rat.le_refl) (closed s T b strong q qs qp Q c hn hq hc small) :
        Single.stat (faest s T b) strong q qs qp + 0 ≤ _)
    rw [Rat.add_zero] at this
    exact Rat.le_trans (preUnforgeable s T b strong hT A q qs qp hA η hη) this
  exact ⟨key _ (.inl rfl), fun h => key _ (.inr ⟨rfl, h⟩)⟩

end Faest
