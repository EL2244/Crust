import Potluck.Single.Closed
import Potluck.Spec.UnmodifiedClosed
import Faest.Proof.CappedSuf
import Faest.Proof.Wire
/-! The theorems of `Potluck/Spec/UnmodifiedClosed.lean`. -/
namespace Faest.Unmodified
open Closed

def amb (C : Ctx) (h : Tag → Nat) : Rat :=
  if C.P.em then (0 : Rat) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (C.P.lam + 1)

def stat (C : Ctx) (h g : Tag → Nat) (n : Nat) : Rat := C.epsSnd h + amb C h + C.epsCol h + C.epsMult n + C.epsSim g n

theorem stat_lin (s T b) (h g : Tag → Nat) (n : Nat) (hn : n ≤ 2 ^ 64)
    (hh : ∀ t, (h t : Rat) ≤ x s * 2 ^ s.params.lam) (hg : ∀ t, (g t : Rat) ≤ x s * 2 ^ s.params.lam) :
    stat (faest s T b) h g n ≤ (lin s h n + n + x s * g .H20) * unit s := by
  simp only [stat, amb, Ctx.epsSim, Ctx.epsMult, Ctx.epsSnd, Ctx.epsCol, show (faest s T b).P = s.params from rfl]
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
  have t10 := term (U := unit s) (s.params.lam + 128) 1 (@nn n) (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hN (@nn s.params.nmult)) (@nn s.params.lam)) (by num)
  rw [← Rat.mul_assoc, ← Rat.mul_assoc] at t10
  have t11 : (n : Rat) ^ 7 * (s.params.lam / 2 ^ 128) ^ 6 ≤ n * unit s := by
    rw [Rat.pow_succ _ 6, Rat.mul_comm _ (n : Rat), Rat.mul_assoc, ← Rat.natCast_pow]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.2 (Nat.pow_le_pow_left hn 6)) (by num)) (by num)) nn
  have three (t) := Rat.mul_le_mul_of_nonneg_left (hg t) (by decide : (0 : Rat) ≤ 3)
  have s1 := term (U := unit s) s.params.ell 1 (@nn n) (add (hg .H21) hN) (by num)
  have s2 := term (U := unit s) (8 * s.params.lam + 64) 1 (@nn n) (add (add (three .H21) (hg .H22)) hN) (by num)
  have s3 := term (U := unit s) (3 * s.params.lam + 64) 1 (@nn n) (add (add (three .H22) (hg .H23)) hN) (by num)
  have s4 := term (U := unit s) (2 * s.params.lam) (x s) (@nn (g .H20)) (hg .H20) (by num)
  refine Rat.le_trans (addU (addU (addU (addU (addU (addU (addU (addU (addU t1 t2) t3) t4) t5) t6) t7)
    (addU (addU (addU c20 c1) c21) c22)) (addU t11 fat)) (addU (addU (addU (addU (addU s1 s2) s3) t10) fat) s4))
    (Rat.mul_le_mul_of_nonneg_right ?_ U)
  clear t1 t2 t3 t4 t5 t6 t7 t10 t11 c1 c20 c21 c22 fat hh hg hN hn s1 s2 s3 s4 three
  unfold lin; grind

/-- Counts as those of the reductions. -/
def Near (Q n : Nat) (h : Tag → Nat) : Prop := ∀ t, h t ≤ Q + 704 * (n + 1)

theorem near (s T b) {q : Tag → Nat} {Q} (hq : ∀ t, q t ≤ Q) (n) :
    Near Q n ((faest s T b).qhat q n) ∧ Near Q n ((faest s T b).qhatS q n) := by
  have a := Nat.mul_le_mul_right (n + 1) (show s.params.tau + 1 ≤ 34 by cases s <;> decide)
  have c := Nat.mul_le_mul_right (n + 1) (show s.params.nmult ≤ 704 by cases s <;> decide)
  constructor <;> intro t <;> have := hq t <;> cases t <;>
    simp only [Ctx.qhatS, Ctx.qhat, show (faest s T b).P = s.params from rfl] <;> omega

theorem stat_small (s T b) {h g : Tag → Nat} {Q n : Nat} (hn : n ≤ 2 ^ 64) (hh : Near Q n h) (hg : Near Q n g) :
    stat (faest s T b) h g n ≤ eps (faest s T b) Q n ∨ 1 ≤ eps (faest s T b) Q n := by
  simp only [eps, show (faest s T b).P = s.params from rfl]
  rcases Rat.le_total (a := (if s.params.em then 9 else 25) * (Q + 1024 * (n + 1) : Nat)) (b := 2 ^ s.params.lam) with small | l
  rotate_left
  · have p2 : (0 : Rat) < 2 ^ s.params.lam := Rat.pow_pos (by decide)
    have := div_le_div_right' (Rat.le_of_lt p2) l
    rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt p2)] at this
    exact .inr this
  have cap {h} (hh : Near Q n h) (t) : (h t : Rat) ≤ x s * 2 ^ s.params.lam := by
    refine Rat.le_trans (Rat.natCast_le_natCast.2 (Nat.le_trans (hh t)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (n + 1) (by decide : 704 ≤ 1024)) Q))) ?_
    have z := @nn (Q + 1024 * (n + 1))
    clear hn
    generalize ((Q + 1024 * (n + 1) : Nat) : Rat) = y at *
    generalize (2 : Rat) ^ s.params.lam = w at *
    unfold x; generalize s.params.em = e at *
    cases e <;> simp at small ⊢ <;> grind
  refine .inl (Rat.le_trans (stat_lin s T b h g n hn (cap hh) (cap hg)) ?_)
  rw [Rat.div_def _ (2 ^ _), show ((2 : Rat) ^ s.params.lam)⁻¹ = unit s by rw [unit, Rat.div_def, Rat.one_mul]]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (unit_pos s))
  have f {h} (hh : Near Q n h) (t) : (h t : Rat) ≤ Q + 704 * (n + 1) := by simpa using Rat.natCast_le_natCast.2 (hh t)
  have := f hh .H0; have := f hh .H1; have := f hh .H20; have := f hh .H21; have := f hh .H22; have := f hh .H23
  have := f hg .H20; have := @nn n; have := @nn Q
  clear f cap hn small
  unfold lin x; generalize s.params.em = e at *
  cases e <;> simp <;> grind

theorem absorb {p t a r ε η st : Rat} (h : p ≤ t + (1 + η) * r) (hs : st ≤ ε ∨ 1 ≤ ε) (hη : 0 ≤ η) (p1 : p ≤ 1) (t0 : 0 ≤ t)
    (a0 : 0 ≤ a) (hr : r ≤ a + st) : p ≤ t + (1 + η) * (a + ε) := by
  rcases hs with hs | hs
  · have := Rat.mul_le_mul_of_nonneg_left (show r ≤ a + ε by grind) hη; grind
  · have := Rat.mul_nonneg hη (show 0 ≤ a + ε by grind); grind

theorem both {C : Ctx} {A q qs Q η} (hη : 0 ≤ η)
    (h : C.advEUF A ≤ C.eufBoundCapped A q qs η) (h' : C.advSUF A ≤ C.sufBoundCapped A q qs η)
    (e : stat C (C.qhat q qs) (C.qhat q qs) qs ≤ eps C Q qs ∨ 1 ≤ eps C Q qs)
    (e' : stat C (C.qhatS q qs) (C.qhat q qs) qs ≤ eps C Q qs ∨ 1 ≤ eps C Q qs) :
    C.advEUF A ≤ eufClosed C A Q qs η ∧ C.advSUF A ≤ sufClosed C A Q qs η := by
  have tr (B) : 0 ≤ C.advTree η B := by clear h h' e e'; unfold Ctx.advTree; grind
  have ow (B) : 0 ≤ C.advOW B := prob_nn _
  have sp (B) : 0 ≤ C.advSPR B := prob_nn _
  have inj (B) : 0 ≤ if C.P.em then C.advInj B else 0 := by split; exact prob_nn _; exact Rat.le_refl
  have sq {a e : Nat} : 0 ≤ (a : Rat) * a / 2 ^ e := Ctx.rat_div_nn (Rat.mul_nonneg nn nn) (Rat.pow_nonneg (by decide))
  have col : 0 ≤ C.epsCol (C.qhat q qs) := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg sq sq) sq) sq
  unfold Ctx.eufBoundCapped at h
  unfold Ctx.sufBoundCapped at h'
  unfold eufClosed sufClosed
  refine ⟨absorb h e hη (probROM_le_one _) (tr _) (Rat.add_nonneg (ow _) (inj _)) ?_,
    absorb h' e' hη (probROM_le_one _) (tr _) (Rat.add_nonneg (Rat.add_nonneg (ow _) (inj _)) (sp _)) ?_⟩
  all_goals
    clear h h' e e' tr ow sp inj sq
    simp only [stat, amb, Ctx.restBound, Ctx.epsAmb]
    generalize ((C.P.tau * min _ (2 ^ 128) : Nat) : Rat) / 2 ^ (C.P.lam + 1) = z
    cases C.P.em <;> grind

theorem sameBoundChosenRho : SameBoundChosenRho := fun s T b hT _ _ qs hA _ hη _ hn hq =>
  have n := near s T b hq qs
  both hη (Ctx.euf_capped (faest_OK s T b hT) hA hη) (Ctx.suf_capped (faest_OK s T b hT) hA hη)
    (stat_small s T b hn n.1 n.1) (stat_small s T b hn n.2 n.1)

theorem sameBound : SameBound := fun s T b det hT A q qs hA η hη Q hn hq =>
  have h := sameBoundChosenRho s T b hT _ q qs (Ctx.adapt_bounded det hA) η hη Q hn hq
  ⟨Rat.le_trans (Ctx.advEUFWire_le det A) h.1, Rat.le_trans (Ctx.advSUFWire_le det A) h.2⟩

end Faest.Unmodified
