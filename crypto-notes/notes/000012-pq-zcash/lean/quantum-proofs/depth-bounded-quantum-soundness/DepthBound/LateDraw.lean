import DepthBound.SaltedMain
/-! A uniform salt can be drawn at any stage of any attacker, and an attacker can guess it. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {M X Y K : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype K] (A : Attacker M X Y n)
  (k0 : K) (t0 : ℕ)
/-- A state without its salt register. -/
def rest (w : St (K × M) X Y n) : St M X Y n := (w.1.2, w.2)
def drawStage (t : ℕ) : Matrix (St (K × M) X Y n) (St (K × M) X Y n) ℂ := Matrix.of fun w' w =>
  (if t = t0 then if w.1.1 = k0 then ((1 / √(Fintype.card K) : ℝ) : ℂ) else 0 else if w.1.1 = w'.1.1 then 1 else 0)
    * A.stage t (rest w') (rest w)
omit [AddCommGroup Y] in
theorem sum_salt {α : Type} [AddCommMonoid α] (f : St (K × M) X Y n → α) :
    ∑ w, f w = ∑ k, ∑ r : St M X Y n, f ((k, r.1), r.2) := by simp only [Fintype.sum_prod_type]
omit [AddCommGroup Y] in
theorem drawStage_ap (t : ℕ) (v) (w) : (drawStage A k0 t0 t *ᵥ v) w =
    if t = t0 then ((1 / √(Fintype.card K) : ℝ) : ℂ) * (A.stage t *ᵥ fun r => v ((k0, r.1), r.2)) (rest w)
    else (A.stage t *ᵥ fun r => v ((w.1.1, r.1), r.2)) (rest w) := by
  simp only [mulVec, dotProduct, drawStage, of_apply]
  rw [sum_salt]
  split_ifs with c
  · rw [Finset.sum_eq_single k0 (fun k _ e => by simp [e]) (by simp), Finset.mul_sum]
    simp only [if_true, mul_assoc]; rfl
  · rw [Finset.sum_eq_single w.1.1 (fun k _ e => by simp [e]) (by simp)]
    simp only [if_true, one_mul]; rfl
omit [AddCommGroup Y] in
theorem draw_weight (v) (E : K → Prop) {i : DecidablePred fun w : St (K × M) X Y n => E w.1.1} :
    ∑ w with E w.1.1, ‖(drawStage A k0 t0 t0 *ᵥ v) w‖ ^ 2 = (univ.filter E).card / Fintype.card K *
      ∑ r, ‖(A.stage t0 *ᵥ fun r => v ((k0, r.1), r.2)) r‖ ^ 2 := by
  rw [sum_filter, sum_salt, card_filter, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases c : E k <;> simp [c, drawStage_ap, rest, mul_pow, Finset.mul_sum]
/-- The attacker A, with a uniform salt drawn at stage t0 into a register that held k0. -/
def drawAt : Attacker (K × M) X Y n where
  S := A.S
  init w := if w.1.1 = k0 then A.init (rest w) else 0
  stage := drawStage A k0 t0
  wid s m := A.wid s m.2
  init_le := by
    rw [sum_salt, Finset.sum_eq_single k0 (fun k _ e => by simp [e]) (by simp)]
    simpa [rest] using A.init_le
  con t v := by
    by_cases c : t = t0
    · subst c
      have := draw_weight A k0 t v (fun _ => True) (i := inferInstance)
      have z : (Fintype.card K : ℝ) ≠ 0 := by have : Nonempty K := ⟨k0⟩; exact_mod_cast Fintype.card_ne_zero
      simp only [filter_true, card_univ, div_self z, one_mul] at this
      rw [this, sum_salt (fun w => ‖v w‖ ^ 2)]
      exact (A.con _ _).trans (Finset.single_le_sum (f := fun k => ∑ r : St M X Y n, ‖v ((k, r.1), r.2)‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ k0))
    · rw [sum_salt, sum_salt fun w => ‖v w‖ ^ 2]
      simp only [drawStage_ap, if_neg c]
      exact Finset.sum_le_sum fun k _ => A.con t fun r => v ((k, r.1), r.2)
  keep t w' w ne := A.keep t (rest w') (rest w) (mul_ne_zero_iff.1 ne).2
def drawLedger {Rec : Type} (recs : ℕ → M → Finset Rec)
    (keep : ∀ t w' w, A.stage t w' w ≠ 0 → ∀ s < t, recs s w'.1 = recs s w.1) :
    Ledger Prod.fst (drawAt A k0 t0).stage K Rec 1 (1 / Fintype.card K) where
  salt _ m := some (t0, m.1)
  recs s m := recs s m.2
  keep_salt t w' w ne _ s l ρ := by
    by_cases c : t = t0
    · simp [show t0 ≠ s by omega]
    · have := (mul_ne_zero_iff.1 ne).1
      rw [if_neg c] at this
      rw [show w.1.1 = w'.1.1 from by_contra fun e => this (if_neg e)]
  keep_recs t w' w ne := keep t (rest w') (rest w) (mul_ne_zero_iff.1 ne).2
  fresh t _ ρ v := by
    by_cases c : t0 = t
    · subst c
      have z : (Fintype.card K : ℝ) ≠ 0 := by have : Nonempty K := ⟨k0⟩; exact_mod_cast Fintype.card_ne_zero
      simp only [drawAt]
      rw [draw_weight A k0 t0 v fun k => some (t0, k) = some (t0, ρ),
        draw_weight A k0 t0 v fun k => ∃ ρ', some (t0, k) = some (t0, ρ'), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
      rw [card_eq_one.2 ⟨ρ, by ext; simp⟩]
      simp [z]
    · simp [c]
theorem drawAt_state (H : X → Y) : ∀ t w, (drawAt A k0 t0).state H t w =
    (if t < t0 then if w.1.1 = k0 then 1 else 0 else ((1 / √(Fintype.card K) : ℝ) : ℂ)) * A.state H t (rest w)
  | 0, w => by
    refine (drawStage_ap A k0 t0 0 _ w).trans ?_
    by_cases c : 0 = t0
    · subst c; simp [drawAt, rest, Attacker.state]
    · by_cases e : w.1.1 = k0 <;> simp [c, e, drawAt, rest, Attacker.state, Nat.pos_of_ne_zero (Ne.symm c), mulVec, dotProduct]
  | t + 1, w => by
    refine (drawStage_ap A k0 t0 _ _ w).trans ?_
    have e : ∀ k, (fun r : St M X Y n => (drawAt A k0 t0).batch H t ((drawAt A k0 t0).state H t) ((k, r.1), r.2)) =
        (if t < t0 then if k = k0 then 1 else 0 else ((1 / √(Fintype.card K) : ℝ) : ℂ)) • A.batch H t (A.state H t) :=
      fun k => funext fun r => drawAt_state H t _
    simp only [e, mulVec_smul, Pi.smul_apply, smul_eq_mul, Attacker.state]
    by_cases c : t + 1 = t0
    · subst c; simp
    · rw [if_neg c]; congr 1
      exact if_congr (by omega) rfl rfl

variable {Dg : Type} [Fintype Dg] (u : ℕ) (dig : Y → Dg) (rel : Y → Y → Prop) (s v ρ : Y)
/-- It makes its proof under a guess ρ, before the salt is drawn at stage 2. -/
def guesser := drawAt (twoStep (low u dig s v ρ) fun a _ => high u dig a) (0 : Y) 2
def guessLedger : Ledger Prod.fst (guesser u dig s v ρ).stage Y (Record (SPos u) (SIn u Dg Y) Y Unit) 1
    (1 / Fintype.card Y) :=
  drawLedger _ 0 2 (fun t m => if t = 2 then {proofS u dig s v (ρ, m)} else ∅) fun t w' w ne s' l => by
    split_ifs with c
    · replace ne : perm _ w' w ≠ 0 := ne
      obtain rfl : w' = _ := by_contra fun e => ne (if_neg e)
      simp only [show t ≠ 1 by omega, show t ≠ 2 by omega, if_false]
      rfl
    · rfl
theorem guesser_final (H : SIn u Dg Y → Y) (w) : (guesser u dig s v ρ).final H w = ((1 / √(Fintype.card Y) : ℝ) : ℂ) *
    (twoStep (low u dig s v ρ) fun a _ => high u dig a).final H (rest w) :=
  (drawAt_state _ 0 2 H 2 w).trans (by rw [if_neg (lt_irrefl _)]; rfl)
theorem guesser_logged : (guesser u dig s v ρ).Logged fun m => logS u dig s v (ρ, m.2) := fun H w k q hq => by
  rw [guesser_final, twoStep_final] at k
  have e : rest w = _ := by_contra fun c => k (by rw [pt, if_neg c, mul_zero])
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
  rw [show w.1.2 = _ from congrArg Prod.fst e]
  rcases a with (_ | _ | _) | _ <;> rfl
theorem guesser_lost (no : ∀ v, ¬ rel s v) (m Γ) : (guessLedger u dig s v ρ).Lost (twoSalting u dig)
    (twoSIop u dig rel fun _ => ()) 2 1 (logS u dig s v (ρ, m.2)) m Γ ↔ m.1 = ρ := by
  constructor
  · rintro ⟨s', -, π, a, -, -, ⟨l, s0, ρ', e, -, -, i, i1, i2, -, f⟩, -⟩
    obtain ⟨-, rfl⟩ : 2 = s0 ∧ m.1 = ρ' := Prod.mk.inj (Option.some.inj e)
    replace a : π ∈ if s' = 2 then {proofS u dig s v (ρ, m.2)} else ∅ := a
    split_ifs at a
    · rw [← f, mem_singleton.1 a, show (twoSalting u dig).c i = .inr _ from dif_pos ⟨i1, i2⟩]; rfl
    · simp at a
  · rintro rfl
    exact ⟨2, le_rfl, _, mem_singleton_self _, proofS_acc u dig rel _ s v _ (Or.inr rfl), fun _ b => mem_image_of_mem _ b,
      ⟨0, 2, _, rfl, le_rfl, by omega, proofS_under u dig s v _⟩, Or.inr (no _)⟩
theorem guesser_pr : real (guesser u dig s v ρ).final (fun _ w => w.1.1 = ρ) = 1 / Fintype.card Y := by
  unfold real
  rw [Finset.sum_congr rfl (g := fun _ => 1 / (Fintype.card Y : ℝ)) fun H _ => by
    rw [sum_salt, Finset.sum_eq_single ρ (fun k _ e => by simp [e]) (by simp)]
    simp only [guesser_final, twoStep_final, if_true, rest, pt]
    rw [Finset.sum_eq_single _ (fun r _ e => by rw [if_neg e]; simp) (by simp)]
    simp, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ card_fun_pos.ne']

end DepthBound
