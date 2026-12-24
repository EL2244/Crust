import LowerBounds.Trapdoor.Inside.Statement
import LowerBounds.Trapdoor.Proof.Run
import Common.Tools.OracleTable
/-! # A random oracle beside a private table

A run under the random oracle may read new points from a table that is drawn first. A run that answers the points of a
set `K` from that table, and passes the others on, goes as the run under the oracle whose table holds those answers. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common
open scoped ENNReal
variable {X B α β : Type}

theorem ex_on (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x ∈ p.support, F x ≤ G x) : ex p F ≤ ex p G := mean_mono p h
theorem ex_congr_on (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x ∈ p.support, F x = G x) : ex p F = ex p G :=
  le_antisymm (ex_on p fun x hx => (h x hx).le) (ex_on p fun x hx => (h x hx).ge)
theorem true_eq_ex (p : PMF Prop) : p True = ex p ind := by
  rw [apply_eq_ex]; congr 1; funext P; by_cases h : P <;> simp [h]

/-- The record `T` with the values of `g` set at all points of `K`. -/
def join (K : X → Prop) (g : X → B) (T : Record X B) : Record X B := fun x => if K x then some (g x) else T x
/-- The host that counts calls at points of `K`. -/
abbrev cnt (K : X → Prop) (x : X) (n : ℕ) : Calls X B (B × ℕ) := (fun b => (b, if K x then n + 1 else n)) <$> call x

section Fixed
/-- The record after a run on the list `T₀` and the table `g` is the list, with `g` at the points that are new. -/
theorem noting_fixed (T₀ : Record X B) (g : X → B) (p : Calls X B α) (T : Record X B)
    (h : ∀ x, T x = T₀ x ∨ (T₀ x = none ∧ T x = some (g x))) :
    ∀ r ∈ (fixed (fill T₀ g) (noting p T)).support, ∀ x, r.2 x = T₀ x ∨ (T₀ x = none ∧ r.2 x = some (g x)) := by
  induction p generalizing T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw q k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b T h r hb
  | ask x k ih =>
    refine ih (fill T₀ g x) (update T x (some (fill T₀ g x))) fun y => ?_
    by_cases e : y = x
    · subst e
      rcases h0 : T₀ y with _ | v <;> simp [fill, h0]
    · rw [update_of_ne e]; exact h y
theorem eq_join {T₀ T : Record X B} {g : X → B} (h : ∀ x, T x = T₀ x ∨ (T₀ x = none ∧ T x = some (g x))) :
    T = join (fun x => T x ≠ none ∧ T₀ x = none) g T₀ := by
  funext x
  unfold join
  split_ifs with c
  · rcases h x with e | e
    exacts [absurd (e.trans c.2) c.1, e.2]
  · rcases h x with e | e
    exacts [e, absurd ⟨by simp [e.2], e.1⟩ c]
end Fixed

variable [Fintype B] [Nonempty B]
/-- The host of the random oracle. -/
abbrev H (X B : Type) [Fintype B] [Nonempty B] : (x : X) → Record X B → PMF (B × Record X B) := (oracle X B).answer

theorem ex_ask (x : X) (k : B → Calls X B α) (T : Record X B) (F : α × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) (.ask x k) T) F = ex (H X B x T) fun r => ex (lawWith (H X B) (k r.1) r.2) F := ex_bind _ _ _
theorem ex_draw (q : PMF β) (k : β → Calls X B α) (T : Record X B) (F : α × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) (.draw q k) T) F = ex q fun b => ex (lawWith (H X B) (k b) T) F := ex_bind _ _ _
theorem ex_ret (a : α) (T : Record X B) (F : α × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) (.ret a : Calls X B α) T) F = F (a, T) := ex_pure _ _
theorem ex_seq (p : Calls X B α) (f : α → Calls X B β) (T : Record X B) (F : β × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) (p.bind f) T) F = ex (lawWith (H X B) p T) fun r => ex (lawWith (H X B) (f r.1) r.2) F := by
  rw [lawWith_bind, ex_bind]
theorem ex_H_some {x : X} {T : Record X B} {v : B} (h : T x = some v) (F : B × Record X B → ℝ≥0∞) :
    ex (H X B x T) F = F (v, T) := (congrArg (ex · F) (ro_some (fun _ : X => unif B) h)).trans (ex_pure _ _)
theorem ex_H_none {x : X} {T : Record X B} (h : T x = none) (F : B × Record X B → ℝ≥0∞) :
    ex (H X B x T) F = ex (unif B) fun v => F (v, update T x (some v)) :=
  (congrArg (ex · F) (ro_none (fun _ : X => unif B) h)).trans (ex_map _ _ _)
/-- At a point outside `K` the oracle answers alike from both tables. -/
theorem ex_H_join {K : X → Prop} (g : X → B) {x : X} (h : ¬ K x) (T : Record X B) (F : B × Record X B → ℝ≥0∞) :
    ex (H X B x (join K g T)) F = ex (H X B x T) fun r => F (r.1, join K g r.2) := by
  have e : join K g T x = T x := if_neg h
  rcases hT : T x with _ | v
  · rw [ex_H_none (e.trans hT), ex_H_none hT]
    congr 1; funext v; congr 2; funext y
    by_cases c : y = x
    · subst c; simp [join, h]
    · simp [join, update_of_ne c]
  · rw [ex_H_some (e.trans hT), ex_H_some hT]

/-- A record that starts as the oracle's table stays so. -/
theorem ex_noting (p : Calls X B α) (T : Record X B) (F : (α × Record X B) × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) (noting p T) T) F = ex (lawWith (H X B) p T) fun r => F (r, r.2) := by
  induction p generalizing T with
  | ret a => exact (ex_ret _ _ _).trans (ex_ret a T fun r => F (r, r.2)).symm
  | draw q k ih =>
    exact (ex_draw q (fun b => noting (k b) T) T F).trans ((congrArg (ex q) (funext fun b => ih b T)).trans
      (ex_draw q k T _).symm)
  | ask x k ih =>
    refine (ex_ask x (fun b => noting (k b) (update T x (some b))) T F).trans ?_
    rw [ex_ask]
    refine ex_congr_on _ fun r hr => ?_
    rw [← (mem_ro (fun _ : X => unif B) hr).1]; exact ih r.1 r.2
/-- A program that asks only points with known answers runs on those answers, and leaves the table as it is. -/
theorem ex_known {tag : X → Prop} {f : X → B} {T : Record X B} (hT : ∀ x, tag x → T x = some (f x)) (p : Calls X B α)
    (hp : p.Calls (fun x => decide (¬ tag x)) 0) (T₁ : Record X B) (F : α → Record X B → ℝ≥0∞) :
    (ex (lawWith (H X B) (noting p T₁) T) fun a => F a.1.1 a.2) = ex (fixed f p) fun y => F y T := by
  induction p generalizing T₁ with
  | ret a => exact (ex_ret _ _ _).trans (ex_pure a fun y => F y T).symm
  | draw q k ih =>
    exact (ex_draw q (fun b => noting (k b) T₁) T _).trans
      ((congrArg (ex q) (funext fun b => ih b (hp b) T₁)).trans (ex_bind _ _ _).symm)
  | ask x k ih =>
    have t : tag x := by by_contra c; simpa [c] using hp.1
    refine (ex_ask x (fun b => noting (k b) (update T₁ x (some b))) T _).trans ?_
    rw [ex_H_some (hT x t)]
    exact ih (f x) (by simpa using hp.2 (f x)) _

/-- The count does not fall. -/
theorem ex_count_ge (K : X → Prop) (p : Calls X B α) (c : ℕ) (T : Record X B) :
    ∀ r ∈ (lawWith (H X B) (p.serve (cnt K) c) T).support, c ≤ r.1.2 := by
  induction p generalizing c T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact le_rfl
  | draw q k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b c T r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact le_trans (by split_ifs <;> omega) (ih b.1 (if K x then c + 1 else c) b.2 r hb)
theorem ex_cnt_ask (K : X → Prop) (x : X) (k : B → Calls X B α) (c : ℕ) (T : Record X B) (F : (α × ℕ) × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) ((Prog.ask x k : Calls X B α).serve (cnt K) c) T) F =
      ex (H X B x T) fun r => ex (lawWith (H X B) ((k r.1).serve (cnt K) (if K x then c + 1 else c)) r.2) F :=
  ex_ask x (fun b => (k b).serve (cnt K) (if K x then c + 1 else c)) T F

/-- **The verifier's step.** A run that asks no point of `K` does not see the values there. -/
theorem blind_le (K : X → Prop) (g : X → B) (p : Calls X B Prop) (c : ℕ) (T : Record X B) :
    (ex (lawWith (H X B) (p.serve (cnt K) c) (join K g T)) fun r => ind (r.1.1 ∧ ¬ c < r.1.2)) ≤
      ex (lawWith (H X B) p T) fun r => ind r.1 := by
  induction p generalizing T with
  | ret a => exact (ex_ret _ _ _).trans_le ((ind_mono And.left).trans (ex_ret a T fun r => ind r.1).ge)
  | draw q k ih =>
    exact (ex_draw q (fun b => (k b).serve (cnt K) c) _ _).trans_le
      ((ex_mono q fun b => ih b T).trans (ex_draw q k T _).ge)
  | ask x k ih =>
    rw [ex_cnt_ask, ex_ask]
    by_cases h : K x
    · rw [if_pos h]
      refine le_trans ((ex_mono _ fun r => (ex_on _ fun a ha => ?_).trans (ex_const _ 0).le).trans (ex_const _ 0).le) zero_le
      exact (ind_neg fun e => e.2 (ex_count_ge K _ _ _ a ha)).le
    · rw [if_neg h, ex_H_join g h]; exact ex_mono _ fun r => ih r.1 r.2

/-- **The outer prover's step, with a cap.** -/
theorem capped_le (K : X → Prop) (g : X → B) (idle : α) (Φ : α → Record X B → ℝ≥0∞) (hΦ : ∀ a T, Φ a T ≤ 1)
    (p : Calls X B α) (c n : ℕ) (T : Record X B) :
    (ex (lawWith (H X B) (p.serve (cnt K) c) (join K g T)) fun r => Φ r.1.1 r.2) ≤
      (ex (lawWith (H X B) (capped K g idle p n) T) fun r => Φ r.1 (join K g r.2)) +
      ex (lawWith (H X B) (p.serve (cnt K) c) (join K g T)) fun r => ind (c + n < r.1.2) := by
  induction p generalizing c n T with
  | ret a => exact (ex_ret _ _ _).trans_le (le_add_right (ex_ret a T fun r => Φ r.1 (join K g r.2)).ge)
  | draw q k ih =>
    refine (ex_draw q (fun b => (k b).serve (cnt K) c) _ _).trans_le ((ex_mono q fun b => ih b c n T).trans ?_)
    rw [ex_add]
    exact add_le_add (ex_draw q (fun b => capped K g idle (k b) n) T _).ge (ex_draw q (fun b => (k b).serve (cnt K) c) _ _).ge
  | ask x k ih =>
    rw [ex_cnt_ask, ex_cnt_ask, capped]
    by_cases h : K x
    · have e : join K g T x = some (g x) := if_pos h
      rw [if_pos h, if_pos h, ex_H_some e, ex_H_some e]
      rcases n with _ | n
      · refine (ex_le_one _ fun r => hΦ ..).trans (le_add_left ((ex_const _ 1).ge.trans (ex_on _ fun a ha => ?_)))
        exact (ind_pos (ex_count_ge K _ _ _ a ha)).ge
      · rw [if_neg n.succ_ne_zero, show c + (n + 1) = c + 1 + n by omega]; exact ih (g x) (c + 1) n T
    · rw [if_neg h, if_neg h, ex_H_join g h, ex_H_join g h, ex_ask, ← ex_add]
      exact ex_mono _ fun r => ih r.1 c n r.2
/-- **The outer prover's step, with no cap.** -/
theorem shielded_eq (K : X → Prop) (g : X → B) (Φ : α → Record X B → ℝ≥0∞) (p : Calls X B α) (c : ℕ) (T : Record X B) :
    (ex (lawWith (H X B) (p.serve (cnt K) c) (join K g T)) fun r => Φ r.1.1 r.2) =
      ex (lawWith (H X B) (shielded K g p) T) fun r => Φ r.1 (join K g r.2) := by
  induction p generalizing c T with
  | ret a => exact (ex_ret _ _ _).trans (ex_ret a T fun r => Φ r.1 (join K g r.2)).symm
  | draw q k ih =>
    exact (ex_draw q (fun b => (k b).serve (cnt K) c) _ _).trans
      ((congrArg (ex q) (funext fun b => ih b c T)).trans (ex_draw q (fun b => shielded K g (k b)) T _).symm)
  | ask x k ih =>
    have s : shielded K g (.ask x k) = Prog.bind (if K x then pure (g x) else call x) fun b => shielded K g (k b) := rfl
    rw [ex_cnt_ask, s]
    by_cases h : K x
    · have e : join K g T x = some (g x) := if_pos h
      rw [if_pos h, if_pos h, ex_H_some e]; exact ih (g x) _ T
    · rw [if_neg h, if_neg h, ex_H_join g h]
      exact (congrArg (ex _) (funext fun r : B × Record X B => ih r.1 c r.2)).trans
        (ex_ask x (fun b => shielded K g (k b)) T _).symm

variable [Fintype X]
/-- A fresh value at one place of a uniform table leaves it uniform. -/
theorem ex_again (x : X) (G : (X → B) → ℝ≥0∞) :
    ex (unif (X → B)) G = ex (unif B) fun v => ex (unif (X → B)) fun g => G (update g x v) := by
  let e : (X → B) × B → (X → B) × B := fun z => (update z.1 x z.2, z.1 x)
  have he : Involutive e := fun z => by simp [e]
  have := Equiv.sum_comp (he.toPerm e) fun z : (X → B) × B => G z.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm] at this
  simp only [ex, tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  rw [show ∑ v, ∑ g, G (update g x v) = _ from this, mul_left_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← mul_assoc ((Fintype.card B : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **New points may be read from a table that is drawn first.** -/
theorem ex_eager (p : Calls X B α) (T : Record X B) (F : α × Record X B → ℝ≥0∞) :
    ex (lawWith (H X B) p T) F = ex (unif (X → B)) fun g => ex (fixed (fill T g) (noting p T)) F := by
  induction p generalizing T with
  | ret a => rw [ex_ret]; exact ((congrArg (ex _) (funext fun g => ex_pure (a, T) F)).trans (ex_const _ _)).symm
  | draw q k ih =>
    rw [ex_draw, funext fun b => ih b T, ex_comm]
    exact congrArg (ex _) (funext fun g => (ex_bind q (fun b => fixed (fill T g) (noting (k b) T)) F).symm)
  | ask x k ih =>
    have s : ∀ g, fixed (fill T g) (noting (.ask x k) T) =
        fixed (fill T g) (noting (k (fill T g x)) (update T x (some (fill T g x)))) := fun _ => rfl
    rw [ex_ask]; simp only [s]
    rcases h : T x with _ | v
    · rw [ex_H_none h, ex_again x]
      congr 1; funext v
      rw [ih v]
      congr 1; funext g
      have e1 : fill T (update g x v) x = v := by simp [fill, h]
      have e2 : fill T (update g x v) = fill (update T x (some v)) g := by
        funext y
        by_cases c : y = x
        · subst c; simp [fill, h]
        · simp [fill, update_of_ne c]
      rw [e1, e2]
    · have e1 : ∀ g, fill T g x = v := fun g => by simp [fill, h]
      have e2 : update T x (some v) = T := by rw [← h, update_eq_self]
      rw [ex_H_some h, ih v]; simp only [e1, e2]
/-- **The values on a set of new points may be drawn first**, for a test that does not read the table. -/
theorem ex_early (K : X → Prop) (p : Calls X B α) (T : Record X B) (F : α → ℝ≥0∞) :
    (ex (lawWith (H X B) p T) fun r => F r.1) = ex (unif (X → B)) fun g =>
      ex (lawWith (H X B) p (join (fun x => K x ∧ T x = none) g T)) fun r => F r.1 := by
  induction p generalizing T with
  | ret a => simp only [ex_ret, ex_const]
  | draw q k ih => simp only [ex_draw]; rw [funext fun b => ih b T, ex_comm]
  | ask x k ih =>
    simp only [ex_ask]
    by_cases c : K x ∧ T x = none
    · rw [ex_H_none c.2, ex_again x]
      congr 1; funext v
      rw [ih v]
      congr 1; funext g
      rw [ex_H_some (v := v) (by simp [join, c])]
      congr 2; funext y
      by_cases e : y = x
      · subst e; simp [join, c]
      · simp [join, update_of_ne e]
    · simp only [fun g => ex_H_join (K := fun x => K x ∧ T x = none) g c]
      rw [ex_comm]
      refine ex_congr_on _ fun r hr => ?_
      rw [ih r.1 r.2]
      congr 1; funext g; congr 2; funext y
      rw [(mem_ro (fun _ : X => unif B) hr).1]
      by_cases e : y = x
      · subst e; simp [join, c]
      · simp [join, update_of_ne e]

end LowerBounds.Trapdoor.Inside
