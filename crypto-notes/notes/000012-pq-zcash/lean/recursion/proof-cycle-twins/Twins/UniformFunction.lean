import Twins.BarredValues
/-! Lazy sampling is a uniform function, if cells are finitely many; LateTruePair as an event on the function. -/
open Classical Finset
namespace LazyTwins
variable {C V α : Type}
/-- result and log (distinct cells in order of first call) of P on the function O, from the log D -/
noncomputable def trace (O : C → V) : Prog C V α → Log C V → Option α × Log C V
  | .ret a, D => (some a, D)
  | .fail, D => (none, D)
  | .call c k, D => trace O (k (O c)) (if get D c = none then (c, O c) :: D else D)
/-- the mean over a finite type -/
noncomputable def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω
/-- O off the log, the log's values on it -/
noncomputable def ov (D : Log C V) (O : C → V) (c : C) : V := (get D c).getD (O c)
theorem ov_nil (O : C → V) : ov [] O = O := rfl
theorem avg_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg; gcongr with x; exact h x
theorem avg_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]
theorem avg_mul {Ω : Type} [Fintype Ω] (a : ℝ) (f : Ω → ℝ) : avg (fun x => a * f x) = a * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]
theorem avg_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω => a) = a := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]
variable [Fintype C] [Fintype V] [Nonempty V] {D : Log C V} {c : C}
/-- the value of an uncalled cell is uniform, given the rest -/
theorem avg_step (g : get D c = none) (F : (C → V) → ℝ) :
    avg (fun O => F (ov D O)) = avg fun v => avg fun O => F (ov ((c, v) :: D) O) := by
  have inv : Function.Involutive fun x : V × (C → V) => (x.2 c, Function.update x.2 c x.1) := fun x => by simp
  have e : ∀ x : V × (C → V), ov ((c, x.2 c) :: D) (Function.update x.2 c x.1) = ov D x.2 := fun x => by
    funext y; by_cases h : c = y
    · subst h; simp [ov, get, g]
    · simp [ov, get, h, Ne.symm h]
  have h := Equiv.sum_comp inv.toPerm fun x : V × (C → V) => F (ov ((c, x.1) :: D) x.2)
  simp only [Function.Involutive.coe_toPerm, e, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at h
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, ← sum_div, ← h]; field_simp
theorem ex_eq_avg (φ : Option α → Log C V → ℝ) (P : Prog C V α) (D : Log C V) :
    ex φ P D = avg fun O => φ (trace (ov D O) P D).1 (trace (ov D O) P D).2 := by
  induction P generalizing D with
  | ret a => exact (avg_const _).symm
  | fail => exact (avg_const _).symm
  | call c k ih =>
    cases g : get D c with
    | some v => simp [ex_old g, ih, trace, g, ov]
    | none =>
      rw [ex_new g, avg_step g fun O => φ (trace O (.call c k) D).1 (trace O (.call c k) D).2]
      simp [ih, trace, g, ov, get, avg]
/-- **Lazy sampling.** pr is the share of functions whose log has the property. -/
theorem pr_uniform (P : Prog C V α) (E : Log C V → Prop) :
    pr P [] E = dens fun O : C → V => E (trace O P []).2 := by
  rw [pr, ex_eq_avg, dens_eq]; rfl
/-- A mean that does not grow at a first call does not grow along a run. -/
theorem avg_run (M : (C → V) → Log C V → ℝ) (h : ∀ D c, get D c = none →
    avg (fun O => M (ov D O) ((c, ov D O c) :: D)) ≤ avg fun O => M (ov D O) D) (P : Prog C V α) (D : Log C V) :
    avg (fun O => M (ov D O) (trace (ov D O) P D).2) ≤ avg fun O => M (ov D O) D := by
  induction P generalizing D with
  | ret a => exact le_rfl
  | fail => exact le_rfl
  | call c k ih =>
    cases g : get D c with
    | some v => simpa [trace, g, ov] using ih v D
    | none =>
      refine le_trans ?_ (h D c g)
      rw [avg_step g fun O => M O (trace O (.call c k) D).2, avg_step g fun O => M O ((c, O c) :: D)]
      exact avg_mono fun v => by simpa [trace, g, ov, get] using ih v ((c, v) :: D)
theorem avg_cell (g : get D c = none) (E : V → Prop) : avg (fun O => if E (ov D O c) then (1 : ℝ) else 0) = dens E := by
  rw [avg_step g fun O => if E (O c) then (1 : ℝ) else 0, dens_eq]
  simp only [ov, get, ite_true, Option.getD_some, avg_const]; rfl
namespace Sys
variable {T : Ty} (S : Sys T)
/-- LateTruePair: z is a record cell, and the first pair uncalled at its first call is true for O -/
def LateTruePair (O : T.C → T.V) (E : L T) (z : T.C) : Prop := ∃ c x, S.late E z = some (c, x) ∧ S.ok x (O c)
/-- **Late pair.** For any caller, LateTruePair has chance at most p times the mean number of record calls. -/
theorem late_pair [Fintype T.C] [Fintype T.V] [Nonempty T.V] {p : ℝ} (p0 : 0 ≤ p) (R : ∀ x, dens (S.ok x) ≤ p)
    (P : P T α) : dens (fun O : T.C → T.V => ∃ q ∈ (trace O P []).2, S.LateTruePair O (trace O P []).2 q.1) ≤
      p * avg fun O : T.C → T.V => ((trace O P []).2.countP fun q => S.cls q.1 = .rcd : ℕ) := by
  have h := avg_run (fun O E => (if ∃ q ∈ E, S.LateTruePair O E q.1 then 1 else 0) +
    -p * (E.countP fun q => S.cls q.1 = .rcd : ℕ)) (fun D z g => ?_) P []
  · simp only [ov_nil, avg_add, avg_mul] at h
    rw [dens_eq]
    simp only [avg] at h ⊢; simp at h ⊢; linarith
  have e : ∀ v, ∀ q ∈ D, S.late ((z, v) :: D) q.1 = S.late D q.1 := fun v q m => by
    have ne : z ≠ q.1 := fun e => get_none g q.2 (e ▸ m)
    simp only [late, older, ne, ite_false]
  obtain ⟨y, hy, h2⟩ : ∃ y, (∀ v, S.late ((z, v) :: D) z = y) ∧
      ∀ c x, y = some (c, x) → get D c = none ∧ S.cls z = .rcd := by
    refine ⟨_, fun v => by simp only [late, older, ite_true]; rfl, fun c x h => ?_⟩
    split at h
    · rename_i e; exact ⟨by simpa using List.find?_some h, cls_some e⟩
    · cases h
  have b : ∀ O v, (∃ q ∈ (z, v) :: D, S.LateTruePair O ((z, v) :: D) q.1) ↔
      (∃ c x, y = some (c, x) ∧ S.ok x (O c)) ∨ ∃ q ∈ D, S.LateTruePair O D q.1 := fun O v => by
    simp only [List.exists_mem_cons_iff, LateTruePair, hy]
    exact or_congr_right (exists_congr fun q => and_congr_right fun m => by rw [e v q m])
  simp only [b, List.countP_cons]
  rcases y with _ | ⟨c, x⟩
  · refine avg_mono fun O => ?_
    simp only [reduceCtorEq, false_and, exists_false, false_or]
    push_cast; split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := h2 c x rfl
    refine (avg_mono (g := fun O => ((if S.ok x (ov D O c) then 1 else 0) + -p) + ((if ∃ q ∈ D, S.LateTruePair (ov D O) D q.1
      then 1 else 0) + -p * (D.countP fun q => S.cls q.1 = .rcd : ℕ))) fun O => ?_).trans
      (by rw [avg_add, avg_add, avg_cell h1, avg_const]; exact add_le_of_nonpos_left (by linarith [R x]))
    by_cases a : S.ok x (ov D O c) <;> by_cases b : ∃ q ∈ D, S.LateTruePair (ov D O) D q.1 <;>
      simp only [a, b, h2, Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left', or_true,
        or_false, ite_true, ite_false, decide_true] <;> push_cast <;> linarith
end Sys
end LazyTwins
