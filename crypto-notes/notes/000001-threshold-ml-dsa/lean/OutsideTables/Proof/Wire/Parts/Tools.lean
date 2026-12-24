import MoulinCores.Proof.Cells
import Common.KeyOnly.Proof.Fixed
import Common.KeyOnly.Proof.Whole

/-! # Cells in two classes: some are fixed ahead, and the others are drawn at their first read -/
noncomputable section
namespace OutsideTables.Wire.Parts
open Common Common.KeyOnly Classical Function
open MoulinCores (Blur)
open scoped ENNReal
variable {Z Q α β σ : Type} {V : Z → Type} {A : Q → Type}

/-! ## Programs that call a set of cells -/
section Only
variable {P : Z → Prop}
theorem only_pure (a : α) : Only P (pure a : Prog Z V α) := trivial
theorem only_bind {q : Prog Z V α} {f : α → Prog Z V β} (h : Only P q) (h' : ∀ a, Only P (f a)) : Only P (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {q : Prog Z V α} (f : α → β) (h : Only P q) : Only P (f <$> q) := only_bind h fun _ => trivial
theorem only_call {z : Z} (h : P z) : Only P (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem only_sample (μ : PMF α) : Only P (sample μ : Prog Z V α) := fun _ _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_ite {c : Prop} [Decidable c] {q q' : Prog Z V α} (h : c → Only P q) (h' : ¬ c → Only P q') : Only P (if c then q else q') := by
  split_ifs with e
  exacts [h e, h' e]
theorem only_mono {P' : Z → Prop} (m : ∀ z, P z → P' z) {q : Prog Z V α} (h : Only P q) : Only P' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨m _ h.1, fun r => ih r (h.2 r)⟩
theorem fixed_congr {g g' : (z : Z) → V z} (e : ∀ z, P z → g z = g' z) {q : Prog Z V α} (h : Only P q) : fixed g q = fixed g' q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun b hb => ih b (h b hb)
  | ask x k ih => rw [fixed, fixed, ← e x h.1]; exact ih _ (h.2 _)
end Only
theorem leaves_bind {P : β → Prop} (q : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_fixed {P : α → Prop} (g : (z : Z) → V z) {q : Prog Z V α} (h : Leaves P q) : ∀ a ∈ (fixed g q).support, P a := by
  induction q with
  | ret a => intro b hb; rw [fixed, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
  | draw l k ih => intro b hb; rw [fixed, PMF.mem_support_bind_iff] at hb; obtain ⟨c, -, hc⟩ := hb; exact ih c (h c) b hc
  | ask x k ih => exact ih _ (h _)
theorem fixed_each (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each, each, fixed_bind]; simp only [fixed_bind, ih]; rfl
theorem each_pure' {n : ℕ} (v : Fin n → α) : each n (fun i => PMF.pure (v i)) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, ih]
    show (PMF.pure _).bind (fun a => (PMF.pure _).bind fun w => PMF.pure (Fin.cons a w)) = _
    rw [PMF.pure_bind, PMF.pure_bind]; exact congrArg PMF.pure (Fin.cons_self_tail v)

/-! ## The two classes -/
variable (ν : (z : Z) → PMF (V z)) (Late : Z → Prop) (g : (z : Z) → V z)
/-- Late cells are drawn at their first read, and the others follow `g`. -/
def mixed (z : Z) (T : Tab V) : PMF (V z × Tab V) := if Late z then ro ν z T else .pure (g z, T)
/-- The function that the drawn late cells and `g` give. -/
def lay (T : Tab V) (z : Z) : V z := if Late z then (T z).getD (g z) else g z
/-- Code that reads drawn cells alone leaves the table. -/
theorem mixed_drawn (T : Tab V) {q : Prog Z V α} (h : Only (fun z => Late z → T z ≠ none) q) :
    lawWith (mixed ν Late g) q T = (fixed (lay Late g T) q).map (·, T) := by
  induction q with
  | ret a => rw [fixed, PMF.pure_map]; rfl
  | draw l k ih => rw [lawWith, fixed, PMF.map_bind]; exact bind_congr_support _ fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e : mixed ν Late g x T = .pure (lay Late g T x, T) := by
      unfold mixed lay
      split_ifs with l
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.1 l)
        rw [ro_some ν hv, hv]; rfl
      · rfl
    rw [lawWith, e, PMF.pure_bind, fixed]; exact ih _ (h.2 _)
/-- The table with one more cell. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
@[simp] theorem put_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem mixed_fresh {z : Z} {T : Tab V} (l : Late z) (h : T z = none) (k : V z → Prog Z V α) :
    lawWith (mixed ν Late g) (call z >>= k) T = (ν z).bind fun v => lawWith (mixed ν Late g) (k v) (put T z v) := by
  rw [lawWith_call_seq, mixed, if_pos l, ro_none ν h, PMF.bind_map]; rfl
/-- The host that keeps the late cells in a table of its own. -/
def keep (z : Z) (T : Tab V) : Prog Z V (V z × Tab V) := if Late z then sample (ro ν z T) else (·, T) <$> call z
theorem lazy_keep (q : Prog Z V α) (T T' U : Tab V) (e : ∀ z, U z = if Late z then T z else T' z) :
    lazy ν q U = lazy ν (Prod.fst <$> q.serve (keep ν Late) T) T' := by
  induction q generalizing T T' U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T T' U e)
  | ask x k ih =>
    have a (W : Tab V) (q : Prog Z V α) (k : V x → Prog Z V α) : lazy ν (.ask x k) W = (ro ν x W).bind fun r => lazy ν (k r.1) r.2 := by
      simp only [Blur.lazy_ro]; exact PMF.map_bind ..
    rw [a U (.ask x k), Prog.serve, ← Prog.bind_eq, map_bind, keep]
    split_ifs with l
    · have ex : U x = T x := by rw [e, if_pos l]
      show _ = (ro ν x T).bind _
      rcases hT : T x with _ | v
      · rw [ro_none ν hT, ro_none ν (ex.trans hT), PMF.bind_map, PMF.bind_map]
        refine congrArg _ (funext fun v => ih v _ _ _ fun z => ?_)
        by_cases z = x
        · subst z; simp [l]
        · simp [*]
      · rw [ro_some ν hT, ro_some ν (ex.trans hT), PMF.pure_bind, PMF.pure_bind]; exact ih v _ _ _ e
    · have ex : U x = T' x := by rw [e, if_neg l]
      rw [bind_map_left, ← Prog.ask_eq, a T' (.ask x k)]
      rcases hT : T' x with _ | v
      · rw [ro_none ν hT, ro_none ν (ex.trans hT), PMF.bind_map, PMF.bind_map]
        refine congrArg _ (funext fun v => ih v _ _ _ fun z => ?_)
        by_cases z = x
        · subst z; simp [l]
        · simp [*]
      · rw [ro_some ν hT, ro_some ν (ex.trans hT), PMF.pure_bind, PMF.pure_bind]; exact ih v _ _ _ e
theorem fixed_keep (q : Prog Z V α) (T : Tab V) : fixed g (q.serve (keep ν Late) T) = lawWith (mixed ν Late g) q T := by
  induction q generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    have e : fixed g (keep ν Late x T) = mixed ν Late g x T := by
      unfold keep mixed
      split_ifs
      · exact fixed_sample ..
      · rw [fixed_map, fixed_call, PMF.pure_map]
    rw [Prog.serve, ← Prog.bind_eq, fixed_bind, e, lawWith]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A bound that holds for each choice of the cells that are fixed ahead holds under random oracles. -/
theorem lazy_le_of_mixed [∀ z, Countable (V z)] (q q' : Prog Z V Prop)
    (h : ∀ g, mean (lawWith (mixed ν Late g) q fun _ => none) (fun r => ind r.1) ≤ mean (lawWith (mixed ν Late g) q' fun _ => none) fun r => ind r.1) :
    lazy ν q (fun _ => none) True ≤ lazy ν q' (fun _ => none) True := by
  rw [lazy_keep ν Late q (fun _ => none) (fun _ => none) _ (by simp), lazy_keep ν Late q' (fun _ => none) (fun _ => none) _ (by simp)]
  have z (g : (z : Z) → V z) : fixed g (pure False : Prog Z V Prop) True = 0 := by
    rw [fixed_pure]; exact PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : Prog Z V Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Whole.lift ν (Prod.fst <$> q.serve (keep ν Late) fun _ => none) (Prod.fst <$> q'.serve (keep ν Late) fun _ => none)
    (pure False) (pure False) 1 0 fun g => by
      simp only [z, add_zero, one_mul, fixed_map, fixed_keep, ← mean_ind_true, mean_map]; exact h g
  simpa [z'] using this

end OutsideTables.Wire.Parts
