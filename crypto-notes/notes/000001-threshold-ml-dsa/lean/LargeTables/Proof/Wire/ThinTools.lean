import LargeTables.Proof.Wire.Sums
import LargeTables.Proof.Wire.Plan
import MoulinCores.Proof.Wire.Locks.Tools
import MoulinCores.Proof.Wire.Pads.Cells
import Common.Tools.Given

/-! # Tools for the step from covers to traces -/
noncomputable section
namespace LargeTables.Wire.Thin
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open MoulinCores (coupled_maps coupled_binds coupled_seq)
open MoulinCores.Wire.Locks (Reads)
open MoulinCores.Wire.Pads (ro_eq)
open scoped ENNReal

section General
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {A : Z → Prop}
theorem reads_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Reads A (f i)) : Reads A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_foldlM {f : β → α → Prog Z V β} (h : ∀ b x, Reads A (f b x)) (l : List α) (b : β) : Reads A (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (h b x).bind ih
theorem reads_ite {c : Prop} [Decidable c] {a b : Prog Z V α} (ha : Reads A a) (hb : Reads A b) : Reads A (if c then a else b) := by
  split; exacts [ha, hb]
theorem reads_via {Z' : Type} {V' : Z' → Type} {A' : Z' → Prop} {g : (z : Z') → Prog Z V (V' z)} (hg : ∀ z, A' z → Reads A (g z)) {q : Prog Z' V' α}
    (h : Reads A' q) : Reads A (q.via g) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact (hg z h.1).bind fun v => ih v (h.2 v)
theorem reads_all (q : Prog Z V α) : Reads (fun _ => True) q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
/-- A program that reads points in A gives one result on tables that agree on A, and leaves all other points. -/
theorem same_on {q : Prog Z V α} (h : Reads A q) {T T' : Tab V} (e : ∀ z, A z → T z = T' z) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ (∀ z, A z → r.2 z = r'.2 z) ∧ ∀ z, ¬ A z → r.2 z = T z) ∧ r' ∈ (lawWith (ro ν) q T').support) 1 0
      (lawWith (ro ν) q T) (lawWith (ro ν) q T') := by
  refine MoulinCores.Wire.Pads.coupled_and ?_ fun _ h => h
  induction q generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (h b) e
  | ask z k ih =>
    refine coupled_seq (Rel := fun r r' => r.1 = r'.1 ∧ (∀ y, A y → r.2 y = r'.2 y) ∧ ∀ y, ¬ A y → r.2 y = T y) ?_ ?_
    · rw [ro_eq, ro_eq, e z h.1]
      refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun y hy => update_of_ne (show y ≠ z from fun c => hy (c ▸ h.1)) _ _⟩
      by_cases c : y = z
      · subst c; simp
      · simp [update_of_ne c, e y hy]
    · rintro ⟨v, U⟩ ⟨v', U'⟩ ⟨rfl, b, c⟩
      exact (ih v (h.2 v) b).mono (fun r r' k => ⟨k.1, k.2.1, fun y hy => (k.2.2 y hy).trans (c y hy)⟩) le_rfl le_rfl
end General

variable {p : Profile} {R : Rings p}
abbrev Ker (R : Rings p) := LinearMap.ker R.long.tr
abbrev law {α : Type} (q : OnCells R α) (T : Cells R) : PMF (α × Cells R) := lawWith (ro Cell.law) q T
/-- Reads the covers with the names κ at the indices that meet P. -/
def readSome {n : ℕ} (P : Fin n → Prop) (κ : Fin n → Name) : OnCells R (Fin n → Ker R) := each n fun i => if P i then cell (.cover (κ i)) else pure 0
theorem read_known {n : ℕ} (P : Fin n → Prop) (κ : Fin n → Name) (z : Fin n → Ker R) (T : Cells R) (h : ∀ i, P i → T (.cover (κ i)) = some (z i)) :
    law (readSome P κ) T = .pure (fun i => if P i then z i else 0, T) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    have a : law (if P 0 then cell (.cover (κ 0)) else pure 0 : OnCells R (Ker R)) T = .pure (if P 0 then z 0 else 0, T) := by
      split_ifs with c
      · rw [law, cell, lawWith_call, ro_some _ (h 0 c)]
      · rfl
    have b := ih (fun i => P i.succ) (fun i => κ i.succ) (fun i => z i.succ) fun i => h i.succ
    simp only [law, readSome, each, lawWith_seq] at a b ⊢
    rw [a, PMF.pure_bind, b, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i) rfl)
theorem read_fresh {β : Type} {n : ℕ} (P : Fin n → Prop) (κ : Fin n → Name) (inj : ∀ i j, P i → P j → κ i = κ j → i = j) (μ : Fin n → PMF β)
    (f : Fin n → Ker R → β) (hμ : ∀ i, P i → (unif (Ker R)).map (f i) = μ i) (T : Cells R) (h : ∀ i, P i → T (.cover (κ i)) = none) :
    Coupled (fun r y => (∀ i, P i → y i = f i (r.1 i) ∧ r.2 (.cover (κ i)) = some (r.1 i)) ∧ ∀ c, (∀ i, P i → c ≠ .cover (κ i)) → r.2 c = T c) 1 0
      (law (readSome P κ) T) (each n μ) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [law, readSome, each, lawWith_seq]
    refine coupled_seq (Rel := fun (r : Ker R × Cells R) y => (P 0 → y = f 0 r.1 ∧ r.2 (.cover (κ 0)) = some r.1) ∧
      ∀ c, (P 0 → c ≠ .cover (κ 0)) → r.2 c = T c) ?_ ?_
    · split_ifs with c
      · rw [cell, lawWith_call, ro_none _ (h 0 c), ← hμ 0 c]
        exact coupled_maps _ fun v _ => ⟨fun _ => ⟨rfl, by simp⟩, fun y hy => update_of_ne (hy c) _ _⟩
      · exact MoulinCores.coupled_right (g := PMF.pure) _ (fun _ _ => Coupled.pure ⟨fun x => (c x).elim, fun _ _ => rfl⟩) |>.trans (.of_eq (PMF.bind_pure _))
          |>.mono (fun _ _ ⟨_, a, b⟩ => b ▸ a) (by simp) (by simp)
    · rintro ⟨v, U⟩ y ⟨a, b⟩
      have k := ih (fun i => P i.succ) (fun i => κ i.succ) (fun i j x y e => Fin.succ_injective _ (inj _ _ x y e)) (fun i => μ i.succ) (fun i => f i.succ)
        (fun i => hμ i.succ) U fun i hi => (b _ fun c e => Fin.succ_ne_zero i (inj _ _ hi c (Cell.cover.inj e))).trans (h _ hi)
      refine coupled_seq k fun r w e => Coupled.pure ⟨fun i => ?_, fun c hc => (e.2 c fun i => hc i.succ).trans (b c (hc 0))⟩
      refine Fin.cases (fun c => ⟨(a c).1, ?_⟩) (fun i => e.1 i) i
      exact (e.2 _ fun i hi x => Fin.succ_ne_zero i (inj _ _ hi c (Cell.cover.inj x).symm)).trans (a c).2
theorem map_given {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (inj : Injective f) {test : β → Prop}
    (h : ∀ y, test y ↔ ∃ x, f x = y) : (unif α).map f = given (unif β) test := by
  have c : Fintype.card {y | test y} = Fintype.card α :=
    (Fintype.card_congr (Equiv.ofBijective (fun x => (⟨f x, (h _).2 ⟨x, rfl⟩⟩ : {y | test y}))
      ⟨fun _ _ e => inj (congrArg Subtype.val e), fun y => let ⟨x, e⟩ := (h _).1 y.2; ⟨x, Subtype.ext e⟩⟩)).symm
  have m : (unif β).toOuterMeasure {y | test y} = Fintype.card α / Fintype.card β := by rw [PMF.toOuterMeasure_uniformOfFintype_apply, c]
  have a0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have b0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  ext y
  rw [given_apply (by rw [m]; simp), m, PMF.map_apply]
  by_cases t : test y
  · obtain ⟨x, rfl⟩ := (h y).1 t
    rw [tsum_eq_single x fun x' ne => if_neg fun e => ne (inj e).symm, if_pos rfl, if_pos t, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      ENNReal.inv_div (.inl (by simp)) (.inl b0), div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel b0 (by simp), one_mul]
  · rw [if_neg t, zero_mul]
    exact ENNReal.tsum_eq_zero.2 fun x => if_neg fun e => t ((h y).2 ⟨x, e.symm⟩)
/-- A cover plus a value is uniform among the values with its trace. -/
theorem trace_law (hN : R.long.N = 2 ^ 64) (u : R.long.P) : (unif (Ker R)).map (fun z => z.1 + u) =
    given (unif R.long.P) fun y => ((R.long.tr y).val : Long) = ((R.long.tr u).val : Long) := by
  refine map_given (fun a b e => Subtype.ext (add_right_cancel e)) fun y => ⟨fun e => ⟨⟨y - u, ?_⟩, sub_add_cancel _ _⟩, ?_⟩
  · have lt (a : ZMod R.long.N) : a.val < 2 ^ 64 := hN ▸ ZMod.val_lt a
    have := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (lt _), ZMod.val_cast_of_lt (lt _)] at this
    rw [LinearMap.mem_ker, map_sub, ZMod.val_injective _ this, sub_self]
  · rintro ⟨z, rfl⟩
    rw [map_add, z.2, zero_add]

end LargeTables.Wire.Thin
