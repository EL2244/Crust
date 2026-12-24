import Common.Tools.OracleTable
/-! # Private oracles, split in two tables

A program keeps private random oracles on three families of points. The third family is finite and uniform, so its values may be
drawn first, as one function. The other two form one table, drawn as it is read. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Function Common
open scoped ENNReal
variable {Z C D A B τ α : Type} {V : Z → Type} {RC : C → Type} {RD : D → Type}

/-- One value of a uniform function may be drawn anew. -/
theorem mean_update_unif [Fintype B] [Nonempty B] [Fintype (A → B)] (a : A) (f : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) f = mean (unif B) fun v => mean (unif (A → B)) fun G => f (update G a v) := by
  let e : Equiv.Perm (B × (A → B)) :=
    ⟨fun z => (z.2 a, update z.2 a z.1), fun z => (z.2 a, update z.2 a z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => f z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- The replies of the three families. -/
abbrev Three (RC : C → Type) (RD : D → Type) (A B : Type) : C ⊕ (D ⊕ A) → Type := Two RC (Two RD fun _ => B)
/-- The host `g`, a table for the first two families, and the function `G` for the third. -/
def split (ν : (x : C ⊕ D) → PMF (Two RC RD x)) (g : (z : Z) → τ → PMF (V z × τ)) (G : A → B) :
    (x : Z ⊕ (C ⊕ (D ⊕ A))) → Tab (Two RC RD) × τ → PMF (Two V (Three RC RD A B) x × (Tab (Two RC RD) × τ))
  | .inl z, u => (g z u.2).map fun r => (r.1, u.1, r.2)
  | .inr (.inl c), u => (ro ν (.inl c) u.1).map fun r => (r.1, r.2, u.2)
  | .inr (.inr (.inl d)), u => (ro ν (.inr d) u.1).map fun r => (r.1, r.2, u.2)
  | .inr (.inr (.inr a)), u => .pure (G a, u)
/-- The part of a table on the first two families. -/
def firstTwo (U : Tab (Three RC RD A B)) : Tab (Two RC RD) | .inl c => U (.inl c) | .inr d => U (.inr (.inl d))
/-- The function `G` under the part of a table on the third family. -/
def below (U : Tab (Three RC RD A B)) (G : A → B) : A → B := fun a => (U (.inr (.inr a))).getD (G a)

/-- A table with one entry set. -/
abbrev put (T : Tab V) (z : Z) (v : Option (V z)) : Tab V := update T z v

variable (U : Tab (Three RC RD A B))
theorem firstTwo_inl (c : C) (v : Option (RC c)) :
    firstTwo (put U (.inl c) v) = put (firstTwo U) (.inl c) v := by
  funext x
  rcases x with x | x
  · by_cases h : x = c
    · subst h; simp [firstTwo]
    · simp [firstTwo, h]
  · simp [firstTwo]
theorem firstTwo_inr (d : D) (v : Option (RD d)) :
    firstTwo (put U (.inr (.inl d)) v) = put (firstTwo U) (.inr d) v := by
  funext x
  rcases x with x | x
  · simp [firstTwo]
  · by_cases h : x = d
    · subst h; simp [firstTwo]
    · simp [firstTwo, h]
theorem firstTwo_third (a : A) (v : Option B) : firstTwo (put U (.inr (.inr a)) v) = firstTwo U := by
  funext x
  rcases x with x | x <;> simp [firstTwo]
theorem below_inl (c : C) (v : Option (RC c)) : below (put U (.inl c) v) = below U := by
  funext G a; simp [below]
theorem below_inr (d : D) (v : Option (RD d)) : below (put U (.inr (.inl d)) v) = below U := by
  funext G a; simp [below]
theorem below_third {a : A} (h : U (.inr (.inr a)) = none) (v : B) (G : A → B) :
    below (put U (.inr (.inr a)) (some v)) G = below U (update G a v) := by
  funext x
  by_cases e : x = a
  · subst e; simp [below, h]
  · simp [below, e]

variable [Fintype B] [Nonempty B] [Fintype (A → B)]
  {ν₃ : (x : C ⊕ (D ⊕ A)) → PMF (Three RC RD A B x)} {ν : (x : C ⊕ D) → PMF (Two RC RD x)}
theorem mean_keeps (h₁ : ∀ c, ν₃ (.inl c) = ν (.inl c)) (h₂ : ∀ d, ν₃ (.inr (.inl d)) = ν (.inr d))
    (h₃ : ∀ a, ν₃ (.inr (.inr a)) = unif B) (g : (z : Z) → τ → PMF (V z × τ))
    (p : Prog (Z ⊕ (C ⊕ (D ⊕ A))) (Two V (Three RC RD A B)) α) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g (p.serve (keeps ν₃) U) t) (fun r => φ (r.1.1, r.2)) =
      mean (unif (A → B)) fun G => mean (lawWith (split ν g (below U G)) p (firstTwo U, t)) fun r => φ (r.1, r.2.2) := by
  induction p using Prog.induction_do generalizing U t with
  | hp a => simp only [serve_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq, lawWith_call, ih]
    rcases x with z | c | d | a
    · simp only [keeps, split, mean_lawWith_map, lawWith_call, mean_map]
      exact mean_comm _ _ _
    · rcases e : U (.inl c) with _ | v
      · simp only [keeps, split, e, ro_none ν (show firstTwo U (.inl c) = none from e), mean_lawWith_map, mean_lawWith_sample,
          mean_map, firstTwo_inl, below_inl, h₁]
        exact mean_comm _ _ _
      · simp only [keeps, split, e, ro_some ν (show firstTwo U (.inl c) = some v from e), mean_lawWith_pure, mean_map, mean_pure]
    · rcases e : U (.inr (.inl d)) with _ | v
      · simp only [keeps, split, e, ro_none ν (show firstTwo U (.inr d) = none from e), mean_lawWith_map, mean_lawWith_sample,
          mean_map, firstTwo_inr, below_inr, h₂]
        exact mean_comm _ _ _
      · simp only [keeps, split, e, ro_some ν (show firstTwo U (.inr d) = some v from e), mean_lawWith_pure, mean_map, mean_pure]
    · rcases e : U (.inr (.inr a)) with _ | v
      · rw [mean_update_unif a]
        simp only [keeps, split, e, mean_lawWith_map, mean_lawWith_sample, mean_pure, firstTwo_third, below_third U e, h₃]
        refine congrArg _ (funext fun v => congrArg _ (funext fun G => ?_))
        rw [show below U (update G a v) a = v by simp [below, e]]
      · simp only [keeps, split, e, mean_lawWith_pure, mean_pure]
        refine congrArg _ (funext fun G => ?_)
        rw [show below U G a = v by simp [below, e]]

/-- **Private oracles, split.** -/
theorem mean_aside (h₁ : ∀ c, ν₃ (.inl c) = ν (.inl c)) (h₂ : ∀ d, ν₃ (.inr (.inl d)) = ν (.inr d))
    (h₃ : ∀ a, ν₃ (.inr (.inr a)) = unif B) (g : (z : Z) → τ → PMF (V z × τ))
    (p : Prog (Z ⊕ (C ⊕ (D ⊕ A))) (Two V (Three RC RD A B)) α) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g (aside ν₃ p) t) φ =
      mean (unif (A → B)) fun G => mean (lawWith (split ν g G) p (fun _ => none, t)) fun r => φ (r.1, r.2.2) := by
  have e : firstTwo (fun _ => none : Tab (Three RC RD A B)) = fun _ => none := by funext x; cases x <;> rfl
  rw [aside, mean_lawWith_map, mean_keeps _ h₁ h₂ h₃, e]
  rfl

omit [Fintype B] [Nonempty B] [Fintype (A → B)] in
/-- The points of the first two families, among all points. -/
def inner : (x : C ⊕ D) → Prog (Z ⊕ (C ⊕ (D ⊕ A))) (Two V (Three RC RD A B)) (Two RC RD x)
  | .inl c => call (R := Two V (Three RC RD A B)) (.inr (.inl c))
  | .inr d => call (R := Two V (Three RC RD A B)) (.inr (.inr (.inl d)))
omit [Fintype B] [Nonempty B] [Fintype (A → B)] in
/-- A program on the first two families runs on their table alone. -/
theorem lawWith_inner (g : (z : Z) → τ → PMF (V z × τ)) (G : A → B) (q : Prog (C ⊕ D) (Two RC RD) α)
    (u : Tab (Two RC RD) × τ) :
    lawWith (split ν g G) (q.via inner) u = (lawWith (ro ν) q u.1).map fun r => (r.1, r.2, u.2) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun T => (T, u.2)) (fun x T => ?_) q u.1).symm
  rcases x with c | d
  · exact (lawWith_call (split ν g G) (.inr (.inl c)) (T, u.2)).symm
  · exact (lawWith_call (split ν g G) (.inr (.inr (.inl d))) (T, u.2)).symm
end Stateless.Steps.Ops
