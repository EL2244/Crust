import Ml87.Nilas.Proof.UFrame
import Ml87.Nilas.Proof.BoxKeys
-- A copy of `Nilas.Proof.UParts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Parts of the chance of the verdict, by an event of the last desk -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (U : ℕ) (W : Widths)

def endIf (E : Desk P I U → Prop) (n s : ℕ) (o : Output I) (e : Desk P I U × Signers P) : Prog (All P I) (All.Ans P I) Bool :=
  (fun r => decide (r.1.1 ∧ E e.1)) <$> below P I U W s (last P I n o e.1) e.2
/-- The chance that the verdict and `E` hold. -/
def part (n : ℕ) (grp : Option (ℕ × ℕ)) (pick start s : ℕ) (E : Desk P I U → Prop) (𝒜 : Adversary P I) : ℝ :=
  (Game.on (laws (Local.law P I) fun _ => unif Out) (startAt P I U W n grp s) (stepAt P I U W ∅ pick start s)
    (endIf U W E n s)).chance 𝒜
/-- The run that ends with the verdict and the last desk. -/
def whole (n : ℕ) (grp : Option (ℕ × ℕ)) (pick start s : ℕ) (𝒜 : Adversary P I) :
    Prog (All P I) (All.Ans P I) (Prop × Desk P I U) :=
  play (startAt P I U W n grp s) (stepAt P I U W ∅ pick start s)
    (fun o e => (fun r => (r.1.1, e.1)) <$> below P I U W s (last P I n o e.1) e.2) 𝒜
abbrev outcome (n : ℕ) (grp : Option (ℕ × ℕ)) (pick start s : ℕ) (𝒜 : Adversary P I) : PMF (Prop × Desk P I U) :=
  (Env.random (laws (Local.law P I) fun _ => unif Out)).law (whole U W n grp pick start s 𝒜)
theorem part_eq (n grp pick start s) (E : Desk P I U → Prop) (𝒜 : Adversary P I) : part U W n grp pick start s E 𝒜 =
    (mean (outcome U W n grp pick start s 𝒜) fun x => ind (x.1 ∧ E x.2)).toReal := by
  have e : play (startAt P I U W n grp s) (stepAt P I U W ∅ pick start s) (endIf U W E n s) 𝒜 =
      (fun x => decide (x.1 ∧ E x.2)) <$> whole U W n grp pick start s 𝒜 := by
    simp only [whole, play, endIf, _root_.map_bind, Functor.map_map]
  rw [part, chance_on, e, ← Env.law_random, Env.law_map, ← mean_ind_eq, mean_map]
  simp
theorem worth_part (n grp pick start s) (𝒜 : Adversary P I) :
    worth P I U W n ∅ grp pick start s 𝒜 = part U W n grp pick start s (fun _ => True) 𝒜 := by
  rw [worth_on, part]
  congr 2
  funext o e
  simp only [endAt, endIf, and_true]
theorem worth_split (n grp pick start s) (E : Desk P I U → Prop) (𝒜 : Adversary P I) :
    worth P I U W n ∅ grp pick start s 𝒜 = part U W n grp pick start s E 𝒜 + part U W n grp pick start s (¬ E ·) 𝒜 := by
  rw [worth_part, part_eq, part_eq, part_eq, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  congr 2
  funext x
  by_cases a : x.1 <;> by_cases b : E x.2 <;> simp [ind, a, b]
variable {U}
theorem leaves_last (n) (o : Output I) (d : Desk P I U) :
    Leaves (fun r => r.1 → (∃ g ∈ groups n, d.grp = some g) ∧ d.flag ≠ .lost) (last P I n o d) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure fun h => ⟨h.1, fun e => by
    rcases h.2 with c | ⟨c, -⟩ <;> rw [e] at c <;> cases c⟩
variable (U)
/-- The chance of the verdict is the sum of its parts by the group. -/
theorem worth_groups (n grp pick start s) (𝒜 : Adversary P I) : worth P I U W n ∅ grp pick start s 𝒜 =
    ∑ g ∈ groups n, part U W n grp pick start s (·.grp = some g) 𝒜 := by
  simp only [worth_part, part_eq]
  rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _, ← mean_sum]
  have l : Leaves (fun x => x.1 → ∃ g ∈ groups n, x.2.grp = some g) (whole U W n grp pick start s 𝒜) :=
    leaves_seq _ fun _ => leaves_seq _ fun r => Leaves.map _ ((leaves_out (leaves_last n r.1 r.2.1) _ _).mono fun _ h e => (h e).1)
  refine congrArg _ (le_antisymm (avg_le_avg fun x hx => ?_) (avg_le_avg fun x hx => ?_))
  · by_cases a : x.1
    · obtain ⟨g, hg, e⟩ := env_law_leaves l _ x hx a
      exact le_trans (by simp [ind, a, e]) (Finset.single_le_sum (f := fun g => ind (x.1 ∧ x.2.grp = some g)) (fun _ _ => zero_le) hg)
    · simp [ind, a]
  · by_cases a : x.1
    · obtain ⟨g, hg, e⟩ := env_law_leaves l _ x hx a
      rw [Finset.sum_eq_single g (fun g' _ ne => by simp [ind, e, ne.symm]) fun c => (c hg).elim]
      simp [ind, a, e]
    · simp [ind, a]
theorem part_nonneg (n grp pick start s) (E : Desk P I U → Prop) (𝒜 : Adversary P I) : 0 ≤ part U W n grp pick start s E 𝒜 := by
  rw [part_eq]; exact ENNReal.toReal_nonneg

/-! ## Steps at a fixed table -/
variable {U W} {γ : (z : All P I) → All.Ans P I z} {s : ℕ} {α : Type}
theorem ran_leaves {X : α → Prop} {p : Low P I α} (h : Leaves X p) (t) : ∀ y ∈ (ran U W γ s p t).support, X y.1 :=
  leaves_fixed γ (leaves_out h _ t)
theorem avg_step (J pick start) (x : Move P I) (e : Desk P I U × Signers P) (F : x.Reply × Desk P I U × Signers P → ℝ≥0∞) :
    avg (fixed γ (stepAt P I U W J pick start s x e)) F =
      avg (ran U W γ s (host P I J pick start x e.1) e.2) fun r => F (r.1.1, r.1.2, r.2) := by
  rw [stepAt, fixed_map, avg_map]; rfl
theorem step_leaves {J pick start} {x : Move P I} {e : Desk P I U × Signers P} {X : x.Reply × Desk P I U → Prop}
    (h : Leaves X (host P I J pick start x e.1)) : ∀ r ∈ (fixed γ (stepAt P I U W J pick start s x e)).support, X (r.1, r.2.1) := by
  intro r hr
  rw [stepAt, fixed_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ran_leaves h _ y hy
theorem endIf_true (E : Desk P I U → Prop) (n o) (e : Desk P I U × Signers P) : fixed γ (endIf U W E n s o e) true =
    avg (ran U W γ s (last P I n o e.1) e.2) fun r => ind (r.1.1 ∧ E e.1) := by
  rw [endIf, fixed_map, ← avg_true, avg_map]
  refine congrArg _ (funext fun r => ?_)
  by_cases h : r.1.1 ∧ E e.1 <;> simp [indB, ind, h]
theorem endIf_zero {E : Desk P I U → Prop} (n o) {e : Desk P I U × Signers P} (h : e.1.flag = .lost ∨ ¬ E e.1) :
    fixed γ (endIf U W E n s o e) true = 0 := by
  rw [endIf_true]
  refine le_antisymm ((avg_le_avg fun r hr => ?_).trans (avg_const _ 0).le) zero_le
  exact (ind_neg fun c => h.elim ((ran_leaves (leaves_last n o e.1) _ r hr c.1).2) fun k => k c.2).le
end Nilas.U
