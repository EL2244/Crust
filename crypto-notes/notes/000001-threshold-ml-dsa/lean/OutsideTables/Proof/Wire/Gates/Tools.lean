import MoulinTables.Proof.Wire.Locks.Rare.Core
import MoulinCores.Proof.Counts

/-! # Identical until bad under an invariant, and rare values among counted cells -/
noncomputable section
namespace OutsideTables.Wire.Gates
open Common Finset Function Classical
open MoulinCores (Costs costs_iff)
open scoped ENNReal

section Hosts
variable {Q α σ : Type} {A : Q → Type}
theorem until_bad {h h' : (x : Q) → σ → PMF (A x × σ)} {Inv Bad : σ → Prop}
    (agree : ∀ x s, Inv s → Coupled (fun r r' => r.2 = r'.2 ∧ Inv r'.2 ∧ (r.1 = r'.1 ∨ Bad r'.2)) 1 0 (h x s) (h' x s))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q A α) {s : σ} (hs : Inv s) {F : α → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) :
    mean (lawWith h p s) (fun r => F r.1) ≤ mean (lawWith h' p s) (fun r => F r.1) + mean (lawWith h' p s) fun r => ind (Bad r.2) := by
  rw [← mean_add]
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have := agree x s hs (fun r => mean (lawWith h (k r.1) r.2) fun r => F r.1)
      (fun r => mean (lawWith h' (k r.1) r.2) fun r => F r.1 + ind (Bad r.2)) (fun _ => mean_le_one _ fun _ => h1 _) ?_
    · simpa using this
    rintro ⟨a, t⟩ ⟨a', t'⟩ ⟨e, i, e' | b⟩
    · cases e; cases e'; exact ih a i
    · exact (mean_le_one _ fun _ => h1 _).trans
        (le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays _ b r hr)).symm.le.trans le_add_self)
/-- A potential that rises by at most `δ` for each unit of cost. -/
theorem mean_le_costs {h : (x : Q) → σ → PMF (A x × σ)} {Ψ : σ → ℝ≥0∞} {δ : ℝ≥0∞} {Inv : σ → Prop} {c : Q → ℕ}
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + c x * δ)
    {p : Prog Q A α} {m : ℕ} (hp : Costs c p m) {s : σ} (hs : Inv s) : mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + m * δ := by
  induction p generalizing s m with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + (m - c x : ℕ) * δ := mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s hs r hr)
      _ ≤ Ψ s + c x * δ + (m - c x : ℕ) * δ := by rw [mean_add_const]; gcongr; exact hh x s hs
      _ = Ψ s + m * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
end Hosts

variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o : Z → Bool)
variable {ν o} in
/-- Code that calls no counted cell leaves these cells as they are. -/
theorem uncounted {q : Prog Z V α} (h : Costs (fun z => (o z).toNat) q 0) {K : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q K).support) {z} (hz : o z) :
    r.2 z = K z := by
  induction q generalizing K with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) hr
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have n : z ≠ x := fun c => by have := h.1; rw [← c] at this; simp [hz] at this
    rw [ih y.1 (by simpa using h.2 y.1) hr, (mem_ro ν hy).1, update_of_ne n]
theorem mean_tsum {β ι : Type} (μ : PMF β) (g : ι → β → ℝ≥0∞) : mean μ (fun b => ∑' i, g i b) = ∑' i, mean μ (g i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
/-- A counted cell meets the cell `π z`, which is not counted, with a chance of at most `γ` in either order of draws. -/
theorem ro_partner (π : Z → Z) (hπ : ∀ z, o (π z) = false) (Hit : (z : Z) → V z → V (π z) → Prop) {γ : ℝ≥0∞}
    (h₁ : ∀ z w, mean (ν z) (fun v => ind (Hit z v w)) ≤ γ) (h₂ : ∀ z v, mean (ν (π z)) (fun w => ind (Hit z v w)) ≤ γ)
    (p : Prog Z V α) {n : ℕ} (hp : Costs (fun z => (o z).toNat) p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind (∃ z v w, o z ∧ r.2 z = some v ∧ r.2 (π z) = some w ∧ Hit z v w)) ≤ n * γ := by
  let risk (T : Tab V) (z : Z) : ℝ≥0∞ := if o z then (T z).elim 0 fun v => (T (π z)).elim γ fun w => ind (Hit z v w) else 0
  have step : ∀ x T, mean (ro ν x T) (fun r => ∑' z, risk r.2 z) ≤ ∑' z, risk T z + ((o x).toNat : ℕ) * γ := fun x T => by
    rcases h : T x with _ | w
    swap
    · rw [ro_some ν h, mean_pure]; exact le_self_add
    rw [ro_none ν h, mean_map, mean_tsum]
    refine (ENNReal.tsum_le_tsum (g := fun z => risk T z + if z = x then ((o x).toNat : ℕ) * γ else 0) fun z => ?_).trans_eq
      (by rw [ENNReal.tsum_add, tsum_ite_eq])
    by_cases hz : o z
    swap
    · simp [risk, hz]
    by_cases e : z = x
    · subst e
      have n : π z ≠ z := fun c => by have := hπ z; rw [c, hz] at this; cases this
      simp only [risk, hz, if_true, update_self, Option.elim_some, update_of_ne n, h, Option.elim_none, zero_add, Bool.toNat_true, Nat.cast_one,
        one_mul]
      rcases T (π z) with _ | w
      exacts [by simp, h₁ z w]
    · simp only [risk, hz, if_true, update_of_ne e, if_neg e, add_zero]
      rcases T z with _ | v
      · simp
      by_cases e' : π z = x
      · subst e'; simp only [update_self, Option.elim_some, h, Option.elim_none]; exact h₂ z v
      · simp [update_of_ne e']
  have := mean_le_costs (h := ro ν) (Ψ := fun T => ∑' z, risk T z) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x T _ => step x T) hp
    (s := fun _ => none) trivial
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans (by simp [risk]))
  by_cases c : ∃ z v w, o z ∧ r.2 z = some v ∧ r.2 (π z) = some w ∧ Hit z v w
  · obtain ⟨z, v, w, a, b, d, e⟩ := id c
    rw [ind_pos c]
    exact le_trans (by simp [risk, a, b, d, ind_pos e]) (ENNReal.le_tsum z)
  · rw [ind_neg c]; exact zero_le
/-- The birthday bound among the counted cells. -/
theorem ro_collide {Y : Type} (f : (z : Z) → V z → Y) (S : Z → Prop) (hS : ∀ z, S z → o z) {γ : ℝ≥0∞}
    (hγ : ∀ x y, S x → mean (ν x) (fun v => ind (f x v = y)) ≤ γ) (p : Prog Z V α) {n : ℕ} (hp : Costs (fun z => (o z).toNat) p n) :
    mean (lawWith (ro ν) p fun _ => none)
      (fun r => ind (∃ z z' v v', S z ∧ S z' ∧ z ≠ z' ∧ r.2 z = some v ∧ r.2 z' = some v' ∧ f z v = f z' v')) ≤ n * (n * γ) := by
  let Coll := fun T : Tab V => ∃ z z' v v', S z ∧ S z' ∧ z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ f z v = f z' v'
  have := mean_lawWith_le_calls (h := ro ν) (Ψ := fun T => ind (Coll T)) (δ := n * γ)
    (Inv := fun m (T : Tab V) => ∃ s : Finset Z, #s + m ≤ n ∧ ∀ z, o z → T z ≠ none → z ∈ s) (c := o) (o := o) ?_ ?_ (costs_iff.1 hp) (costs_iff.1 hp)
    (s := fun _ => none) ⟨∅, by simp, fun _ _ h => (h rfl).elim⟩
  · simpa [Coll] using this
  · rintro x T m l ⟨s, hs, i⟩ r hr
    rw [(mem_ro ν hr).1]
    by_cases hx : o x
    · refine ⟨insert x s, ?_, fun z hz h => ?_⟩
      · have := card_insert_le x s; simp only [hx, Bool.toNat_true] at l ⊢; omega
      · by_cases e : z = x
        · exact e ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (i z hz (by rwa [update_of_ne e] at h))
    · refine ⟨s, by omega, fun z hz h => i z hz ?_⟩
      rwa [update_of_ne fun e : z = x => hx (e ▸ hz)] at h
  rintro x T m l ⟨s, hs, i⟩
  rcases h : T x with _ | w
  swap
  · rw [ro_some ν h, mean_pure]; exact le_self_add
  rw [ro_none ν h, mean_map]
  calc mean (ν x) (fun v => ind (Coll (update T x (some v))))
      ≤ mean (ν x) (fun v => ind (Coll T) + ind (∃ z ∈ s, S x ∧ ∃ u, T z = some u ∧ f x v = f z u)) := mean_mono _ fun v _ => by
        by_cases hB : ∃ z ∈ s, S x ∧ ∃ u, T z = some u ∧ f x v = f z u
        · rw [ind_pos hB]; exact (ind_le_one _).trans le_add_self
        refine (ind_mono (fun ⟨z, z', u, u', a, a', ne, e1, e2, e3⟩ => ?_)).trans le_self_add
        by_cases hz : z = x
        · subst hz
          rw [update_of_ne ne.symm] at e2; simp only [update_self, Option.some.injEq] at e1; subst e1
          exact absurd ⟨z', i z' (hS _ a') (by simp [e2]), a, u', e2, e3⟩ hB
        by_cases hz' : z' = x
        · subst hz'; rw [update_of_ne hz] at e1; simp only [update_self, Option.some.injEq] at e2; subst e2
          exact absurd ⟨z, i z (hS _ a) (by simp [e1]), a', u, e1, e3.symm⟩ hB
        · rw [update_of_ne hz] at e1; rw [update_of_ne hz'] at e2
          exact ⟨z, z', u, u', a, a', ne, e1, e2, e3⟩
    _ ≤ ind (Coll T) + ∑ z ∈ s, mean (ν x) (fun v => ind (S x ∧ ∃ u, T z = some u ∧ f x v = f z u)) := by
        rw [mean_add, mean_const]; gcongr
        exact (mean_mono _ fun v _ => ind_exists_mem_le _ _).trans (mean_sum ..).le
    _ ≤ ind (Coll T) + ∑ _z ∈ s, ((o x).toNat : ℕ) * γ := by
        gcongr with z hz
        by_cases a : S x
        · rcases e : T z with _ | u
          · simp
          · simp only [hS x a, Bool.toNat_true, Nat.cast_one, one_mul]
            exact (mean_mono _ fun v _ => ind_mono fun ⟨_, u', e1, e2⟩ => by cases e1; exact e2).trans (hγ x _ a)
        · simp [a]
    _ ≤ ind (Coll T) + ((o x).toNat : ℕ) * (n * γ) := by
        have : (#s : ℝ≥0∞) ≤ n := by exact_mod_cast (by omega : #s ≤ n)
        rw [sum_const, nsmul_eq_mul, mul_left_comm]; gcongr

end OutsideTables.Wire.Gates
