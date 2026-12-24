import IncrementalProofs.TrueTables
/-! The root Batch with Gam as weights on B^m: tightness. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]

theorem sum_range_mul' {M : Type} [AddCommMonoid M] (f : ℕ → M) (P : ℕ) : ∀ a,
    ∑ s ∈ range (a * P), f s = ∑ d ∈ range a, ∑ s ∈ range P, f (s + d * P)
  | 0 => by simp
  | a+1 => by
      rw [Nat.succ_mul, sum_range_add, sum_range_mul' f P a, sum_range_succ]; simp only [add_comm]
theorem num_inj {m : ℕ} : Function.Injective (num (m := m)) := by
  have : Function.Bijective fun t : Fin m → Bool => (⟨num t, num_lt t⟩ : Fin (2 ^ m)) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun s => by
      obtain ⟨t, ht⟩ := num_surj m s s.2; exact ⟨t, Fin.ext ht⟩, by simp⟩
  exact fun a b h => this.1 (Fin.ext h)
theorem sum_num {M : Type} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ t : Fin m → Bool, f (num t) = ∑ s ∈ range (2 ^ m), f s :=
  sum_bij (fun t _ => num t) (fun t _ => mem_range.2 (num_lt t)) (fun _ _ _ _ h => num_inj h)
    (fun s hs => by obtain ⟨t, ht⟩ := num_surj m s (mem_range.1 hs); exact ⟨t, mem_univ _, ht⟩)
    fun _ _ => rfl

namespace Sys
variable {S : Sys K Cf Cq}
/-- weights w(s,y) on step s of the run from row y -/
def thOf (S : Sys K Cf Cq) : ∀ j n, (ℕ → S.R n → K) → Th K S.lam j n
  | 0, _, w => w 0
  | j+1, n, w => thOf S j (n+1) fun s p => w (s + S.num p.1 * S.L ^ j) p.2
/-- gsum is sum_t th(t) row_t -/
theorem gsum_thOf : ∀ j n w (c : S.R n → Cf), S.gsum j n (S.thOf j n w) c =
    ∑ y, ∑ s ∈ range (S.L ^ j), w s y • (S.F^[s] (c y), S.F^[s+1] (c y))
  | 0, n, w, c => by simp [gsum, thOf, ip]
  | j+1, n, w, c => by
      refine (gsum_thOf j (n+1) _ _).trans ?_
      refine (Fintype.sum_prod_type_right (fun p : Blk S.lam × S.R n => ∑ s ∈ range (S.L ^ j),
        w (s + S.num p.1 * S.L ^ j) p.2 • (S.F^[s] (S.F^[S.num p.1 * S.L ^ j] (c p.2)),
          S.F^[s+1] (S.F^[S.num p.1 * S.L ^ j] (c p.2))))).trans (sum_congr rfl fun y _ => ?_)
      rw [pow_succ', sum_range_mul', Finset.sum_range, ← S.num.sum_comp]
      refine sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
      simp only [← Function.iterate_add_apply, add_right_comm]

noncomputable def thB (S : Sys K Cf Cq) (j : ℕ) (w : (Fin (bits S.lam j) → Bool) → K) : Th K S.lam j 0 :=
  S.thOf j 0 fun s _ => Function.extend IncrementalProofs.num w 0 s
theorem gsum_thB (j : ℕ) (w) (c : Cf) : S.gsum j 0 (S.thB j w) (fun _ => c) =
    ∑ t, w t • (S.F^[IncrementalProofs.num t] c, S.F^[IncrementalProofs.num t + 1] c) := by
  rw [thB, gsum_thOf, L_pow]
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  rw [← sum_num]; simp only [num_inj.extend_apply]

noncomputable def rootT (S : Sys K Cf Cq) (j : ℕ)
    (Γ : Option (((Fin (bits S.lam j) → Bool) → K) × (Cf × Cf))) (x : Cf × Cf) : Frag Unit :=
  S.root j (Γ.map fun g => (S.thB j g.1, g.2)) x

theorem rootT_tight (H : S.Hyp) {j : ℕ} (hj : j ≤ S.l) (Γ) (x : Cf × Cf) :
    TightAt S.ε (S.rootT j Γ x) (x.2 = S.F^[S.L ^ j] x.1 ∧ ∀ g, Γ = some g →
      ∑ t, g.1 t • (S.F^[IncrementalProofs.num t] x.1, S.F^[IncrementalProofs.num t + 1] x.1) = g.2) (fun _ => True) := by
  unfold rootT
  convert root_tight H hj (Γ.map fun g => (S.thB j g.1, g.2)) x using 2
  cases Γ <;> simp [GamOk, gsum_thB]

#print axioms rootT_tight
end Sys
end IncrementalProofs
