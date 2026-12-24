import AllLive.Proof.Box.Key
/-! # The start of the loop, split into the hidden pieces and the others -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {α β γ : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem pmf_bind_eq (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_map_eq (p : PMF α) (f : α → β) : f <$> p = p.map f := (PMF.bind_pure_comp f p).symm ▸ rfl
theorem avg_pure' (a : α) (F : α → ℝ≥0∞) : avg (PMF.pure a) F = F a := avg_pure a F
/-- The first state from the pieces of a start with the hidden ones summed. -/
theorem begin_eq (hS : Disjoint S C) (a : Rho × Mat) (x : r.Party → Pair) :
    ((⟨a, x, false⟩ : Start r).shown C, (⟨a, x, false⟩ : Start r).inner C S) =
      Inner.begin C a (image a.2 (∑ i ∈ S, x i)) fun i => if i ∈ S then 0 else x i := by
  have split : ∑ i, x i = ∑ i ∈ S, x i + ∑ i, (if i ∈ S then 0 else x i) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    simp [Finset.filter_mem_eq_inter]
  have rest : ∑ i ∈ Cᶜ, (if i ∈ S then 0 else x i) = ∑ i ∈ Cᶜ \ S, x i := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sdiff_eq_filter]
  have shown : (fun i => if i ∈ C then x i else 0) = fun i => if i ∈ C then (if i ∈ S then 0 else x i) else 0 := by
    funext i; by_cases hc : i ∈ C
    · have : i ∉ S := fun h => Finset.disjoint_left.1 hS h hc; simp [hc, this]
    · simp [hc]
  simp only [Start.shown, Start.inner, Start.t, Inner.begin, ← Common.image_add, ← split, rest, shown]
theorem avg_each_getD (p : r.Party → PMF (Option Pair)) (H : (r.Party → Pair) → ℝ≥0∞) :
    avg (each r.N p) (fun v => H fun i => (v i).getD 0) = avg (each r.N fun i => (p i).map (·.getD 0)) H := by
  rw [Ladder.each_map r.N p fun _ v => v.getD 0, avg_map']
theorem hidden_sum (K : Pair → ℝ≥0∞) :
    avg (each r.N fun i => if i ∈ S then r.pieceLaw i else PMF.pure 0) (fun x => K (∑ i ∈ S, x i)) =
      avg ((each r.N fun i => r.pieceLaw i).map fun x => ∑ i ∈ S, x i) K := by
  symm
  rw [avg_map']
  calc avg (each r.N fun i => r.pieceLaw i) (fun x => K (∑ i ∈ S, x i))
      = avg ((each r.N fun i => r.pieceLaw i).map fun x => (keepOn S 0 x, keepOn Sᶜ 0 x)) fun uv => K (∑ i ∈ S, uv.1 i) := by
        rw [avg_map']; exact congrArg _ (funext fun x => congrArg K (Finset.sum_congr rfl fun i hi => by simp [keepOn, hi]))
    _ = _ := by
        rw [each_split, avg_bind']
        exact congrArg _ (funext fun u => by rw [avg_map']; exact avg_const _ (K (∑ i ∈ S, u i)))
theorem free_split (hS : Disjoint S C) (F : Inner.Shown r × Inner.State r → ℝ≥0∞) :
    avg (startFree S) (fun k => F (k.shown C, k.inner C S)) =
      avg (unif (Rho × Mat)) fun a => avg ((each r.N fun i => r.pieceLaw i).map fun x => ∑ i ∈ S, x i) fun u =>
        avg (r.othersLaw S) fun x => F (Inner.begin C a (image a.2 u) x) := by
  let f (i : r.Party) : PMF (Option Pair) := if i ∈ S then some <$> r.pieceLaw i else r.dealtLaw i 32
  have hS' : (fun i => if i ∈ S then f i else PMF.pure none) = fun i => if i ∈ S then (r.pieceLaw i).map some else PMF.pure none :=
    funext fun i => by by_cases h : i ∈ S <;> simp [f, h, pmf_map_eq]
  have hC : (fun i => if i ∈ S then PMF.pure none else f i) = fun i => if i ∈ S then PMF.pure none else r.dealtLaw i 32 :=
    funext fun i => by by_cases h : i ∈ S <;> simp [f, h]
  have others : r.othersLaw S = each r.N fun i => (if i ∈ S then PMF.pure none else r.dealtLaw i 32).map (·.getD 0) := by
    unfold Row.othersLaw; congr 1; funext i; by_cases h : i ∈ S <;> simp only [h, if_true, if_false, PMF.pure_map] <;> rfl
  have hidden : (each r.N fun i => (if i ∈ S then (r.pieceLaw i).map some else PMF.pure none).map (·.getD 0)) =
      each r.N fun i => if i ∈ S then r.pieceLaw i else PMF.pure 0 := by
    congr 1; funext i; by_cases h : i ∈ S <;> simp [h, PMF.map_comp, PMF.pure_map, PMF.map_id]
  unfold startFree
  rw [pmf_bind_eq, avg_bind']
  refine congrArg _ (funext fun a => ?_)
  rw [pmf_bind_eq, avg_bind']
  change avg (each r.N f) (fun x => avg (PMF.pure _) _) = _
  simp only [avg_pure', begin_eq C S hS]
  calc avg (each r.N f) (fun x => F (Inner.begin C a (image a.2 (∑ i ∈ S, (x i).getD 0)) fun i =>
          if i ∈ S then 0 else (x i).getD 0))
      = avg ((each r.N f).map fun x => (keepOn S none x, keepOn Sᶜ none x)) fun uv =>
          F (Inner.begin C a (image a.2 (∑ i ∈ S, (uv.1 i).getD 0)) fun i => (uv.2 i).getD 0) := by
        rw [avg_map']
        refine congrArg _ (funext fun x => ?_)
        congr 3
        · exact Finset.sum_congr rfl fun i hi => by simp [keepOn, hi]
        · funext i; by_cases h : i ∈ S <;> simp [keepOn, h]
    _ = avg (each r.N fun i => if i ∈ S then (r.pieceLaw i).map some else PMF.pure none) fun u =>
          avg (r.othersLaw S) fun x => F (Inner.begin C a (image a.2 (∑ i ∈ S, (u i).getD 0)) x) := by
        rw [each_split, avg_bind', hS', hC]
        refine congrArg _ (funext fun u => ?_)
        rw [avg_map', others]
        exact avg_each_getD _ fun x => F (Inner.begin C a (image a.2 (∑ i ∈ S, (u i).getD 0)) x)
    _ = _ := by
        rw [avg_each_getD (r := r) _ fun y => avg (r.othersLaw S) fun x => F (Inner.begin C a (image a.2 (∑ i ∈ S, y i)) x),
          hidden]
        exact hidden_sum S fun u => avg (r.othersLaw S) fun x => F (Inner.begin C a (image a.2 u) x)
end AllLive.Proof.Steps
