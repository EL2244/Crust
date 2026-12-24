import Refine.GyreHelpedBatch.Statement.Check
/-! # The definitions of the check's statement are the model's -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

/-- The value of the model's show is a coordinate of the product sum, less the mask. -/
theorem copy_show (ab : List (Ext Fq × Ext Fq)) (l : Fq) (k : Fin 16) :
    (prodShow ab l k).value = (ab.map fun p => p.1.mul p.2).sum k - l := by
  have one (p : Ext Fq × Ext Fq) : (((List.finRange 16).map fun i => ((if i ≤ k then 1 else 5 : Fq) • p.1 i, p.2 (k - i))).map
      fun q => q.1 * q.2).sum = p.1.mul p.2 k := by
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    simp [Ext.mul, Ext.act]
  unfold prodShow Show.value
  rw [sub_eq_add_neg]
  congr 1
  induction ab with
  | nil => simp
  | cons p t ih => rw [List.flatMap_cons, List.map_append, List.sum_append, one, ih]; simp

/-- The model's fold, written with the definitions of the tie. -/
theorem copy_fold {α : Type} (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (τ' : ℕ → Fq) (f K lo : ℕ) (a b : Ext Fq) (i len : ℕ)
    (u v : ℕ → Ext Fq) (z : Ext Fq) (k : ℕ → Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan g.κ Fq α) (hlo : lo ≤ 1) (hK : 1 ≤ K) :
    GyreHelped.Engine.fold g pub τ' f K lo a b i len u v z k =
      .show ((shownNodes K lo).flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
          prodShow ((List.range (entries K lo len)).map fun p =>
            (atNode K lo len u a (.of (c : Fq)) p, atNode K lo len v b (.of (c : Fq)) p))
            (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk)) kk)
        fun o => .echo <| coinPlan g τ' (i + 16 * (shownNodes K lo).length) (.coin (f + 1)) fun r =>
          if IsNode lo (2 * K + 1 - 2 * lo) r then .stop else
            k (i + 16 * (shownNodes K lo).length + coinShares g.κ) r (atNode K lo len u a r) (atNode K lo len v b r)
              (claimAt K lo ((List.range (2 * K - 2 * lo)).map fun t => fun kk : Fin 16 =>
                kept pub (τ' (i + 16 * t + kk)) (o.getD (16 * t + kk) 0)) z r) := by
  have key (o : List (Fin g.κ → Fq)) (r : Ext Fq) : claimAt K lo ((List.range (2 * K - 2 * lo)).map fun t => fun kk : Fin 16 =>
        kept pub (τ' (i + 16 * t + kk)) (o.getD (16 * t + kk) 0)) z r =
      interp lo (2 * K + 1 - 2 * lo) (fun c => if c = K then z - ∑ c' ∈ Ico 1 K, (fun kk : Fin 16 =>
        kept pub (τ' (i + 16 * (if c' < K then c' - lo else c' - lo - 1) + kk)) (o.getD (16 * (if c' < K then c' - lo else c' - lo - 1) + kk) 0))
        else fun kk : Fin 16 =>
        kept pub (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk)) (o.getD (16 * (if c < K then c - lo else c - lo - 1) + kk) 0)) r := by
    have get (c : ℕ) (h1 : lo ≤ c) (h2 : c < lo + (2 * K + 1 - 2 * lo)) (h3 : c ≠ K) :
        ((List.range (2 * K - 2 * lo)).map fun t => fun kk : Fin 16 => kept pub (τ' (i + 16 * t + kk)) (o.getD (16 * t + kk) 0)).getD
          (if c < K then c - lo else c - lo - 1) 0 = fun kk : Fin 16 =>
          kept pub (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk)) (o.getD (16 * (if c < K then c - lo else c - lo - 1) + kk) 0) := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; split <;> omega)]
      simp only [List.getElem_map, List.getElem_range]
    unfold claimAt interp
    refine Finset.sum_congr rfl fun c hc => congrArg _ ?_
    have hc := Finset.mem_Ico.1 hc
    beta_reduce
    by_cases h : c = K
    · rw [if_pos h, if_pos h]
      refine congrArg (z - ·) (Finset.sum_congr rfl fun c' hc' => ?_)
      have hc' := Finset.mem_Ico.1 hc'
      exact get c' (by omega) (by omega) (by omega)
    · rw [if_neg h, if_neg h]
      exact get c hc.1 hc.2 h
  simp only [key]
  simp only [GyreHelped.Engine.fold, shownNodes, entries]
  unfold atNode; rfl

/-- The crate logs a kept show without its mask m and with the point m + pub o. Its first claim is the model's. -/
theorem copy_first {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) (log : List ((Show Fq × (Fin κ → Fq)) × Fq)) (γ : Ext Fq) :
    let l : List (Show Fq × Fq) := log.map fun x => (⟨x.1.1.pairs, x.1.1.lin + x.2⟩, kept pub x.2 x.1.2)
    let mdl := log.map (·.1)
    lefts l γ = (mdl.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten ∧
    rights l = (mdl.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten ∧
    total l γ = (mdl.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lefts; congr 1; apply List.ext_getElem <;> simp
  · unfold rights; congr 1; apply List.ext_getElem <;> simp
  · unfold total; congr 1; apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_mapIdx, List.getElem_map, kept]
      congr 1; ring

theorem copies_hold : Copies := ⟨copy_show, fun g pub τ' f K lo a b i len u v z k => copy_fold g pub τ' f K lo a b i len u v z k, copy_first⟩
end Refine.GyreHelpedBatch
