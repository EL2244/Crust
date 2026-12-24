import QuorumLock.Proof.Hiding.BadEvents
/-! # Rows and values as linear functionals -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

def xh (P : Params) : P.Honest → P.F := fun i => P.x i.1

def rowsOf (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg) (φ : P.Slot → P.Free) :
    P.Slot → P.Honest → Fin P.E → P.F :=
  fun s => shownRow (xh P) (votes s) (fun g => H (s, g)) (φ s)

theorem Z_ne (P : Params) (j : P.Party) (hj : j ∉ P.Corrupt) : P.Z (P.x j) ≠ 0 := by
  unfold Params.Z
  rw [Finset.prod_ne_zero_iff]
  intro c hc e
  exact hj (P.x_inj (sub_eq_zero.1 e) ▸ hc)

theorem Z0_ne (P : Params) : P.Z 0 ≠ 0 := by
  unfold Params.Z
  rw [Finset.prod_ne_zero_iff]
  intro c _ e
  exact P.x_ne c (by simpa using e)

theorem combined_eq (ψ : P.Known) (φ : P.Free) (h : Fin P.K → P.F) (a b : P.F) :
    P.combined ψ φ h a b = (∑ k, mult h k * ψ k a b) + P.Z a * P.Z b * value (tensor (mult h) a) (powers P.E b) φ := by
  unfold Params.combined Params.Phi value tensor powers
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

def ptK (P : Params) : P.Kind → P.F
  | .inl j => P.x j
  | .inr _ => 0

theorem val_eq (ψ : P.Known) (φ : P.Free) (h : Fin P.K → P.F) (i : P.Party) (k : P.Kind) :
    P.val ψ φ h i k = (∑ k', mult h k' * ψ k' (ptK P k) (P.x i)) +
      P.Z (ptK P k) * P.Z (P.x i) *
        value (behind (P := P) h k) (powers P.E (P.x i)) φ := by
  rcases k with j | _ | _ <;> simp only [Params.val, behind, ptK] <;> exact combined_eq ψ φ h _ _

def bz (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg) (s : P.Slot) (i : P.Honest) :
    Fin (P.K + 1) → Fin P.D → P.F :=
  match votes s i with
  | some g => rowAt (fun g => H (s, g)) g (xh P i)
  | none => 0

def rowL (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg) (p : P.Slot × P.Honest × Fin P.E) :
    Module.Dual P.F (P.Slot → P.Free) :=
  (valueMap (bz H votes p.1 p.2.1) (eT P.E p.2.2)).comp (LinearMap.proj p.1)

theorem rowL_apply (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg)
    (p : P.Slot × P.Honest × Fin P.E) (φ : P.Slot → P.Free) : rowL H votes p φ = rowsOf H votes φ p.1 p.2.1 p.2.2 := by
  simp only [rowL, LinearMap.comp_apply, LinearMap.proj_apply, valueMap_apply, value_eT, rowsOf, shownRow, bz]
  cases votes p.1 p.2.1 <;> simp [rowAt]

theorem det_bz (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg) (s : P.Slot)
    (a : Fin (P.K + 1) → Fin P.D → P.F) (h : a ∈ Submodule.span P.F (Set.range (bz H votes s))) :
    InSpan (xh P) (votes s) (fun g => H (s, g)) a := by
  unfold InSpan
  refine Submodule.span_le.2 (fun v hv => ?_) h
  obtain ⟨i, rfl⟩ := hv
  unfold bz
  cases e : votes s i with
  | none => exact Submodule.zero_mem _
  | some g => exact Submodule.subset_span ⟨i, g, e, rfl⟩

open Classical in
theorem undetF (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Slot → P.Honest → Option P.Msg) (s0 : P.Slot)
    (a : Fin (P.K + 1) → Fin P.D → P.F) (ha : ¬ InSpan (xh P) (votes s0) (fun g => H (s0, g)) a) (w : Fin P.E → P.F)
    (hw : w ≠ 0) (r : P.Slot → P.Honest → Fin P.E → P.F) (y : P.F) :
    (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r ∧ value a w (φ s0) = y).card * Fintype.card P.F =
      (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r).card := by
  set k : Module.Dual P.F (P.Slot → P.Free) := (valueMap a w).comp (LinearMap.proj s0)
  have hk : k ∉ Submodule.span P.F (Set.range (rowL H votes)) := by
    intro hmem
    obtain ⟨C, hC⟩ := (Submodule.mem_span_range_iff_exists_fun P.F).1 hmem
    apply tensor_not_mem (bz H votes s0) a (fun h => ha (det_bz H votes s0 a h)) w hw
    refine (Submodule.mem_span_range_iff_exists_fun P.F).2 ⟨fun p => C (s0, p.1, p.2), ?_⟩
    refine LinearMap.ext fun ψ => ?_
    have e := LinearMap.congr_fun hC (Pi.single s0 ψ)
    simp only [k, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at e
    rw [← e, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s0]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
      simp [rowL]
    · intro s _ hs
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [rowL, Pi.single_eq_of_ne hs]
    · simp
  have h1 := fiber_card (rowL H votes) k hk (fun p => r p.1 p.2.1 p.2.2) y
  have hr : ∀ φ : P.Slot → P.Free, rowsOf H votes φ = r ↔ ∀ p, rowL H votes p φ = r p.1 p.2.1 p.2.2 := by
    intro φ
    simp only [rowL_apply]
    exact ⟨fun h p => by rw [h], fun h => funext fun s => funext fun i => funext fun τ => h (s, i, τ)⟩
  have e1 : (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r ∧ value a w (φ s0) = y) =
      univ.filter fun φ => (∀ p, rowL H votes p φ = r p.1 p.2.1 p.2.2) ∧ k φ = y := by
    ext φ; simp [hr, k, valueMap_apply]
  have e2 : (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r) =
      univ.filter fun φ => ∀ p, rowL H votes p φ = r p.1 p.2.1 p.2.2 := by
    ext φ; simp [hr]
  rw [e1, e2]
  convert h1

end QuorumLock
