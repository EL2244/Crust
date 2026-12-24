import GyreHelped.Engine.Proof.Key.Natural
import GyreHelped.Engine.Proof.Key.Products
import Gyre.Circuit.Proof.Run
/-! # The rest of key generation commutes with linear maps; counts and reads of the circuits -/
set_option linter.unusedSectionVars false
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField)
open scoped BigOperators

variable {S S' α β : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']

/-! ## The rest -/

theorem combine_map (f : S →ₗ[Fq] S') (mask : Ext S) (R : ℕ → S) (n : ℕ) (δ : Ext Fq) :
    combine (fun k => f (mask k)) (fun u => f (R u)) n δ = fun k => f (combine mask R n δ k) := by
  funext k
  simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.scale, map_add, map_sum, map_smul]

theorem flat_map {N ℓ d : ℕ} (f : S →ₗ[Fq] S') (x : Fin N → Fin ℓ → Fin d → S) (u : ℕ) :
    flat (fun i a c => f (x i a c)) u = f (flat x u) := by
  unfold flat; split_ifs
  · rfl
  · exact (map_zero f).symm

theorem shareComb_map {N M ℓ d : ℕ} (f : S →ₗ[Fq] S') (F : Forms S N M ℓ d) (δ : Ext Fq) :
    (F.map f).shareComb δ = fun k => f (F.shareComb δ k) := by
  have hb : (∑ a, (F.map f).blind a) = fun k => f ((∑ a, F.blind a) k) := by
    funext k; simp only [Forms.map, Finset.sum_apply, map_sum]
  have hr : flat (F.map f).key = fun u => f (flat F.key u) := funext fun u => flat_map f F.key u
  rw [Forms.shareComb, Forms.shareComb, hb, hr, combine_map]

theorem levelComb_map {N M ℓ d : ℕ} (f : S →ₗ[Fq] S') (F : Forms S N M ℓ d) (l : ℕ) (δ : Ext Fq) :
    (F.map f).levelComb l δ = fun k => f (F.levelComb l δ k) := by
  have hb : (∑ a, (F.map f).blindAt l a) = fun k => f ((∑ a, F.blindAt l a) k) := by
    funext k; simp only [Forms.map, Finset.sum_apply, map_sum]
  have hr : flat ((F.map f).keyAt l) = fun u => f (flat (F.keyAt l) u) := funext fun u => flat_map f (F.keyAt l) u
  rw [Forms.levelComb, Forms.levelComb, hb, hr, combine_map]

theorem ofFn_pairs {n : ℕ} (f : S → S') (v : Fin n → S) (h : ℕ) :
    ((List.ofFn v).map (·, h)).map (Prod.map f id) = (List.ofFn fun i => f (v i)).map (·, h) := by
  rw [List.map_map, List.map_ofFn, List.map_ofFn]; rfl

theorem formPlan_map {N M ℓ d : ℕ} (f : S →ₗ[Fq] S') (g : α → β) (h : ℕ) (levels : List ℕ) (F : Forms S N M ℓ d)
    (coins : Fin 16 → S) (k : Plan 1 S α) :
    (formPlan h levels F coins k).map f g = formPlan h levels (F.map f) (fun i => f (coins i)) (k.map f g) := by
  simp only [formPlan, Plan.map]
  rw [ofFn_pairs]
  congr 1; funext _; congr 1; funext δ
  congr 1
  rw [List.map_append, ofFn_pairs, List.map_flatMap, shareComb_map]
  congr 1
  · congr 1
    refine congrArg (fun F' => levels.flatMap F') (funext fun l => ?_)
    rw [ofFn_pairs, levelComb_map]
  · funext ps
    split_ifs <;> rfl

theorem matAct_map (f : S →ₗ[Fq] S') (A : Mat) (v : Vec 5 S) :
    Gyre.Circuit.matAct A (fun i => f (v i)) = fun c => f (Gyre.Circuit.matAct A v c) := by
  funext c
  simp only [Gyre.Circuit.matAct, Gyre.Circuit.ringAct, map_sum, map_smul]

theorem baseAt_map {L : LockField} (sl : Slots L) (f : S →ₗ[Fq] S') (A : Mat) (s1 : Vec 5 S) :
    sl.baseAt A (fun i => f (s1 i)) = fun p c => f (sl.baseAt A s1 p c) := by
  funext p c
  simp only [Slots.baseAt, map_sum, map_smul]

theorem sigmaOf_map {L : LockField} (sl : Slots L) (N : ℕ) (f : S →ₗ[Fq] S') (x : Fin N → Fin 256 → Fin sl.d → S) :
    sigmaOf sl N (fun i p c => f (x i p c)) = fun i k c => f (sigmaOf sl N x i k c) := by
  funext i k c
  simp only [sigmaOf, map_sum, map_smul]

/-- A batch and a continuation, through a linear map. -/
theorem batch_bind_map (hN : Check.Natural) (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S')
    {γ γ' δ : Type} (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S γ) (c' : Circ g.κ S' γ') (gγ : γ → γ')
    (hc : c' = c.map f gγ) (k0 : γ → Plan g.κ S δ) (gδ : δ → β) (k : γ' → Plan g.κ S' β)
    (hk : ∀ a, (k0 a).map f gδ = k (gγ a)) :
    ((batch g pub n nC τ τ' c).bind k0).map f gδ = (batch g (f ∘ₗ pub) n nC (f ∘ τ) (f ∘ τ') c').bind k := by
  subst hc
  rw [plan_map_bind]
  have e : batch g (f ∘ₗ pub) n nC (f ∘ τ) (f ∘ τ') (c.map f gγ) =
      ((batch g pub n nC τ τ' c).map f id).map id gγ := by
    rw [← hN, plan_map_map]; rfl
  rw [e, plan_bind_map_id]
  congr 1; funext a; exact hk a

theorem heldT_map (f : S →ₗ[Fq] S') (A : Mat) (s1 : Vec 5 S) (s2 : Vec 6 S) :
    (Gyre.Circuit.matAct A (fun i => f (s1 i)) + fun i => f (s2 i)) =
      fun c => f ((Gyre.Circuit.matAct A s1 + s2) c) := by
  rw [matAct_map]; funext c; simp only [Pi.add_apply, map_add]

theorem rest_map (hN : Check.Natural) (f : S →ₗ[Fq] S') {L : LockField} (sl : Slots L) (N M h : ℕ) (levels : List ℕ)
    (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₂ τ₂' : ℕ → S)
    (o : Option (Out1 S)) :
    (rest sl N M h levels expandA pub F τ₂ τ₂' o).map f (Held.map f) =
      rest sl N M h levels expandA (f ∘ₗ pub) (F.map f) (f ∘ τ₂) (f ∘ τ₂') (o.map (Out1.map f)) := by
  rcases o with _ | o
  · rfl
  rw [Option.map_some, rest, rest, formPlan_map]
  refine congrArg (formPlan h levels (F.map f) _) ?_
  rw [Plan.map]
  refine congrArg₂ Plan.sealed (ofFn_pairs f o.rho h) (funext fun pr => ?_)
  by_cases hb : ∀ b, (atZero 32 pr b).val < 256
  · rw [if_pos hb, if_pos hb, Plan.map]
    refine congrArg₂ Plan.sealed ?_ (funext fun pt => ?_)
    · rw [ofFn_pairs]
      exact congrArg (fun v : Vec 6 S' => (List.ofFn v).map (·, h)) (heldT_map f _ o.s1 o.s2).symm
    · refine batch_bind_map hN (geo M h) pub f _ _ τ₂ τ₂' _ _ (fun x i p c => f (x i p c)) ?_ _ _ _ fun x => ?_
      · have hK : (F.map f).key = fun i a c => f (F.key i a c) := rfl
        have hs : (Out1.map f o).s1 = fun i => f (o.s1 i) := rfl
        rw [hK, hs, baseAt_map]
        exact products_map f pub sl N F.key _ τ₂
      · simp only [Plan.map, Held.map, sigmaOf_map]
        rfl
  · rw [if_neg hb, if_neg hb]; rfl

theorem plan_natural (hN : Check.Natural) (f : S →ₗ[Fq] S') {L : LockField} (sl : Slots L) (N M h : ℕ) (levels : List ℕ)
    (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S) :
    (plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂').map f (Held.map f) =
      plan sl N M h levels expandA (f ∘ₗ pub) (F.map f) (f ∘ τ₁) (f ∘ τ₁') (f ∘ τ₂) (f ∘ τ₂') := by
  rw [plan, plan, Plan.map]
  refine congrArg Plan.take ?_
  exact batch_bind_map hN (geo M h) pub f _ _ τ₁ τ₁' _ _ (Option.map (Out1.map f)) (circuit_map f pub τ₁) _ _ _
    fun a => rest_map hN f sl N M h levels expandA pub F τ₂ τ₂' a

/-- **The programs of key generation commute with linear maps.** -/
theorem natural : Natural := by
  refine ⟨fun f pub τ => circuit_map f pub τ, fun f pub _ sl N K base τ => products_map f pub sl N K base τ, ?_⟩
  intro hN S S' _ _ _ _ f L sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂'
  exact plan_natural hN f sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂'

/-! ## Counts and reads -/

theorem circuit_asks (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) : (circuit pub τ).Asks showLen := by
  rw [circuit, Circ.Asks, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  refine ⟨by norm_num [showLen], fun o₁ _ => ?_⟩
  dsimp only
  rw [Circ.Asks, List.length_map, List.length_range]
  refine ⟨by norm_num [showLen], fun o₂ _ => ?_⟩
  rw [Circ.Asks]
  norm_num [showLen]

theorem products_asks (pub : (Fin 1 → Fq) →ₗ[Fq] S) {L : LockField} (sl : Slots L) (N : ℕ)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ : ℕ → S) :
    (products pub sl N K base τ).Asks (N * 256 * sl.d) := by
  rw [products, Circ.bind, Circ.Asks, List.length_mapIdx, length_prodShows]
  refine ⟨le_rfl, fun o _ => ?_⟩
  rw [Circ.bind, Circ.Asks, Nat.sub_self]

theorem bits_congr (pub : (Fin 1 → Fq) →ₗ[Fq] S) {n m : ℕ} (hn : 0 < n) {a a' : ℕ → S} (o : ℕ → Fq)
    (h : ∀ i < n, a i = a' i) : bits pub n m a o = bits pub n m a' o := by
  unfold bits
  split_ifs
  · rcases hp : Gyre.Circuit.places n m (o · ≠ 0) with _ | p
    · rfl
    · simp only [Option.map_some]
      congr 1; funext i
      rw [h (p i) (Gyre.Circuit.places_lt hp hn i)]
  · rfl

theorem trits_congr {n m : ℕ} (hn : 0 < n) {t t' sq sq' : ℕ → S} (o : ℕ → Fq) (ht : ∀ i < n, t i = t' i)
    (hs : ∀ i < n, sq i = sq' i) : trits n m t sq o = trits n m t' sq' o := by
  unfold trits
  split_ifs
  · rcases hp : Gyre.Circuit.places n m (o · ≠ 0) with _ | p
    · rfl
    · simp only [Option.map_some]
      congr 1; funext i
      rw [ht (p i) (Gyre.Circuit.places_lt hp hn i), hs (p i) (Gyre.Circuit.places_lt hp hn i)]
  · rfl

theorem circuit_reads (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S) (h : ∀ i < tapeLen, τ i = τ' i) :
    circuit pub τ = circuit pub τ' := by
  have hB (i : ℕ) (hi : i < 264) : τ (bitPlace i) = τ' (bitPlace i) := h _ (by unfold bitPlace tapeLen; omega)
  have hT (i : ℕ) (hi : i < 5640) : τ (tritPlace i) = τ' (tritPlace i) := h _ (by unfold tritPlace tapeLen; omega)
  have hM (i : ℕ) (hi : i < 5640) : τ (maskPlace i) = τ' (maskPlace i) := h _ (by unfold maskPlace tapeLen; omega)
  have hC : (fun i : Fin 16 => τ (coinPlace i)) = fun i : Fin 16 => τ' (coinPlace i) :=
    funext fun i => h _ (by unfold coinPlace tapeLen; omega)
  rw [circuit, circuit]
  refine congrArg₂ Circ.ask ?_ (funext fun o₁ => ?_)
  · refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i hi => ?_)
    · rw [hB i (List.mem_range.1 hi)]
    · rw [hT i (List.mem_range.1 hi), hM i (List.mem_range.1 hi)]
  · dsimp only
    refine congrArg₂ Circ.ask (List.map_congr_left fun i hi => ?_) (funext fun o₂ => ?_)
    · rw [hT i (List.mem_range.1 hi), hM i (List.mem_range.1 hi)]
    · refine congrArg Circ.ret ?_
      rw [bits_congr pub (by norm_num) _ hB, trits_congr (by norm_num) _ hT fun i hi => by rw [hM i hi], hC]

theorem products_reads (pub : (Fin 1 → Fq) →ₗ[Fq] S) {L : LockField} (sl : Slots L) (N : ℕ)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ τ' : ℕ → S)
    (h : ∀ i < N * 256 * sl.d, τ i = τ' i) : products pub sl N K base τ = products pub sl N K base τ' := by
  rw [products, products, Circ.bind, Circ.bind]
  refine congrArg₂ Circ.ask ?_ (funext fun o => ?_)
  · refine List.ext_getElem (by simp) fun u h1 h2 => ?_
    have hu : u < N * 256 * sl.d := by simpa [length_prodShows] using h1
    simp only [List.getElem_mapIdx, h u hu]
  · rw [Circ.bind, Circ.bind]
    refine congrArg Circ.ret (funext fun i => funext fun p => funext fun c => ?_)
    have hi : prodPlace sl.d i p c < N * 256 * sl.d := by unfold prodPlace; nlinarith [i.2, p.2, c.2]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_mapIdx, h _ hi]

/-- **Counts and reads.** -/
theorem counts : Counts :=
  ⟨fun pub τ => circuit_asks pub τ, fun pub τ τ' h => circuit_reads pub τ τ' h,
    fun pub _ sl N K base τ => products_asks pub sl N K base τ,
    fun pub _ sl N K base τ τ' h => products_reads pub sl N K base τ τ' h⟩
end GyreHelped.Engine.Key
