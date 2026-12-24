import GyreHelped.Engine.Statement.KeyCircuit
/-! # The programs of key generation commute with linear maps, and their counts

Each step of batch 1, batch 2 and the rest is linear in the held values, with public coefficients read from opened lanes, so
a linear map of held values passes through. The counts of shows and the places of the tape that the circuits read follow from
their shape. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField)
open scoped BigOperators

variable {S S' α β γ : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']

/-! ## Maps of plans -/

theorem plan_map_map {κ : ℕ} {S'' : Type} (f : S → S') (f' : S' → S'') (g : α → β) (g' : β → γ) :
    ∀ c : Plan κ S α, (c.map f g).map f' g' = c.map (f' ∘ f) (g' ∘ g)
  | .deal r c k => by simp only [Plan.map]; rw [plan_map_map]
  | .show v k => by
    simp only [Plan.map, List.map_map]
    congr 1
    · exact List.map_congr_left fun x _ => by simp [Show.map, List.map_map, Function.comp_def]
    · funext o; exact plan_map_map f f' g g' (k o)
  | .echo k => by simp only [Plan.map]; rw [plan_map_map]
  | .take k => by simp only [Plan.map]; rw [plan_map_map]
  | .list v k => by
    simp only [Plan.map, List.map_map]
    congr 1; funext ps; exact plan_map_map f f' g g' (k ps)
  | .coin t k => by simp only [Plan.map]; congr 1; funext r; exact plan_map_map f f' g g' (k r)
  | .sealed v k => by
    simp only [Plan.map, List.map_map]
    congr 1; funext ps; exact plan_map_map f f' g g' (k ps)
  | .pass a => rfl
  | .stop => rfl

theorem plan_map_bind {κ : ℕ} (f : S → S') (g : β → γ) (k : α → Plan κ S β) :
    ∀ c : Plan κ S α, (c.bind k).map f g = (c.map f id).bind fun a => (k a).map f g
  | .deal r c k' => by simp only [Plan.bind, Plan.map]; rw [plan_map_bind]
  | .show v k' => by simp only [Plan.bind, Plan.map]; congr 1; funext o; exact plan_map_bind f g k (k' o)
  | .echo k' => by simp only [Plan.bind, Plan.map]; rw [plan_map_bind]
  | .take k' => by simp only [Plan.bind, Plan.map]; rw [plan_map_bind]
  | .list v k' => by simp only [Plan.bind, Plan.map]; congr 1; funext ps; exact plan_map_bind f g k (k' ps)
  | .coin t k' => by simp only [Plan.bind, Plan.map]; congr 1; funext r; exact plan_map_bind f g k (k' r)
  | .sealed v k' => by simp only [Plan.bind, Plan.map]; congr 1; funext ps; exact plan_map_bind f g k (k' ps)
  | .pass a => rfl
  | .stop => rfl

theorem showMap_id (x : Show S) : Show.map id x = x := by
  cases x; simp [Show.map]

theorem showsMap_id (v : List (Show S)) : v.map (Show.map id) = v := by
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun x _ => showMap_id x

theorem pairsMap_id (v : List (S × ℕ)) : v.map (Prod.map id id) = v := by
  rw [Prod.map_id, List.map_id]

theorem plan_bind_map_id {κ : ℕ} (g : α → β) (k : β → Plan κ S γ) :
    ∀ c : Plan κ S α, (c.map id g).bind k = c.bind (k ∘ g)
  | .deal r c k' => by simp only [Plan.bind, Plan.map]; rw [plan_bind_map_id]
  | .show v k' => by
    simp only [Plan.bind, Plan.map, showsMap_id]
    congr 1; funext o; exact plan_bind_map_id g k (k' o)
  | .echo k' => by simp only [Plan.bind, Plan.map]; rw [plan_bind_map_id]
  | .take k' => by simp only [Plan.bind, Plan.map]; rw [plan_bind_map_id]
  | .list v k' => by
    simp only [Plan.bind, Plan.map, pairsMap_id]
    congr 1; funext ps; exact plan_bind_map_id g k (k' ps)
  | .coin t k' => by simp only [Plan.bind, Plan.map]; congr 1; funext r; exact plan_bind_map_id g k (k' r)
  | .sealed v k' => by
    simp only [Plan.bind, Plan.map, pairsMap_id]
    congr 1; funext ps; exact plan_bind_map_id g k (k' ps)
  | .pass a => rfl
  | .stop => rfl

/-! ## Batch 1 -/

theorem bits_map (f : S →ₗ[Fq] S') (pub : (Fin 1 → Fq) →ₗ[Fq] S) (n m : ℕ) (a : ℕ → S) (o : ℕ → Fq) :
    bits (f ∘ₗ pub) n m (fun i => f (a i)) o = (bits pub n m a o).map fun b i => f (b i) := by
  unfold bits
  split_ifs
  · rw [Option.map_map]
    congr 1
    funext p i
    simp only [Function.comp_apply, LinearMap.comp_apply, map_smul, map_add]
  · rfl

theorem trits_map (f : S →ₗ[Fq] S') (n m : ℕ) (t sq : ℕ → S) (o : ℕ → Fq) :
    trits n m (fun i => f (t i)) (fun i => f (sq i)) o = (trits n m t sq o).map fun b i => f (b i) := by
  unfold trits
  split_ifs
  · rw [Option.map_map]
    congr 1
    funext p i
    simp only [Function.comp_apply, map_smul, map_sub]
  · rfl

theorem small_map (f : S →ₗ[Fq] S') (t : ℕ → S) (c : ℕ) :
    Gyre.Circuit.small (fun i => f (t i)) c = f (Gyre.Circuit.small t c) := by
  simp only [Gyre.Circuit.small, map_add, map_nsmul]

theorem number_map (f : S →ₗ[Fq] S') (b : ℕ → S) (i len : ℕ) :
    Gyre.Circuit.number (fun j => f (b j)) i len = f (Gyre.Circuit.number b i len) := by
  simp only [Gyre.Circuit.number, map_sum, map_nsmul]

theorem showMap_one (f : S →ₗ[Fq] S') (x y l : S) :
    Show.map f (⟨[(x, y)], l⟩ : Show S) = ⟨[(f x, f y)], f l⟩ := rfl

set_option maxRecDepth 10000 in
theorem circuit_map (f : S →ₗ[Fq] S') (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) :
    circuit (f ∘ₗ pub) (f ∘ τ) = (circuit pub τ).map f (Option.map (Out1.map f)) := by
  rw [circuit, circuit, Circ.map]
  congr 1
  · rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, showMap_one, map_zero]
    · exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, showMap_one, map_neg]
  · funext o₁
    dsimp only
    rw [Circ.map]
    congr 1
    · rw [List.map_map]
      exact List.map_congr_left fun i _ => by
        simp only [Function.comp_apply, showMap_one, map_zero, kept, LinearMap.comp_apply, map_add]
    · funext o₂
      rw [Circ.map]
      congr 1
      have hs : (fun i => kept (f ∘ₗ pub) ((f ∘ τ) (maskPlace i)) (o₁.getD (264 + i) 0)) =
          fun i => f (kept pub (τ (maskPlace i)) (o₁.getD (264 + i) 0)) := by
        funext i; simp only [kept, Function.comp_apply, LinearMap.comp_apply, map_add]
      have ht := trits_map f 5640 5632 (fun i => τ (tritPlace i))
        (fun i => kept pub (τ (maskPlace i)) (o₁.getD (264 + i) 0)) fun i => lane (o₂.getD i 0)
      have hb := bits_map f pub 264 256 (fun i => τ (bitPlace i)) fun i => lane (o₁.getD i 0)
      show ((bits (f ∘ₗ pub) 264 256 (fun i => f (τ (bitPlace i))) fun i => lane (o₁.getD i 0)).bind fun bit =>
        (trits 5640 5632 (fun i => f (τ (tritPlace i)))
          (fun i => kept (f ∘ₗ pub) ((f ∘ τ) (maskPlace i)) (o₁.getD (264 + i) 0)) fun i => lane (o₂.getD i 0)).map
          fun trit => (⟨fun c => Gyre.Circuit.small trit c, fun c => Gyre.Circuit.small trit (1280 + c),
            fun b => Gyre.Circuit.number bit (8 * b) 8, fun i => (f ∘ τ) (coinPlace i)⟩ : Out1 S')) = _
      rw [hs, hb, ht, Option.bind_map, Option.map_bind]
      congr 1
      funext bit
      simp only [Function.comp_apply, Option.map_map]
      congr 1
      funext trit
      simp only [Function.comp_apply, Out1.map, small_map, number_map]
      rfl

/-! ## Batch 2 -/

theorem mulShow_map {L : LockField} (sl : Slots L) (f : S →ₗ[Fq] S') (x y : Fin sl.d → S) (c : Fin sl.d) :
    sl.mulShow (fun a => f (x a)) (fun b => f (y b)) 0 c = Show.map f (sl.mulShow x y 0 c) := by
  simp only [Slots.mulShow, Show.map, List.map_map, map_neg, map_zero]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, Prod.map, map_sum, map_smul]

theorem prodShows_map {L : LockField} (sl : Slots L) (N : ℕ) (f : S →ₗ[Fq] S') (K : Fin N → Fin L.ℓ → Fin sl.d → S)
    (base : Fin 256 → Fin sl.d → S) :
    prodShows sl N (fun i a c => f (K i a c)) (fun p c => f (base p c)) = (prodShows sl N K base).map (Show.map f) := by
  simp only [prodShows, List.map_flatMap, List.map_map]
  congr 1; funext i; congr 1; funext p
  refine List.map_congr_left fun c _ => ?_
  exact mulShow_map sl f _ _ c

set_option maxRecDepth 10000 in
theorem products_map (f : S →ₗ[Fq] S') (pub : (Fin 1 → Fq) →ₗ[Fq] S) {L : LockField} (sl : Slots L) (N : ℕ)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (τ : ℕ → S) :
    products (f ∘ₗ pub) sl N (fun i a c => f (K i a c)) (fun p c => f (base p c)) (f ∘ τ) =
      (products pub sl N K base τ).map f fun x i p c => f (x i p c) := by
  rw [products, products, Circ.bind, Circ.bind, Circ.map]
  congr 1
  · rw [prodShows_map]
    refine List.ext_getElem (by simp) fun u h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, Show.map, Function.comp_apply, map_sub]
  · funext o
    rw [Circ.bind, Circ.bind, Circ.map]
    congr 1
    funext i p c
    rw [← map_zero f, ← List.getD_map _ _ f]
    congr 1
    refine List.ext_getElem (by simp) fun u h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, kept, Function.comp_apply, LinearMap.comp_apply, map_add]
end GyreHelped.Engine.Key
