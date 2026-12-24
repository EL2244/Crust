import GyreHelped.Engine.Proof.Circuit.Basic
import GyreHelped.Engine.Proof.Circuit.Places
/-! # The circuit commutes with linear maps of held values, and reads only its own places

One lemma gives both claims. Let a linear map `f` send the public map to another and send the fresh values and the masks that a
group reads on one tape to those on another tape. Then `f` sends the group's circuit on the first tape to its circuit on the
second. With one lane the masks of sums are never read, so the lemma asks nothing of them. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)
variable {κ : ℕ} {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S')

/-! ## Sums -/

/-- A sum read through a map of held values. -/
def Lin.map (g : S → S') (a : Lin κ S) : Lin κ S' := ⟨a.terms.map fun t => (g t.1, t.2), g a.held, a.cst⟩

namespace Lin
theorem map_zero' : (0 : Lin κ S).map f = 0 := by
  show Lin.mk [] (f 0) 0 = Lin.mk [] 0 0
  rw [map_zero]

theorem map_add' (a b : Lin κ S) : (a + b).map f = a.map f + b.map f := by
  show Lin.mk ((a.terms ++ b.terms).map _) (f (a.held + b.held)) _ = Lin.mk (_ ++ _) (f a.held + f b.held) _
  rw [List.map_append, map_add]
  rfl

theorem map_smul' (c : Fq) (a : Lin κ S) : (c • a).map f = c • a.map f := by
  show Lin.mk ((a.terms.map _).map _) (f (c • a.held)) _ = Lin.mk ((a.terms.map _).map _) (c • f a.held) _
  rw [List.map_map, List.map_map, map_smul]
  rfl

theorem map_sub' (a b : Lin κ S) : (a - b).map f = a.map f - b.map f := by
  show (a + (-1 : Fq) • b).map f = a.map f + (-1 : Fq) • b.map f
  rw [map_add', map_smul']

theorem map_ofHeld (y : S) : (ofHeld y : Lin κ S).map f = ofHeld (f y) := rfl

theorem map_ofPub (c : Fin κ → Fq) : (ofPub c : Lin κ S).map f = ofPub c := by
  show Lin.mk [] (f 0) c = Lin.mk [] 0 c
  rw [map_zero]

theorem map_total {X : Type} (l : List X) (g : X → Lin κ S) :
    (total (l.map g)).map f = total (l.map fun x => (g x).map f) := by
  induction l with
  | nil => exact map_zero' f
  | cons x l ih =>
    show (g x + total (l.map g)).map f = (g x).map f + total (l.map fun x => (g x).map f)
    rw [map_add', ih]

theorem map_ite (c : Prop) [Decidable c] (a b : Lin κ S) : (if c then a else b).map f = if c then a.map f else b.map f :=
  apply_ite (Lin.map f) c a b
end Lin

theorem map_bitLin (a : S) (δ w : Fin κ → Fq) : (bitLin a δ w).map f = bitLin (f a) δ w := by
  show Lin.mk _ (f 0) _ = Lin.mk _ 0 _
  rw [map_zero]
  rfl

theorem map_tritLin (a a2 : S) (s w : Fin κ → Fq) : (tritLin a a2 s w).map f = tritLin (f a) (f a2) s w := by
  show Lin.mk _ (f 0) _ = Lin.mk _ 0 _
  rw [map_zero]
  rfl

theorem map_pickedLin (a : BitPlace → S) (δ : BitPlace → Fin κ → Fq) (pick : Fin κ → Cand) (b : Fin 23) (w : Fin κ → Fq) :
    (pickedLin a δ pick b w).map f = pickedLin (fun p => f (a p)) δ pick b w := by
  show Lin.mk ((List.map _ _).map _) (f 0) _ = Lin.mk _ 0 _
  rw [map_zero, List.map_map]
  rfl

/-! ## Shows and held values -/

theorem map_prodShow (x y : S) : (prodShow x y).map f = prodShow (f x) (f y) := by
  simp [prodShow, Show.map]

theorem map_prodKept (x y r : S) : (prodKept x y r).map f = prodKept (f x) (f y) (f r) := by
  simp [prodKept, Show.map]

theorem map_matAct (A : Mat) (v : Vec 5 S) (k : Fin (6 * 256)) :
    f (Gyre.Circuit.matAct A v k) = Gyre.Circuit.matAct A (fun i => f (v i)) k := by
  simp only [Gyre.Circuit.matAct, Gyre.Circuit.ringAct, map_sum, map_smul]

section Pub
variable {f} {pub : (Fin κ → Fq) →ₗ[Fq] S} {pub' : (Fin κ → Fq) →ₗ[Fq] S'} (hp : ∀ c, f (pub c) = pub' c)
include hp

theorem map_toShow (x : Lin κ S) : (x.toShow pub).map f = (x.map f).toShow pub' := by
  simp only [Lin.toShow, Show.map, Lin.map, List.map_map, map_add, hp]
  congr 1
  exact List.map_congr_left fun t _ => by simp only [Function.comp, Prod.map, hp]

theorem map_keepShow (x : Lin κ S) (r : S) : (keepShow pub x r).map f = keepShow pub' (x.map f) (f r) := by
  simp only [keepShow, ← map_toShow hp, Show.map, map_sub]

theorem map_kept (r : S) (o : Fin κ → Fq) : f (kept pub r o) = kept pub' (f r) o := by
  simp only [kept, map_add, hp]

theorem map_eval1 (h : 0 < κ) (x : Lin κ S) : f (x.eval1 pub h) = (x.map f).eval1 pub' h := by
  simp only [Lin.eval1, Lin.map, map_add, hp, map_list_sum, List.map_map]
  congr 3
  exact List.map_congr_left fun t _ => by simp only [Function.comp, map_smul]

theorem map_sumVal (x : Lin κ S) (r : S) (o : Fin κ → Fq) : f (sumVal pub x r o) = sumVal pub' (x.map f) (f r) o := by
  unfold sumVal
  split_ifs
  · exact map_eval1 hp _ x
  · exact map_kept hp r o
end Pub

/-- With one lane, a sum does not read its mask. -/
theorem sumVal_congr (pub : (Fin κ → Fq) →ₗ[Fq] S) (x : Lin κ S) {r r' : S} (o : Fin κ → Fq) (h : κ ≠ 1 → r = r') :
    sumVal pub x r o = sumVal pub x r' o := by
  unfold sumVal
  split_ifs with h1
  · rfl
  · rw [h h1]

theorem ne_one_of_mem {X : Type} {l : List X} {x : X} (h : x ∈ if κ = 1 then [] else l) : κ ≠ 1 := by
  rintro rfl
  simp at h

/-! ## One group -/

/-- A linear map that sends the public map, the fresh values and the masks that a group reads to those of another reading sends
the group's circuit to its circuit there. -/
theorem prepareBy_map {pub : (Fin κ → Fq) →ₗ[Fq] S} {pub' : (Fin κ → Fq) →ₗ[Fq] S'} (hp : ∀ c, f (pub c) = pub' c)
    (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) {τ : ℕ → S} {τ' : ℕ → S'} (hF : ∀ p, f (fresh τ p) = fresh τ' p)
    (hM : ∀ k : Kept, k.Always ∨ κ ≠ 1 → f (mask κ τ k) = mask κ τ' k) :
    (prepareBy pub step A τ).map f (Out.map f) = prepareBy pub' step A τ' := by
  have h1 (p) : f (mask κ τ (.tritSq p)) = mask κ τ' (.tritSq p) := hM _ (.inl trivial)
  have h2 (t) : f (mask κ τ (.testSq t)) = mask κ τ' (.testSq t) := hM _ (.inl trivial)
  have h3 (t) : f (mask κ τ (.testA t)) = mask κ τ' (.testA t) := hM _ (.inl trivial)
  have h4 (c h) : f (mask κ τ (.times c h)) = mask κ τ' (.times c h) := hM _ (.inl trivial)
  have hs (x : Lin κ S) (k o) : f (sumVal pub x (mask κ τ k) o) = sumVal pub' (x.map f) (mask κ τ' k) o := by
    rw [map_sumVal hp]
    exact sumVal_congr _ _ _ fun h => hM k (.inr h)
  have hk (h : κ ≠ 1) (x : Lin κ S) (k) : (keepShow pub x (mask κ τ k)).map f = keepShow pub' (x.map f) (mask κ τ' k) := by
    rw [map_keepShow hp, hM k (.inr h)]
  have hL : ∀ x : Lin κ S, (x.toShow pub).map f = (x.map f).toShow pub' := map_toShow hp
  have hK : ∀ (r : S) (o : Fin κ → Fq), f (kept pub r o) = kept pub' (f r) o := map_kept hp
  unfold prepareBy
  dsimp only
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₁ => ?_
  · rcases n with p | p | t <;> simp only [map_prodShow, map_prodKept, hF, h1, h2]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₂ => ?_
  · rcases n with p | ⟨c, h⟩ | t
    · simp only [map_prodShow, hF, hK, h1]
    · have hκ : κ ≠ 1 := by
        rintro rfl
        simp at hn
      simp only [hk hκ, Lin.map_ite, Lin.map_add', Lin.map_ofPub, Lin.map_total, Lin.map_zero', map_bitLin, hF]
    · simp only [map_prodKept, hF, hK, h2, h3, map_add, map_smul, hp]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₃ => ?_
  · simp only [map_prodKept, hF, h4, hs, Lin.map_ite, Lin.map_add', Lin.map_ofPub, Lin.map_total, Lin.map_zero', map_bitLin]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₄ => ?_
  · simp only [map_prodShow, hK, h4]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₅ => ?_
  · rcases n with i | k | i <;>
    simp only [hk (ne_one_of_mem hn), Lin.map_ite, Lin.map_add', Lin.map_sub', Lin.map_ofPub, Lin.map_total, Lin.map_zero',
      map_bitLin, map_tritLin, map_pickedLin, hF, hK, h1]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₆ => ?_
  · simp only [hL, hs, Lin.map_ite, Lin.map_add', Lin.map_sub', Lin.map_smul', Lin.map_ofPub, Lin.map_ofHeld, Lin.map_total,
      Lin.map_zero', map_bitLin, map_tritLin, map_pickedLin, hF, hK, h1, map_sub, map_smul, map_matAct]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₇ => ?_
  · simp only [hk (ne_one_of_mem hn), Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, hF]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₈ => ?_
  · simp only [map_prodShow, hK, h3, hs, Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, hF]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₉ => ?_
  · simp only [hk (ne_one_of_mem hn), Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin, hF]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₁₀ => ?_
  · simp only [map_prodShow, hK, h3, hs, Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin, hF]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₁₁ => ?_
  · simp only [hk (ne_one_of_mem hn), Lin.map_add', Lin.map_sub', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin, hF]
  refine map_opens _ _ _ _ _ _ _ (fun n _ => ?_) fun o₁₂ => ?_
  · simp only [map_prodShow, hK, h3, hs, Lin.map_add', Lin.map_sub', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin,
      hF]
  refine map_opens _ _ _ _ _ _ _ (fun n hn => ?_) fun o₁₃ => ?_
  · simp only [hk (ne_one_of_mem hn), Lin.map_add', Lin.map_sub', Lin.map_total, map_pickedLin, map_bitLin, hF]
  simp only [Circ.pure_eq, Circ.map, Out.map, Function.comp_def, hL, hs, Lin.map_add', Lin.map_sub', Lin.map_ofPub,
    Lin.map_total, map_bitLin, map_tritLin, map_pickedLin, hF, hK, h1, map_add, hp]

/-! ## The claims -/

/-- **Natural.** -/
theorem natural : Natural := by
  intro S S' _ _ _ _ κ B pub f A τ
  unfold groups
  rw [Circ.map_all]
  refine congrArg (Circ.all B) (funext fun b => ?_)
  exact prepareBy_map f (fun _ => rfl) _ A (fun _ => rfl) fun _ _ => rfl

/-- A group reads its tape only below `size κ`. -/
theorem prepareBy_reads (pub : (Fin κ → Fq) →ₗ[Fq] S) (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) {τ τ' : ℕ → S}
    (h : ∀ i < size κ, τ i = τ' i) : prepareBy pub step A τ = prepareBy pub step A τ' := by
  have e := prepareBy_map (LinearMap.id : S →ₗ[Fq] S) (pub := pub) (pub' := pub) (fun _ => rfl) step A (τ := τ) (τ' := τ')
    (fun p => h _ (fresh_lt_size κ p)) fun k hk => h _ (mask_lt_size k hk)
  have hid : (Out.map (LinearMap.id : S →ₗ[Fq] S) : Out κ S → Out κ S) = id := by
    funext o
    simp only [Out.map, LinearMap.id_coe, Function.id_comp, Show.map_id, id]
  rw [hid, LinearMap.id_coe, Circ.map_id] at e
  exact e

/-- **Reads.** -/
theorem reads : Reads := by
  intro S _ _ κ B pub A τ τ' h
  unfold groups
  refine congrArg (Circ.all B) (funext fun b => ?_)
  exact prepareBy_reads pub _ A fun i hi => h _ (place_lt b.2 hi)
end GyreHelped.Engine.Circuit
