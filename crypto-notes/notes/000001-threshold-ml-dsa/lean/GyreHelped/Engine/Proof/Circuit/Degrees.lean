import GyreHelped.Engine.Proof.Circuit.Basic
import GyreHelped.Engine.Proof.Circuit.Places
import GyreHelped.Engine.Proof.Circuit.Rounds
/-! # The degrees of the circuit's outputs

Every result of a group is `outOf` along some answers. On polynomials, a public value has degree below `κ`, so a kept result,
its mask plus a public value, has the degree of the tape, and so has a sum taken at one lane. The value of the mask `m` is a
sum of products of a held value and a public one, plus a public value. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

/-! ## Results along any answers -/

namespace Circ
variable {κ : ℕ} {S S' α α' β : Type}

theorem Results.mono {P Q : α → Prop} (h : ∀ a, P a → Q a) {c : Circ κ S α} (hc : c.Results P) : c.Results Q := by
  induction c with
  | ret a => exact h a hc
  | ask v k ih => exact fun o => ih o (hc o)

theorem Results.map (f : S → S') (g : α → α') {P : α' → Prop} {c : Circ κ S α} (hc : c.Results fun a => P (g a)) :
    (c.map f g).Results P := by
  induction c with
  | ret a => exact hc
  | ask v k ih => exact fun o => ih o (hc o)

/-- A bind reaches only results of its continuations. -/
theorem Results.bind {P : β → Prop} (c : Circ κ S α) {k : α → Circ κ S β} (hk : ∀ a, (k a).Results P) :
    (c >>= k).Results P := by
  induction c with
  | ret a => exact hk a
  | ask v c ih => exact fun o => ih o

/-- Two circuits side by side reach a result of each. -/
theorem Results.pair {P : α → Prop} {Q : β → Prop} {c : Circ κ S α} {d : Circ κ S β} (hc : c.Results P) (hd : d.Results Q) :
    (c.pair d).Results fun x => P x.1 ∧ Q x.2 := by
  induction c generalizing d with
  | ret a => exact Results.map _ _ (hd.mono fun b hb => ⟨hc, hb⟩)
  | ask v k ih =>
    cases d with
    | ret b => exact Results.map _ _ (hc.mono fun a ha => ⟨ha, hd⟩)
    | ask w k' => exact fun o => ih _ (hc _) (hd _)

/-- `B` circuits side by side reach a result of each. -/
theorem Results.all {P : α → Prop} {B : ℕ} {c : Fin B → Circ κ S α} (h : ∀ b, (c b).Results P) :
    (all B c).Results fun o => ∀ b, P (o b) := by
  induction B with
  | zero => exact fun b => b.elim0
  | succ B ih =>
    refine Results.map _ _ (((h 0).pair (ih fun b => h b.succ)).mono fun x hx b => ?_)
    refine Fin.cases ?_ (fun b => ?_) b
    · exact hx.1
    · exact hx.2 b
end Circ

namespace Circuit
open Ahead (BitPlace TritPlace)

attribute [local irreducible] opens in
/-- Every result of a group is its outputs along some answers. -/
theorem prepareBy_results {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S)
    (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → S) {P : Out κ S → Prop} (h : ∀ an, P (outOf pub step τ an)) :
    (prepareBy pub step A τ).Results P := by
  rw [prepareBy_eq]
  iterate 13 refine Circ.Results.bind _ fun _ => ?_
  exact h _

/-! ## Degrees of polynomials -/

variable {κ D : ℕ}

/-- A public value has degree below `κ`. -/
theorem pub_degree (c : Fin κ → Fq) : (lanePoly κ c).natDegree ≤ κ - 1 := by
  have e : lanePoly κ c = ∑ s, c s • laneBasis s := by
    simp [lanePoly, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [e]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => (Polynomial.natDegree_smul_le _ _).trans ?_
  have h1 : ∀ t ∈ (univ : Finset (Fin κ)).erase s,
      (Polynomial.C (lanePt s - lanePt t)⁻¹ * (Polynomial.X - Polynomial.C (lanePt t))).natDegree ≤ 1 :=
    fun t _ => (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  simp [Finset.card_erase_of_mem]

theorem add_degree {n : ℕ} {x y : Polynomial Fq} (hx : x.natDegree ≤ n) (hy : y.natDegree ≤ n) : (x + y).natDegree ≤ n :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hx hy)

theorem list_degree {n : ℕ} {l : List (Polynomial Fq)} (h : ∀ x ∈ l, x.natDegree ≤ n) : l.sum.natDegree ≤ n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons]
    exact add_degree (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A held value times a public one. With no lane the public value is zero. -/
theorem mul_pub_degree {x : Polynomial Fq} (hx : x.natDegree ≤ D) (c : Fin κ → Fq) :
    (x * lanePoly κ c).natDegree ≤ D + κ - 1 := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have e : lanePoly 0 c = 0 := by simp [lanePoly]
    rw [e, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have := pub_degree c
    exact Polynomial.natDegree_mul_le.trans (by omega)

theorem kept_degree (hD : κ - 1 ≤ D) {r : Polynomial Fq} (hr : r.natDegree ≤ D) (o : Fin κ → Fq) :
    (kept (lanePoly κ) r o).natDegree ≤ D :=
  add_degree hr ((pub_degree o).trans hD)

/-! ## Sums of held values of low degree -/

/-- A sum whose held terms have degree at most `D`, with no held part beside them. -/
def Lin.Low (D : ℕ) (x : Lin κ (Polynomial Fq)) : Prop := (∀ t ∈ x.terms, t.1.natDegree ≤ D) ∧ x.held = 0

namespace Lin.Low
variable {a b : Lin κ (Polynomial Fq)}
theorem zero : (0 : Lin κ (Polynomial Fq)).Low D := ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
theorem ofPub (c : Fin κ → Fq) : (Lin.ofPub c : Lin κ (Polynomial Fq)).Low D := ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
theorem add (ha : a.Low D) (hb : b.Low D) : (a + b).Low D := by
  refine ⟨fun t ht => (List.mem_append.1 ht).elim (ha.1 t) (hb.1 t), ?_⟩
  show a.held + b.held = 0
  rw [ha.2, hb.2, add_zero]
theorem smul (c : Fq) (ha : a.Low D) : (c • a).Low D := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ha.1 u hu
  · show c • a.held = 0
    rw [ha.2, smul_zero]
theorem sub (ha : a.Low D) (hb : b.Low D) : (a - b).Low D := ha.add (hb.smul (-1))
theorem total {X : Type} (l : List X) {g : X → Lin κ (Polynomial Fq)} (h : ∀ x, (g x).Low D) : (Lin.total (l.map g)).Low D := by
  induction l with
  | nil => exact zero
  | cons x l ih => exact (h x).add ih
theorem ite (c : Prop) [Decidable c] (ha : a.Low D) (hb : b.Low D) : (if c then a else b).Low D := by
  split_ifs
  exacts [ha, hb]
end Lin.Low

theorem low_bitLin {a : Polynomial Fq} (ha : a.natDegree ≤ D) (δ w : Fin κ → Fq) : (bitLin a δ w).Low D :=
  ⟨fun t ht => by obtain rfl := List.mem_singleton.1 ht; exact ha, rfl⟩

theorem low_tritLin {a a2 : Polynomial Fq} (ha : a.natDegree ≤ D) (h2 : a2.natDegree ≤ D) (s w : Fin κ → Fq) :
    (tritLin a a2 s w).Low D := by
  refine ⟨fun t ht => ?_, rfl⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ha
  · obtain rfl := List.mem_singleton.1 ht
    exact h2

theorem low_pickedLin {a : BitPlace → Polynomial Fq} (ha : ∀ p, (a p).natDegree ≤ D) (δ : BitPlace → Fin κ → Fq)
    (pick : Fin κ → Cand) (b : Fin 23) (w : Fin κ → Fq) : (pickedLin a δ pick b w).Low D := by
  refine ⟨fun t ht => ?_, rfl⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
  exact ha _

/-- The value of a sum: taken at one lane, or kept under a mask. -/
theorem sumVal_degree (hD : κ - 1 ≤ D) {x : Lin κ (Polynomial Fq)} (hx : x.Low D) {r : Polynomial Fq}
    (hr : κ ≠ 1 → r.natDegree ≤ D) (o : Fin κ → Fq) : (sumVal (lanePoly κ) x r o).natDegree ≤ D := by
  unfold sumVal
  split_ifs with h
  · unfold Lin.eval1
    rw [hx.2, add_zero]
    refine add_degree (list_degree fun y hy => ?_) ((pub_degree _).trans hD)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact (Polynomial.natDegree_smul_le _ _).trans (hx.1 t ht)
  · exact kept_degree hD (hr h) o

/-- The value of a sum as a show. -/
theorem toShow_degree {x : Lin κ (Polynomial Fq)} (hx : x.Low D) :
    (x.toShow (lanePoly κ)).value.natDegree ≤ D + κ - 1 := by
  simp only [Show.value, Lin.toShow, List.map_map]
  rw [hx.2, zero_add]
  refine add_degree (list_degree fun y hy => ?_) ((pub_degree _).trans (by omega))
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact mul_pub_degree (hx.1 t ht) _

/-! ## The outputs -/

section Outputs
variable (hD : κ - 1 ≤ D) {τ : ℕ → Polynomial Fq} (hτ : ∀ i < size κ, (τ i).natDegree ≤ D) (an : Ans κ)
include hτ

theorem fresh_degree (p : Fresh) : (fresh τ p).natDegree ≤ D := hτ _ (fresh_lt_size κ p)
theorem mask_degree (k : Kept) (h : k.Always ∨ κ ≠ 1) : (mask κ τ k).natDegree ≤ D := hτ _ (mask_lt_size k h)
theorem low_bitL (p : BitPlace) (w : Fin κ → Fq) : (bitL τ an p w).Low D := low_bitLin (fresh_degree hτ _) _ _
theorem low_xBit (i : Fin (5 * 256)) (b : Fin 23) (w : Fin κ → Fq) : (xBit τ an i b w).Low D :=
  low_pickedLin (fun _ => fresh_degree hτ _) _ _ _ _
theorem low_rBit (k : NK) (b : Fin 23) (w : Fin κ → Fq) : (rBit τ an k b w).Low D :=
  low_pickedLin (fun _ => fresh_degree hτ _) _ _ _ _
theorem low_eLin (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) : (eLin τ an step k).Low D :=
  ((Lin.Low.total _ fun _ => (low_rBit hτ an _ _ _).sub (low_bitL hτ an _ _)).sub (low_bitLin (fresh_degree hτ _) _ _)).add
    (low_bitLin (fresh_degree hτ _) _ _)

include hD
theorem low_tritL (p : TritPlace) (w : Fin κ → Fq) : (tritL (lanePoly κ) τ an p w).Low D :=
  low_tritLin (fresh_degree hτ _) (kept_degree hD (mask_degree hτ (.tritSq p) (.inl trivial)) _) _ _
theorem low_mLin (i : Fin (5 * 256)) : (mLin (lanePoly κ) τ an i).Low D :=
  (((Lin.Low.total _ fun _ => low_bitL hτ an _ _).add (low_tritL hD hτ an _ _)).add (low_tritL hD hτ an _ _)).add
    (Lin.Low.ofPub _)

/-- The degrees of a group's outputs along any answers. -/
theorem outOf_degree (step : Fin 3 → Fq → Fq → Fq → Fq) :
    (∀ i, ((outOf (lanePoly κ) step τ an).xi i).natDegree ≤ D) ∧ (∀ k, ((outOf (lanePoly κ) step τ an).x k).natDegree ≤ D) ∧
    (∀ k, ((outOf (lanePoly κ) step τ an).e k).natDegree ≤ D) ∧
    ∀ i, ((outOf (lanePoly κ) step τ an).m i).value.natDegree ≤ D + κ - 1 := by
  refine ⟨fun i => ?_, fun k => ?_, fun k => ?_, fun i => ?_⟩ <;> simp only [outOf]
  · exact sumVal_degree hD (Lin.Low.total _ fun _ => low_xBit hτ an _ _ _) (fun h => mask_degree hτ _ (.inr h)) _
  · exact add_degree ((pub_degree _).trans hD)
      (sumVal_degree hD (Lin.Low.total _ fun _ => low_rBit hτ an _ _ _) (fun h => mask_degree hτ _ (.inr h)) _)
  · exact sumVal_degree hD (low_eLin hτ an step k) (fun h => mask_degree hτ _ (.inr h)) _
  · exact toShow_degree (low_mLin hD hτ an i)
end Outputs

attribute [local irreducible] opens in
/-- **Degrees.** -/
theorem degrees : Degrees := by
  intro κ B D A τ hD hτ
  unfold groups
  refine Circ.Results.all (P := fun o : Out κ (Polynomial Fq) => (∀ i, (o.xi i).natDegree ≤ D) ∧ (∀ k, (o.x k).natDegree ≤ D) ∧
    (∀ k, (o.e k).natDegree ≤ D) ∧ ∀ i, (o.m i).value.natDegree ≤ D + κ - 1) fun b => ?_
  unfold prepare
  exact prepareBy_results _ _ A _ fun an => outOf_degree hD (fun i hi => hτ _ (place_lt b.2 hi)) an _
end Circuit
end GyreHelped.Engine
