import Refine.Frazil.Proof.Honest.Team
/-! # The points of a response give e + μ + c s₁ -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Polynomial Desk
open frazil.profile (Profile)
open Common (Bytes Vec)

theorem mapM_map_some {α β : Type} (f : α → Option β) (g : α → β) : ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_map_some f g fun x hx => h x (by simp [hx])]; rfl

/-- The weight of lane a is 1 at this lane and 0 at the others. -/
theorem lane_shares {p : Profile} (h : Listed p) (S : ℕ) {a b : ℕ} (ha : a < lanes p) (hb : b < lanes p) :
    Shares pointQ (-(b + 1 : ℕ)) (lanes p - 1) S (laneWeight p a) (if a = b then 1 else 0) := by
  have := h.lanes_le
  refine ⟨∏ o ∈ (Finset.range (lanes p)).erase a, (X + C ((o + 1 : ℕ) : Fq)) * C (Ring.inverse ((o : Fq) - a)), ?_, ?_, fun j _ => ?_⟩
  · refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun o _ => ?_).trans ?_
    · exact (natDegree_mul_C_le _ _).trans (natDegree_X_add_C _).le
    · rw [Finset.card_erase_of_mem (Finset.mem_range.2 ha), Finset.card_range, smul_eq_mul, mul_one]
  · simp only [eval_prod, eval_mul, eval_add, eval_X, eval_C]
    split_ifs with c
    · subst c
      refine Finset.prod_eq_one fun o ho => ?_
      have ho := Finset.mem_erase.1 ho
      have u : IsUnit ((o : Fq) - a) := Rings.isUnit_sub_q (by have := Finset.mem_range.1 ho.2; unfold q; omega) (by unfold q; omega) ho.1
      rw [show -((a + 1 : ℕ) : Fq) + ((o + 1 : ℕ) : Fq) = (o : Fq) - a by push_cast; ring, Ring.mul_inverse_cancel _ u]
    · exact Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨Ne.symm c, Finset.mem_range.2 hb⟩) (by rw [neg_add_cancel, zero_mul])
  · simp only [eval_prod, eval_mul, eval_add, eval_X, eval_C, laneWeight]
theorem lane_term {p : Profile} (h : Listed p) {S f a b : ℕ} (ha : a < lanes p) (hb : b < lanes p) {y : ℕ → Fq} {v : Fq}
    (hy : Shares pointQ (-(a + 1 : ℕ)) f S y v) :
    Shares pointQ (-(b + 1 : ℕ)) (lanes p - 1 + f) S (fun j => laneWeight p a j * y j) (if a = b then v else 0) := by
  obtain ⟨g, h1, h2, h3⟩ := hy
  refine ((lane_shares h S ha hb).mul (v' := g.eval (-((b + 1 : ℕ) : Fq))) ⟨g, h1, rfl, h3⟩).congr (fun _ _ => rfl) ?_
  split_ifs with c
  · rw [one_mul, ← c, h2]
  · rw [zero_mul]
/-- The sum over a bundle of values in their lanes gives the value of place i at its lane. -/
theorem bundle_shares {p : Profile} (h : Listed p) {S f : ℕ} {y : ℕ → Vec 5 Fq} {v : Vec 5 Fq}
    (hy : ∀ i : Fin (5 * 256), Shares pointQ (-(i.val % lanes p + 1 : ℕ)) f S (y · i) (v i)) (i : Fin (5 * 256)) :
    Shares pointQ (-(i.val % lanes p + 1 : ℕ)) (lanes p - 1 + f) S
      (fun j => ∑ k : Fin (5 * 256) with k.val / lanes p = i.val / lanes p, laneWeight p (k.val % lanes p) j * y j k) (v i) := by
  have pos : 0 < lanes p := by have := h.lanes_le; omega
  refine (Shares.sum _ fun k _ => lane_term h (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (hy k)).congr (fun _ _ => rfl) ?_
  rw [Finset.sum_eq_single i (fun k hk ne => if_neg fun c => ne (Fin.ext ?_)) (fun c => absurd (by simp) c), if_pos rfl]
  rw [← Nat.div_add_mod k.val (lanes p), (Finset.mem_filter.1 hk).2, c, Nat.div_add_mod]
theorem scale_shares {π : ℕ → Fq} {z : Fq} {S f : ℕ} {y : ℕ → Vec 5 Fq} {v : Vec 5 Fq} (hy : ∀ i, Shares π z f S (y · i) (v i))
    (c : Fin 256 → ℤ) (i : Fin (5 * 256)) : Shares π z f S (fun j => Common.scale c (y j) i) (Common.scale c v i) := by
  simp only [Common.scale, Common.ringMul]
  exact Shares.sum _ fun _ _ => (hy _).mul_left _

theorem response_holds {g all S s d o} (h : Team g all S s d o) (μ : ℕ → Vec 5 Fq) (M s₁ e : Vec 5 Fq) (c : Fin 256 → ℤ)
    (hμ : ∀ i : Fin (5 * 256), Shares pointQ (-(i.val % lanes g.profile + 1 : ℕ)) g.profile.f.val S (μ · i) (M i))
    (hs : ∀ l < lanes g.profile, ∀ i, Shares pointQ (-(l + 1 : ℕ)) g.profile.f.val S (fun j => lanePoints (s j).share l i) (s₁ i)) :
    let p := g.profile; let κ := lanes p
    let Z j := respond κ (laneWeight p · j) (lanePoints (s j).share)
      (fun t => ∑ i : Fin (5 * 256) with i.val / κ = t, laneWeight p (i.val % κ) j * μ j i) c
    let z := e + M + Common.scale c s₁
    response p S ((rising S).map fun j => pack 23 ((List.range (bundles p)).map fun t => (Z j t).val)) e =
      if Common.size (Common.centred z) < 2 ^ 21 then some z else none := by
  intro p κ Z z
  have row := h.row.1
  have pos : 0 < κ := lt_of_lt_of_le two_pos row.lanes_le.1
  have read : ((rising S).zip ((rising S).map fun j => pack 23 ((List.range (bundles p)).map fun t => (Z j t).val))).mapM
      (fun x => (unpackQ (bundles p) x.2).map (x.1, ·)) = some ((rising S).map fun j => (j, (List.range (bundles p)).map fun t => (Z j t).val)) := by
    rw [show ∀ (l : List ℕ) (f : ℕ → Bytes), l.zip (l.map f) = l.map fun j => (j, f j) from fun l f => by induction l <;> simp [*],
      List.mapM_map]
    refine mapM_map_some _ _ fun j _ => ?_
    have := Batch.Proof.Codes.unpackQ_pack (l := (List.range (bundles p)).map fun t => (Z j t).val) fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt _
    rw [List.length_map, List.length_range] at this
    simp [this]
  have ez : (fun i : Fin (5 * 256) => e i + (((rising S).map fun j => (j, (List.range (bundles p)).map fun t => (Z j t).val)).map fun x =>
      weight pointQ (-(i.val % lanes p + 1 : ℕ)) S x.1 * ((x.2[i.val / lanes p]! : ℕ) : Fq)).sum) = z := by
    funext i
    have lt : i.val / κ < bundles p := by
      exact (Nat.div_lt_iff_lt_mul pos).2 (lt_of_lt_of_le i.isLt (row.bundles_le.2.2.1.trans_eq (Nat.mul_comm _ _)))
    have deg : κ - 1 + g.profile.f.val ≤ 2 * g.profile.f.val := by
      have : κ = g.profile.f.val + 1 := row.lanes_eq
      omega
    have a := (bundle_shares row hμ i).add (bundle_shares row (y := fun j k => Common.scale c (lanePoints (s j).share (k.val % κ)) k)
      (v := Common.scale c s₁) (fun k => scale_shares (hs _ (Nat.mod_lt _ pos)) c k) i)
    have := h.value (apartQ row (s := 0) (by omega)) deg a
    rw [List.map_map, sum_rising, show z i = e i + (M i + Common.scale c s₁ i) by simp only [z, Pi.add_apply, add_assoc], ← this]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Function.comp_apply]
    rw [getElem!_pos _ _ (by simpa using lt), List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val]
    rfl
  unfold response
  rw [read]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ez]

end Refine.Frazil.Honest
