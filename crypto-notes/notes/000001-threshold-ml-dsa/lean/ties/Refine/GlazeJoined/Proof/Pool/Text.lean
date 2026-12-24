import Refine.GlazeJoined.Statement.PoolCalls
/-! # Facts on the text of a pool: its rounds are the model's, and the pads cancel -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Finset
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Steps)
open _root_.Glaze.Game.Joined.OnEngine (Request Fresh)
open _root_.Moulin (Fp)

theorem form_add (a b : Moulin.Engine.Form) : (∀ x, (a + b).1 x = a.1 x + b.1 x) ∧ (a + b).2 = a.2 + b.2 := ⟨fun _ => rfl, rfl⟩
theorem form_smul (c : Fp) (a : Moulin.Engine.Form) : (∀ x, (c • a).1 x = c * a.1 x) ∧ (c • a).2 = c * a.2 := ⟨fun _ => rfl, rfl⟩
def shareL (h : Holder) : Moulin.Engine.Form →ₗ[Fp] Fp where
  toFun := h.share
  map_add' a b := by
    cases h with
    | coordinator => simp [Holder.share]
    | party σ least => cases least <;> simp only [Holder.share, Moulin.Engine.Form.on, form_add, add_mul, sum_add_distrib,
        if_true, Bool.false_eq_true, if_false] <;> ring
  map_smul' c a := by
    cases h with
    | coordinator => simp [Holder.share]
    | party σ least => cases least <;> simp only [Holder.share, Moulin.Engine.Form.on, form_smul, smul_eq_mul,
        RingHom.id_apply, mul_add, mul_sum, mul_assoc, if_true, Bool.false_eq_true, if_false, mul_zero]
theorem getD_range {α : Type} (f : ℕ → α) (d : α) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem walk_model (r : Request) (G : Moulin.Engine.Setup) {ω : Type} (read : Seen → ω) (h : Holder) (c) (ls : List (List (Fresh × ℕ))) (t) (seen : List Seen) :
    extended (walk r read h c ls t seen.flatten) =
      Runs.walk read h (fun _ => .OpenedValue) (fun out => out.held.map h.share) (r.rounds (G := G) c ls t) seen := by
  induction ls generalizing t seen with
  | cons l ls ih =>
    simp only [walk, extended, Request.rounds, Runs.walk]
    congr 1; funext y
    rw [← ih, List.flatten_append, List.flatten_singleton]
  | nil =>
    have A : r.A = 4 * r.G := rfl
    have held (i : ℕ) (hi : i < 2 * r.A) : ((r.held c t).map h.share).getD i 0 =
        h.share (if i % 2 = 0 then (r.wires c t (i / 2)).E r.n r.far r.w else -(r.wires c t (i / 2)).x .mask) := by
      rw [Request.held, List.map_map, getD_range _ _ hi]; rfl
    simp only [walk, extended, Request.rounds, Runs.walk, List.map_nil, List.length_map, List.length_range, List.zip_nil_left, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    congr 1; funext _; congr 1; funext lam; congr 1
    · rw [Request.links, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hk := List.mem_range.1 hk
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, held _ (by simp only [Fin.val_ofNat]; omega), Function.comp]
      show _ = shareL h _
      rw [map_sub, map_sum, if_neg (by omega), show (2 * (4 * (k / 4) + (Fin.ofNat 4 k).val) + 1) / 2 = k by simp only [Fin.val_ofNat]; omega,
        add_comm, sub_eq_add_neg, ← map_neg]
      refine congrArg₂ (· + ·) (sum_congr rfl fun p hp => ?_) rfl
      have := mem_range.1 hp
      rw [getD_range _ _ (by omega), held _ (by omega), if_pos (by omega), map_smul, Nat.mul_div_cancel_left _ two_pos]; rfl
    · funext sums
      congr 3
      conv_rhs => rw [Request.held, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      split_ifs with e
      · rw [getD_range _ _ (by omega), held _ (by omega), if_pos (by omega), Function.comp, if_pos e, Nat.mul_div_cancel_left _ two_pos]
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, held _ (by simp only [Fin.val_ofNat]; omega), if_neg (by omega),
          Function.comp, if_neg e, show (2 * (4 * (i / 8) + (Fin.ofNat 4 (i / 2)).val) + 1) / 2 = i / 2 by simp only [Fin.val_ofNat]; omega]
theorem asModel' : AsModel := by
  intro r G ω read mine o h
  unfold run Request.program
  split_ifs
  · rw [← walk_model r G read h _ _ _ [first r (cells r o)], List.flatten_singleton]
  · rfl

/-- A sum over pairs of values that change sign with the order is zero. -/
theorem pairs_cancel (s : List ℕ) (hn : s.Nodup) (v : ℕ → ℕ → Fp) (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i j = -v j i) :
    (s.map fun i => ((s.erase i).map (v i)).sum).sum = 0 := by
  have e (i : ℕ) : ((s.erase i).map (v i)).sum = ∑ j ∈ s.toFinset.erase i, v i j := by
    rw [← List.sum_toFinset _ (hn.erase i)]; congr 1; ext x; simp [hn.mem_erase_iff]
  simp only [e]
  rw [← List.sum_toFinset _ hn, sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx _ q => ?_) (fun x hx => ?_) fun _ _ => rfl
  all_goals simp only [mem_sigma, mem_erase, List.mem_toFinset] at hx ⊢
  · rw [hv _ hx.1 _ hx.2.2 hx.2.1.symm, neg_add_cancel]
  · exact hx.2.1 (congrArg Sigma.fst q)
  · exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩
theorem mapM_some {α β : Type} [Inhabited β] (f : α → Option β) (l : List α) (y : List β) (h : l.mapM f = some y) : y = l.map fun a => (f a).getD default := by
  induction l generalizing y with
  | nil => simpa using h.symm
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, z, hz, rfl⟩ := h
    rw [List.map_cons, hb, ← ih z hz]; rfl
theorem cancels' : Cancels := by
  intro H a sid m e mu x hn h
  let d (i j : ℕ) := Glaze.drawF (Glaze.stream H "glaze-joined/pads" [(m i).key.pairs[j]!, sid, Glaze.two (min i j), Glaze.two (max i j)]) (8 * a.quartets) 0
  let v (n i j : ℕ) : Fp := ((d i j).map fun y (n : ℕ) => if i < j then y.1.getD n 0 else -y.1.getD n 0).getD default n
  have zero (n : ℕ) : (a.set.map fun i => ((a.set.erase i).map (v n i)).sum).sum = 0 := pairs_cancel _ hn _ fun i hi j hj ne => by
    have : d i j = d j i := by simp only [d, (h i hi).2.1 j hj, min_comm i, max_comm i]
    simp only [v, this]
    cases d j i with
    | none => simp [default]
    | some y => by_cases q : i < j <;> simp [q, show j < i ↔ ¬ i < j by omega]
  have each (i : ℕ) (hi : i ∈ a.set) : x i = ((e i).mapIdx fun k u => u + ((a.set.erase i).map (v (8 * (k / 4) + k % 4) i)).sum,
      (mu i).mapIdx fun g u (j : Fin 4) => u j + ((a.set.erase i).map (v (8 * g + 4 + j) i)).sum) := by
    obtain ⟨h1, -, -, -, h5⟩ := h i hi
    simp only [Member.padded, h1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h5
    obtain ⟨y, hy, q⟩ := h5
    rw [← q, mapM_some _ _ _ hy]
    simp only [Pi.list_sum_apply, List.map_map]; rfl
  constructor
  · intro k
    by_cases hk : k < 4 * a.quartets
    · rw [List.map_congr_left fun i hi => show (x i).1.getD k 0 = (e i).getD k 0 + ((a.set.erase i).map (v (8 * (k / 4) + k % 4) i)).sum by
        have := (h i hi).2.2.1
        rw [each i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (this ▸ hk)], List.sum_map_add, zero, add_zero]
    · exact congrArg List.sum (List.map_congr_left fun i hi => by
        have := (h i hi).2.2.1
        rw [each i hi, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)])
  · intro g
    by_cases hg : g < a.quartets
    · funext j
      simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
      rw [List.map_congr_left fun i hi => show (x i).2.getD g 0 j = (mu i).getD g 0 j + ((a.set.erase i).map (v (8 * g + 4 + j) i)).sum by
        have := (h i hi).2.2.2.1
        rw [each i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (this ▸ hg)], List.sum_map_add, zero, add_zero]
    · exact congrArg List.sum (List.map_congr_left fun i hi => by
        have := (h i hi).2.2.2.1
        rw [each i hi, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)])

end Refine.GlazeJoined.Pooled
