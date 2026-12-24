import Sponge.Mid
/-! Uniform bytes. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem pr_iff {α : Type} (d : Dist α) {p q : α → Prop} {i : DecidablePred p} {j : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    d.Pr (fun x => @decide (p x) (i x)) = d.Pr fun x => @decide (q x) (j x) :=
  E_congr _ fun x => congrArg ind (decide_eq_decide.2 (h x))
theorem unif_one {n : Nat} (i : Fin n) (v : Fin 256) (P : (Fin n → Fin 256) → Prop)
    (hP : ∀ u u', (∀ j, j ≠ i → u j = u' j) → P u → P u') :
    (unifT (Fin n → Fin 256)).Pr (fun u => decide (u i = v ∧ P u)) * 256 ≤ (unifT (Fin n → Fin 256)).Pr (fun u => decide (P u)) := by
  have e : ∀ w, (unifT (Fin n → Fin 256)).E (fun u => ind (decide (u i = w ∧ P u))) =
      (unifT (Fin n → Fin 256)).E (fun u => ind (decide (u i = v ∧ P u))) := fun w => by
    let s : Fin 256 → Fin 256 := fun x => if x = w then v else if x = v then w else x
    have s1 : ∀ x y, s x = s y → x = y := fun x y h => by simp only [s] at h; grind
    have s2 : ∀ x, s x = v ↔ x = w := fun x => by simp only [s]; grind
    rw [← E2E.PF.unifT_inj (fun (u : Fin n → Fin 256) j => if j = i then s (u j) else u j) (fun a b h => funext fun j => by
      have := congrFun h j
      by_cases c : j = i
      · simp only [c, if_true] at this; rw [c]; exact s1 _ _ this
      · simpa only [c, if_false] using this) (fun u => ind (decide (u i = v ∧ P u)))]
    refine E_congr _ fun u => congrArg ind (decide_eq_decide.2 ?_)
    simp only [if_true, s2]
    exact and_congr_right fun _ => ⟨hP _ _ fun j hj => by simp [hj], hP _ _ fun j hj => by simp [hj]⟩
  have a : lsum (MM.univ (Fin 256)) (fun w => (unifT (Fin n → Fin 256)).E fun u => ind (decide (u i = w ∧ P u))) =
      (unifT (Fin n → Fin 256)).E fun u => ind (decide (P u)) := by
    rw [← E_lsum]
    refine E_congr _ fun u => ?_
    rw [← lsum_ite_eq MM.nodup_univ (MM.mem_univ (u i)) fun _ => ind (decide (P u))]
    refine lsum_congr fun w _ => ?_
    by_cases c : u i = w <;> simp [c]
  rw [lsum_congr fun w _ => e w, lsum_const, show (MM.univ (Fin 256)).length = 256 from MM.card_fin 256, Rat.mul_comm] at a
  exact le_of_eq' a

theorem unif_agree {n : Nat} (I : List (Fin n × Fin 256)) (h : (I.map (·.1)).Nodup) :
    (unifT (Fin n → Fin 256)).Pr (fun u => decide (∀ c ∈ I, u c.1 = c.2)) * 256 ^ I.length ≤ 1 := by
  induction I with
  | nil => rw [List.length_nil, Rat.pow_zero, Rat.mul_one]; exact E_test_le_one _ (test_ind _)
  | cons c I ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have a := unif_one c.1 c.2 (fun u => ∀ c ∈ I, u c.1 = c.2) fun u u' e p d hd =>
      (e d.1 fun z => h.1 (z ▸ List.mem_map_of_mem hd)).symm.trans (p d hd)
    have b := Rat.mul_le_mul_of_nonneg_right a (Rat.pow_nonneg (n := I.length) (show (0 : Rat) ≤ 256 by decide))
    rw [pr_iff _ fun u => List.forall_mem_cons, List.length_cons, Rat.pow_succ, Rat.mul_comm _ 256, ← Rat.mul_assoc]
    refine Rat.le_trans b (Rat.le_trans (le_of_eq' (congrArg (· * _) (pr_iff _ fun _ => Iff.rfl))) (ih h.2))

theorem inner_over {b : Bytes} (h : b.length ≤ 168) (u : St) : inner (over b u) = inner u :=
  List.map_congr_left fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    simp only [List.getElem_drop, List.getElem_finRange, over]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))

theorem agree_on (l : List (Fin 200)) (h : l.Nodup) (y : St) :
    (unifT St).Pr (fun u => decide (∀ i ∈ l, u i = y i)) * 256 ^ l.length ≤ 1 := by
  have := unif_agree (l.map fun i => (i, y i)) (by rw [List.map_map]; simpa [Function.comp_def] using h)
  simpa only [List.forall_mem_map, List.length_map] using this

theorem inner_one (x : List (Fin 256)) : (unifT St).Pr (fun u => decide (inner u = x)) ≤ 1 / 2 ^ 256 := by
  by_cases c : ∃ y, inner y = x
  · obtain ⟨y, rfl⟩ := c
    have a := agree_on ((List.finRange 200).drop 168) ((List.nodup_finRange 200).sublist (List.drop_sublist ..)) y
    rw [show ((List.finRange 200).drop 168).length = 32 by simp, show (256 : Rat) ^ 32 = 2 ^ 256 by decide +kernel] at a
    have e : (unifT St).Pr (fun u => decide (inner u = inner y)) =
        (unifT St).Pr (fun u => decide (∀ i ∈ (List.finRange 200).drop 168, u i = y i)) :=
      E_congr _ fun u => congrArg ind (decide_eq_decide.2 List.map_inj_left)
    rw [e, Rat.div_def, Rat.one_mul]
    have p : (0 : Rat) < 2 ^ 256 := by decide +kernel
    have := Rat.mul_le_mul_of_nonneg_right a (inv_nonneg' (Rat.le_of_lt p))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p), Rat.mul_one, Rat.one_mul] at this
  · refine Rat.le_trans (le_of_eq' ((E_congr _ fun u => ?_).trans (E_zero _))) (by decide +kernel)
    exact congrArg ind (decide_eq_false fun e => c ⟨u, e⟩)

theorem inner_hit (S : List (List (Fin 256))) : (unifT St).Pr (fun u => decide (inner u ∈ S)) ≤ (S.length : Rat) / 2 ^ 256 := by
  refine Rat.le_trans (E_le_lsum_of_cover _ S (h := fun x u => ind (decide (inner u = x))) fun u _ => ?_) ?_
  · by_cases c : inner u ∈ S
    · have := le_lsum_of_mem (f := fun x => ind (decide (inner u = x))) (fun _ _ => ind_nonneg _) c
      simpa [c] using this
    · dsimp only; rw [decide_eq_false c]; exact lsum_nonneg fun _ _ => ind_nonneg _
  · refine Rat.le_trans (lsum_le fun x _ => inner_one x) (le_of_eq' ?_)
    rw [lsum_const, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem over_hit {b : Bytes} (h : b.length ≤ 200) (y : St) :
    (unifT St).Pr (fun u => decide (over b u = y)) * 256 ^ 200 ≤ 256 ^ b.length := by
  have a := agree_on ((List.finRange 200).drop b.length) ((List.nodup_finRange 200).sublist (List.drop_sublist ..)) y
  have c : (unifT St).Pr (fun u => decide (over b u = y)) ≤
      (unifT St).Pr (fun u => decide (∀ i ∈ (List.finRange 200).drop b.length, u i = y i)) := E_mono _ fun u => by
    dsimp only
    by_cases e : over b u = y
    · rw [decide_eq_true e, decide_eq_true]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      rw [← e]
      simp only [List.getElem_drop, List.getElem_finRange, over]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
      exact (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))).symm
    · rw [decide_eq_false e]; exact ind_nonneg _
  rw [List.length_drop, List.length_finRange] at a
  have e : (256 : Rat) ^ 200 = 256 ^ (200 - b.length) * 256 ^ b.length := by rw [← pow_add', Nat.sub_add_cancel h]
  have p : ∀ k, (0 : Rat) ≤ 256 ^ k := fun k => Rat.pow_nonneg (by decide)
  have a' := Rat.mul_le_mul_of_nonneg_right a (p b.length)
  have c' := Rat.mul_le_mul_of_nonneg_right c (Rat.mul_nonneg (p (200 - b.length)) (p b.length))
  rw [e]
  rw [Rat.one_mul, Rat.mul_assoc] at a'
  exact Rat.le_trans c' a'

/-- The chunk that holds a byte. -/
def chunkOf (c : XQ × Fin 256) : XQ := (c.1.1, c.1.2.1, c.1.2.2 / 64)
theorem byteAt_eq (O : XQ → Y) (c : XQ × Fin 256) : byteAt O c.1 = O (chunkOf c) (.ofNat 64 (c.1.2.2 % 64)) := rfl

theorem filter_split {α : Type} (l : List α) {p q r : α → Bool} (h : ∀ x, (p x && q x) = false ∧ r x = (p x || q x)) :
    (l.filter p).length + (l.filter q).length = (l.filter r).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := h x
    simp only [List.filter_cons]
    cases e : p x <;> cases e' : q x <;> simp_all <;> omega

/-- What needs given values at distinct bytes of the oracles. -/
theorem lazy_bytes {α : Type} (C : List (XQ × Fin 256)) (h : (C.map (·.1)).Nodup) (T : Orc α) (g : α → Rat) {κ : Rat} (hκ : 0 ≤ κ)
    (hT : ∀ O, (under O T).E g ≤ if ∀ c ∈ C, byteAt O c.1 = c.2 then κ else 0) :
    (T.run (lazy (MM.univ Y)) []).E (fun r => g r.1) * 256 ^ C.length ≤ κ := by
  have ne : MM.univ Y ≠ [] := E2E.PF.univ_ne
  have p : ∀ k, (0 : Rat) ≤ 256 ^ k := fun k => Rat.pow_nonneg (by decide)
  have top : ∀ τ (v : Rat), (∀ O : XQ → Y, (∀ x y, look τ x = some y → O x = y) → (under O T).E g ≤ v) →
      (T.run (lazy (MM.univ Y)) τ).E (fun r => g r.1) ≤ v := fun τ v hv => by
    have := Orc.lazy_le_of_under ne T (.ret () : Orc Unit) τ g (fun _ => v) fun O hO => by
      rw [Orc.under_ret]; exact hv O hO
    simpa [Prog.run] using this
  have key : ∀ n τ, (C.filter fun c => look τ (chunkOf c) = none).length = n →
      (T.run (lazy (MM.univ Y)) τ).E (fun r => g r.1) * 256 ^ n ≤ κ := fun n => by
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro τ hn
    cases e : C.filter fun c => look τ (chunkOf c) = none with
    | nil =>
      rw [e] at hn; cases hn
      rw [List.length_nil, Rat.pow_zero, Rat.mul_one]
      exact top τ κ fun O _ => Rat.le_trans (hT O) (by split; exact Rat.le_refl; exact hκ)
    | cons c₀ l =>
      have m : c₀ ∈ C.filter fun c => look τ (chunkOf c) = none := e ▸ List.mem_cons_self
      have x0 : look τ (chunkOf c₀) = none := by simpa using (List.mem_filter.1 m).2
      let D := C.filter fun c => chunkOf c₀ = chunkOf c
      let R := C.filter fun c => chunkOf c₀ ≠ chunkOf c ∧ look τ (chunkOf c) = none
      have len : D.length + R.length = n := by
        rw [← hn]
        exact filter_split C fun c => by
          by_cases z : chunkOf c₀ = chunkOf c
          · simp [← z, x0]
          · simp [z]
      have pos : 0 < D.length := List.length_pos_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 m).1, by simp⟩)
      have ag := unif_agree (D.map fun c => (Fin.ofNat 64 (c.1.2.2 % 64), c.2)) (by
        rw [List.map_map]
        refine MM.nodup_map_of_injOn _ ((MM.nodup_of_map _ h).filter _) fun a ha b hb z => ?_
        refine MM.injOn_of_nodup_map _ h a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1 ?_
        have u := (of_decide_eq_true (List.mem_filter.1 ha).2).symm.trans (of_decide_eq_true (List.mem_filter.1 hb).2)
        have z := congrArg Fin.val z
        obtain ⟨⟨_, _, _⟩, _⟩ := a
        obtain ⟨⟨_, _, _⟩, _⟩ := b
        simp only [chunkOf, Prod.mk.injEq, Function.comp, Fin.val_ofNat] at u z ⊢
        exact ⟨u.1, u.2.1, by omega⟩)
      rw [List.length_map] at ag
      have one : ∀ y, (T.run (lazy (MM.univ Y)) ((chunkOf c₀, y) :: τ)).E (fun r => g r.1) * 256 ^ R.length ≤
          κ * ind (decide (∀ c ∈ D.map fun c => (Fin.ofNat 64 (c.1.2.2 % 64), c.2), y c.1 = c.2)) := fun y => by
        by_cases z : ∀ c ∈ D.map fun c => (Fin.ofNat 64 (c.1.2.2 % 64), c.2), y c.1 = c.2
        · rw [@decide_eq_true _ (_) z, ind_true, Rat.mul_one]
          refine ih _ (by omega) _ (congrArg List.length (List.filter_congr fun c _ => ?_))
          by_cases w : chunkOf c₀ = chunkOf c <;> simp [look, w]
        · rw [@decide_eq_false _ (_) z, ind_false, Rat.mul_zero]
          have := Rat.mul_le_mul_of_nonneg_right (top ((chunkOf c₀, y) :: τ) 0 fun O hO => by
            have k := hT O
            rwa [if_neg fun a => z (List.forall_mem_map.2 fun c hc => by
              rw [← a c (List.mem_filter.1 hc).1, byteAt_eq, ← of_decide_eq_true (List.mem_filter.1 hc).2,
                hO _ y (by simp [look])])] at k) (p R.length)
          rwa [Rat.zero_mul] at this
      have b := E_mono (unif (MM.univ Y)) one
      rw [E_mul_right, E_mul_left] at b
      rw [run_lazy_presample ne T τ (chunkOf c₀), E_lazy_none x0, ← len, Nat.add_comm, pow_add', ← Rat.mul_assoc]
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b (p _)) ?_
      rw [Rat.mul_assoc]
      have := Rat.mul_le_mul_of_nonneg_left ag hκ
      rw [Rat.mul_one] at this
      refine Rat.le_trans (le_of_eq' ?_) this
      unfold Dist.Pr E2E.unifT
      generalize unif (MM.univ Y) = d
      congr 2
      exact E_congr _ fun x => congrArg ind (decide_eq_decide.2 Iff.rfl)
  exact key _ [] (congrArg List.length (List.filter_eq_self.2 fun _ _ => rfl))
end Threshold.Sponge
