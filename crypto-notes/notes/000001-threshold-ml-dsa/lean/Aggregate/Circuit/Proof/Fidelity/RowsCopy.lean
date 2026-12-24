import Aggregate.Circuit.Proof.Fidelity.PathRound
import Aggregate.Circuit.Proof.Fidelity.RowsAlgTwo
import Aggregate.Circuit.Proof.Fidelity.RowsSums

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

section Pure
variable {E : Type} [Field E]

theorem sum_columns (A B : ℕ → E) (w : ℕ × ℕ → E) (kw : List (ℕ × ℕ)) :
    ∑ i ∈ range 16, A i * ((kw.filter fun k => k.1 % 16 = i).map fun k => B (k.1 / 16) * w k).sum =
      (kw.map fun k => A (k.1 % 16) * B (k.1 / 16) * w k).sum := by
  induction kw with
  | nil => simp
  | cons k kw ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← sum_ite_eq_of_mem (range 16) (k.1 % 16)
      (fun i => A i * B (k.1 / 16) * w k) (mem_range.2 (Nat.mod_lt _ (by norm_num))), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : k.1 % 16 = i <;> simp [h, mul_add, mul_assoc]

theorem sum_places (F : ℕ → E) (w : ℕ × ℕ → E) (n : ℕ) (kw : List (ℕ × ℕ)) (h : ∀ k ∈ kw, k.1 < n) :
    ∑ j ∈ range n, F j * (kw.map fun k => if k.1 = j then w k else 0).sum =
      (kw.map fun k => F k.1 * w k).sum := by
  induction kw with
  | nil => simp
  | cons k kw ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [h k List.mem_cons_self]

end Pure

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem spec_copyHalf (z lo hi : List (Lc R)) (x : List (Lc R) × List (ℕ × ℕ)) :
    Spec X σ (copyHalf X.O z lo hi x) fun c => 4 ≤ z.length → TabV φ σ lo 16 (eqv 4 (vals φ σ z)) →
      TabV φ σ hi (2 ^ (z.length - 4)) (eqv (z.length - 4) fun k => vals φ σ z (4 + k)) →
      val φ σ c = ∑ j ∈ range (2 ^ z.length), eqv z.length (vals φ σ z) j * (vals φ σ x.1 j +
        (x.2.map fun k => if k.1 = j then algebraMap K E (X.wd k.2) else 0).sum) := by
  unfold copyHalf
  refine (spec_need _).bind fun _ => (V.dot φ _ _).bind fun sk => (Paths.spec_foldList _ z).bind fun y =>
    .pure fun _ hy hsk hn h4 hlo hhi => ?_
  simp only [List.all_eq_true, decide_eq_true_eq, hhi.1] at hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h4
  rw [hm, Nat.add_sub_cancel_left] at hn hhi
  have hy' : val φ σ y = ∑ j ∈ range (2 ^ z.length), eqv z.length (vals φ σ z) j * vals φ σ x.1 j := by
    rw [val, hy.2, map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [map_mul, V.map_eqv_evs, V.map_evs, V.vals_append, V.vals_take, if_pos (mem_range.1 hj),
      V.vals_replicate_nil]
    split_ifs with h
    · rfl
    · rw [V.vals_past φ (by have := mem_range.1 hj; rw [List.length_take] at h; omega)]
  rw [V.val_add, hy', hsk.2, hlo.1]
  simp only [mul_add, sum_add_distrib]
  congr 1
  rw [sum_places _ _ _ _ fun k hk => by have := (hn k hk).2; rw [hm, pow_add]; omega,
    List.map_congr_left (g := fun k => eqv 4 (vals φ σ z) (k.1 % 16) * vals φ σ hi (k.1 / 16) *
      algebraMap K E (X.wd k.2)) fun k hk => by
      rw [hhi.2 _ (hn k hk).2, ← eqv_blocks 4 m _ _ (x := k.1 % 16) (Nat.mod_lt _ (by norm_num)), ← hm]
      exact congrArg (eqv _ _ · * _) (Nat.div_add_mod _ 16).symm, ← sum_columns]
  refine sum_congr rfl fun i hi' => ?_
  rw [hlo.2 i (mem_range.1 hi'), V.vals_map_range, if_pos (mem_range.1 hi'), V.val_sum, List.map_map]
  exact congrArg (_ * List.sum ·) (List.map_congr_left fun k _ => V.val_scale_ck φ _ _)

variable [Algebra (ZMod 2) K] {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem clear_split (t : Items K) (π : Fin 2) (j : ℕ) {kw : List (ℕ × ℕ)}
    (h : kw.map (fun x => (x.1, X.wd x.2)) = M.kw.map fun x => (x.1, x.2 π)) :
    algebraMap K E (M.clearWord t π j) = algebraMap K E ({ M with kw := [] }.clearWord t π j) +
      (kw.map fun k => if k.1 = j then algebraMap K E (X.wd k.2) else 0).sum := by
  have e := congrArg (List.map fun y : ℕ × K => if y.1 = j then y.2 else 0) h
  rw [List.map_map, List.map_map] at e
  have e' : M.clearWord t π j = { M with kw := [] }.clearWord t π j +
      (kw.map fun k => if k.1 = j then X.wd k.2 else 0).sum := by
    unfold Rm.clearWord
    rw [List.map_nil, List.sum_nil, add_zero]
    exact congrArg (_ + List.sum ·) e.symm
  rw [e', map_add, map_list_sum, List.map_map]
  exact congrArg (_ + List.sum ·) (List.map_congr_left fun k _ => by
    by_cases c : k.1 = j <;> simp [c])

theorem copy_ok (hW : Words X M kw0 kw1) (hw : WeightsOk X φ σ M kw0 kw1) :
    CopyOk X φ σ M kw0 kw1 := by
  intro zeta c0 c1
  unfold copyClaim
  refine (V.eqTabs φ _).bind fun ez => (V.eqWires φ _).bind fun hi =>
    (spec_each _ _ _ fun x _ => spec_copyHalf (φ := φ) _ _ hi x).bind fun v => (V.lerp φ _ _ _).bind fun cv =>
    (V.eqWiresP φ 3 zeta).bind fun ww => (hw 3 _ _).bind fun wc =>
    .pure fun h1 hwc hww hcv hv hhi hez t u hζ h0 h1' => ?_
  have h4 : 4 ≤ M.lclear := hW.2.2.2.2
  have hz : ∀ k < M.lclear, vals φ σ (toList M.lclear zeta) k = u ^ 2 ^ k := fun k hk => by
    rw [V.vals_toList φ _ hk, hζ k hk.le]
  have hl : (toList (shapeOf M kw0 kw1).lclear zeta).length = M.lclear := V.length_toList _ _
  have hlo := hez.2 0 (by rw [hez.1, hl]; omega)
  rw [hl, mul_zero, Nat.sub_zero, min_eq_left h4] at hlo
  simp only [zero_add] at hlo
  rw [List.length_drop, V.vals_drop'] at hhi
  rcases hv with _ | @⟨_, a, _, _, ha, _ | @⟨_, b, _, _, hb, _ | _⟩⟩
  replace ha := ha (hl ▸ h4) hlo hhi
  replace hb := hb (hl ▸ h4) hlo hhi
  rw [hl] at ha hb
  have he : pv φ σ (fun k => if 3 + k < M.lclear then zeta (3 + k) else []) =
      fun k => if 3 + k < M.lclear then u ^ 2 ^ (3 + k) else 0 := funext fun k => by
    simp only [pv]
    split_ifs with h
    · exact hζ _ h.le
    · exact V.val_nil φ
  refine shows_onC3 φ ⟨hwc.1, fun i hi' => (hwc.2 i hi').trans (region_congr he (fun k hk => ?_) hi')⟩
    (lists_k64 φ hW h1) (hζ _ le_rfl) (fun k _ => congrFun he k) ?_
  · exact (hww.2 k hk).trans (V.eqv_congr (fun j hj => hζ j (by omega)) k)
  · rw [hcv]
    change val φ σ a + pv φ σ zeta M.lclear * (val φ σ a + val φ σ b) = _
    rw [ha, hb, hζ _ le_rfl, extHalves, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [clear_split t 0 j hW.2.1, clear_split t 1 j hW.2.2.1, ← h0 j hj, ← h1' j hj]
    simp only [shapeOf]
    rw [V.eqv_congr (q := fun k => u ^ 2 ^ k) hz j, V.vals_eq_pv, V.vals_eq_pv]
    ring

end Aggregate.Iop.Fidelity.Rows
