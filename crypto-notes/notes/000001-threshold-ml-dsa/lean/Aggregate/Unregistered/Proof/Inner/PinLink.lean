import Aggregate.Inner.Proof.TablesBase.Solve
import Aggregate.Unregistered.Statement.Inner.Step
open Aggregate.Circuit.Unregistered Aggregate.Iop.Decode

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step
open Aggregate.Circuit.Unregistered (lanePlane lanePlanes aCoef t1Coef lane31 wordAt)

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem mem_kept (M : Rm K) {g w h : ℕ} : (g, w, h) ∈ M.kept ↔
    (g < 4 ∧ w < (if g % 2 = 0 then 5 else 8) ∧ h < 2 ^ (M.le - M.hc)) ∧
      (if g < 2 then h * 2 ^ M.hc < 2 ^ M.lr else g = 3 ∧ h * 2 ^ M.hc * 8 < M.nclear) := by
  simp only [Rm.kept, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  refine and_congr ⟨?_, fun h => ⟨_, h.1, _, h.2.1, _, h.2.2, rfl, rfl, rfl⟩⟩ ?_
  · rintro ⟨_, h1, _, h2, _, h3, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3⟩
  · split_ifs <;> exact decide_eq_true_iff

theorem div_lt (M : Rm K) (hh : M.hc ≤ M.le) {e : ℕ} (he : e < 2 ^ M.le) :
    e / 2 ^ M.hc < 2 ^ (M.le - M.hc) :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_cancel' hh])

noncomputable def tabOf (M : Rm K) (T : Fin 2 → ℕ → ℕ → ℕ → K) (c : Tab K) : Tab K := fun col row =>
  if col < 2 ^ (M.kappa - 1) then c col row
  else match M.kept[col - 2 ^ (M.kappa - 1)]? with
    | some x => if row < 2 ^ (M.hc + 1) then
        T ⟨row % 2, Nat.mod_lt _ two_pos⟩ x.1 (x.2.2 * 2 ^ M.hc + row / 2) x.2.1 else 0
    | none => 0

theorem c3_tabOf (M : Rm K) (T : Fin 2 → ℕ → ℕ → ℕ → K) (c : Tab K) (π : Fin 2) (g e w : ℕ) :
    M.c3 (tabOf M T c) π g e w = if (g, w, e / 2 ^ M.hc) ∈ M.kept then T π g e w else 0 := by
  unfold Rm.c3
  split_ifs with h
  · have hπ := π.2
    have hm : e % 2 ^ M.hc < 2 ^ M.hc := Nat.mod_lt _ (by positivity)
    have e1 : (⟨(2 * (e % 2 ^ M.hc) + π) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = π :=
      Fin.ext (by simp only; omega)
    have e2 : e / 2 ^ M.hc * 2 ^ M.hc + (2 * (e % 2 ^ M.hc) + π) / 2 = e := by
      rw [show (2 * (e % 2 ^ M.hc) + π) / 2 = e % 2 ^ M.hc by omega, Nat.div_add_mod']
    unfold tabOf
    rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getElem?_idxOf h]
    simp only
    rw [if_pos (by rw [pow_succ]; omega), e1, e2]
  · rfl

theorem only_tabOf (M : Rm K) (T : Fin 2 → ℕ → ℕ → ℕ → K) {g : Group} {c : Tab K}
    (hi : (216 + 2 ^ (M.hc - M.n) - 1) / 2 ^ (M.hc - M.n) ≤ 2 ^ (M.kappa - 1)) (hc : On g M.ids₂ c) :
    only M.ids₂ (tabOf M T c) = c := by
  funext col row
  unfold only
  split_ifs with h
  · exact if_pos ((mem_range.1 h).trans_le hi)
  · exact (hc col row (Or.inl h)).symm

theorem on_tabOf (M : Rm K) (T : Fin 2 → ℕ → ℕ → ℕ → K) {g : Group} {c : Tab K}
    (hg : g.logMsg = M.hc + 1) (hc : On g M.ids₂ c) : On g (M.ids₂ ∪ M.ids₃) (tabOf M T c) := by
  intro col row h
  unfold tabOf
  by_cases h1 : col < 2 ^ (M.kappa - 1)
  · rw [if_pos h1]
    exact hc col row (h.imp (fun h h' => h (mem_union_left _ h')) id)
  · rw [if_neg h1]
    split
    · rename_i x hx
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hx
      rcases h with h | h
      · exact absurd (mem_union_right _ (mem_Ico.2 ⟨by omega, by omega⟩)) h
      · rw [hg] at h; exact if_neg (by omega)
    · rfl

theorem factors_old {k0 m : ℕ} (h : m < 28) (h13 : m ≠ 13) : factors k0 m = Inner.factors k0 m :=
  (if_neg h13).trans (if_pos h)

theorem factors_none {k0 m : ℕ} (h : m = 13 ∨ 52 ≤ m ∨ (k0 ≠ 0 ∧ 28 ≤ m)) : factors k0 m = [] := by
  unfold factors
  split_ifs <;> first | rfl | omega

theorem factors_new {p h : ℕ} (hp : p < 6) (hh : h < 4) : factors 0 (28 + 4 * p + h) =
    (List.range (lanePlanes p)).map fun e => (512 + lanePlane p h e, e) := by
  rw [factors, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (28 + 4 * p + h - 28) / 4 = p by omega, show (28 + 4 * p + h - 28) % 4 = h by omega]

theorem old_col : ∀ k0 < 2, ∀ m < 28, ∀ f ∈ Inner.factors k0 m, f.1 < 472 := by decide

theorem factors_col {k0 m : ℕ} (hk : k0 < 2) : ∀ f ∈ factors k0 m, f.1 < 472 ∨ 512 ≤ f.1 := by
  intro f hf
  unfold factors at hf
  split_ifs at hf with c1 c2 c3
  · simp at hf
  · exact Or.inl (old_col k0 hk m c2 f hf)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hf
    exact Or.inr (Nat.le_add_right _ _)
  · simp at hf

section Links
variable {M : Rm K} {a b : Tab K} {π : Fin 2}

theorem link_nil {k0 ρ : ℕ} (h : ρ / 64 = 13 ∨ 52 ≤ ρ / 64 ∨ (k0 ≠ 0 ∧ 28 ≤ ρ / 64)) :
    M.linkVec a b π k0 ρ = fun _ => 0 := by
  funext t
  simp only [Rm.linkVec, factors_none h, List.map_nil, List.sum_nil]

theorem link_le (ρ t : ℕ) : M.linkVec a b π 1 ρ t ≤ M.linkVec a b π 0 ρ t := by
  by_cases h : ρ / 64 = 13 ∨ 28 ≤ ρ / 64
  · rw [link_nil (by omega)]; exact Nat.zero_le _
  · unfold Rm.linkVec
    rw [factors_old (by omega) (by omega), factors_old (by omega) (by omega)]
    exact factors_le (fun x => M.rootVec a b π x (ρ % 64) t) _

theorem plane_eq (j x u : ℕ) : plane (blk (sigOf (slots M.β M.n M.lr0 a) j)) x u =
    if planeBit M.β M.n M.lr0 a j x u then 1 else 0 := by
  have hi : 4 * (u % 16) + x % 4 < 64 := by omega
  simp only [plane, blk, sigOf, Function.comp, slots, planeBit, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, add_assoc]
  split_ifs with h
  · rw [h]; rfl
  · rw [Bool.eq_false_iff.2 h]; rfl

theorem root_low {e : ℕ → ℕ → F π}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = e j h) {x : ℕ} (hx : x < 256)
    (u : ℕ) : inF π (M.rootVec a b π x u) = ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, e i.1 i.2 *
      (plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) x (64 * i.2 + u) : F π) := by
  unfold Rm.rootVec
  simp only [if_pos hx]
  rw [inF_sum, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [inF_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [inF_ite, plane_eq, ← he j (mem_range.1 hj) h (mem_range.1 hh)]
  split_ifs
  · simp [Rm.value]
  · simp

theorem ls_field {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {m u : ℕ}
    (hm : m < 19) (h13 : m ≠ 13) (hu : u < 64) : inF π (M.linkVec a b π 0 (u + 64 * m)) =
      V.ls M.n (sigOf (slots M.β M.n M.lr0 a)) m u + inF π (M.linkVec a b π 1 (u + 64 * m)) := by
  have d : (u + 64 * m) / 64 = m := by omega
  have r : (u + 64 * m) % 64 = u := by omega
  have hk : ∀ k0 < 2, inF π (M.linkVec a b π k0 (u + 64 * m)) =
      ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, V.e M.n i.1 i.2 * ((((Inner.factors k0 m).map fun f => 2 ^ f.2 *
        plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) f.1 (64 * i.2 + u)).sum : ℤ) : F π) := by
    intro k0 hk0
    unfold Rm.linkVec
    rw [d, r, factors_old (by omega) h13, inF_list π fun x => M.rootVec a b π x u]
    exact list_swap _ _ (fun (i : ℕ × ℕ) x =>
      plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) x (64 * i.2 + u))
      (fun x => inF π (M.rootVec a b π x u)) _
      fun f hf => root_low he (factors_low k0 hk0 m hm f hf) u
  rw [hk 0 two_pos, hk 1 one_lt_two, ValsA.ls, ← sum_product', ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← seg_eq _ hm]
  push_cast
  ring

theorem c2Bit_only {key u pl : ℕ} (hp : pl < 216) :
    c2Bit M.β M.n M.hc (only M.ids₂ b) π key u pl ↔ c2Bit M.β M.n M.hc b π key u pl := by
  have hc : pl / 2 ^ (M.hc - M.n) ∈ M.ids₂ := by
    have h0 : 0 < 2 ^ (M.hc - M.n) := by positivity
    refine mem_range.2 ?_
    rw [show 216 + 2 ^ (M.hc - M.n) - 1 = 215 + 2 ^ (M.hc - M.n) by omega, Nat.add_div_right _ h0]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  simp only [c2Bit, only, if_pos hc]

theorem lk_field {B : ValsB (F π)} (hk : ∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) {v u : ℕ}
    (hv : v < 9) (hu : u < 64) : inF π (M.linkVec a b π 0 (u + 64 * (19 + v))) =
      B.lk M.n (fInt M.β M.n M.hc (only M.ids₂ b) π) u v +
        inF π (M.linkVec a b π 1 (u + 64 * (19 + v))) := by
  have d : (u + 64 * (19 + v)) / 64 = 19 + v := by omega
  have r : (u + 64 * (19 + v)) % 64 = u := by omega
  have f1 : factors 1 (19 + v) = [] := by interval_cases v <;> rfl
  have f0 : factors 0 (19 + v) = (List.range 23).map fun i => (256 + 24 * v + i, 0 + i) := by
    interval_cases v <;> rfl
  unfold Rm.linkVec
  rw [d, r, f1, f0, inF_list π fun x => M.rootVec a b π x u,
    inF_list π fun x => M.rootVec a b π x u, List.map_nil, List.sum_nil, add_zero, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ValsB.lk]
  simp only [Function.comp, zero_add, fInt, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  unfold Rm.rootVec
  simp only [if_neg (show ¬ 256 + 24 * v + i < 256 by omega), if_pos (show 256 + 24 * v + i < 512 by omega)]
  rw [inF_sum, mul_sum]
  refine sum_congr rfl fun key hkey => ?_
  rw [inF_ite, show 256 + 24 * v + i - 256 = 24 * v + i by omega, ← hk key (mem_range.1 hkey)]
  by_cases hb : c2Bit M.β M.n M.hc b π key u (24 * v + i)
  · rw [if_pos hb, if_pos ((c2Bit_only (by omega)).2 hb)]
    simp [Rm.value, mul_comm]
  · rw [if_neg hb, if_neg fun h => hb ((c2Bit_only (by omega)).1 h)]
    simp

theorem lane_coef (j k : ℕ) {p u : ℕ} (hp : p < 6) (hu : u < 256) :
    ∑ e ∈ range (lanePlanes p), (if laneBit M.β M.n M.lr0 a j k (lanePlane p (u / 64) e) (u % 64) then 2 ^ e else 0) =
      if p < 5 then aCoef (slots M.β M.n M.lr0 a j) k p u else t1Coef (slots M.β M.n M.lr0 a j) k u := by
  have hi : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have key : ∀ e y t, t < 128 → (if laneBit M.β M.n M.lr0 a j k (t + 128 * y) (u % 64) then 2 ^ e else 0) =
      ((slots M.β M.n M.lr0 a j (wordAt (lane31 k y t))).getLsbD (u % 64)).toNat * 2 ^ e := by
    intro e y t ht
    simp only [laneBit, slots, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      show (t + 128 * y) / 128 = y by omega, show (t + 128 * y) % 128 = t by omega]
    split_ifs with h
    · rw [h]; simp
    · rw [Bool.eq_false_iff.2 h]; simp
  unfold lanePlanes lanePlane aCoef t1Coef planes t1At
  by_cases c : p < 5
  · simp only [if_pos c]
    refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    by_cases c4 : p < 4
    · simp only [if_pos c4]; exact key e _ _ (by omega)
    · simp only [if_neg c4, if_pos (show p = 4 by omega)]; exact key e _ _ (by omega)
  · simp only [if_neg c, if_neg (show ¬ p < 4 by omega), if_neg (show ¬ p = 4 by omega)]
    refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    by_cases c4 : e < 4
    · simp only [if_pos c4]; exact key e _ _ (by omega)
    · simp only [if_neg c4]; exact key e _ _ (by omega)

theorem la_field {V : ValsA (F π)} (ha : ∀ x < 2 ^ (M.n + 3), M.value b π (M.wa + x) = ea V M.n x) {p u : ℕ}
    (hp : p < 6) (hu : u < 256) : inF π (M.linkVec a b π 0 (u + 64 * (28 + 4 * p))) =
      la V M.n (onF π) (slots M.β M.n M.lr0 a) p u := by
  have d : (u + 64 * (28 + 4 * p)) / 64 = 28 + 4 * p + u / 64 := by omega
  have r : (u + 64 * (28 + 4 * p)) % 64 = u % 64 := by omega
  unfold Rm.linkVec
  rw [d, r, factors_new hp (by omega), inF_list π fun x => M.rootVec a b π x (u % 64), List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, la]
  simp only [Function.comp]
  unfold Rm.rootVec
  simp only [if_neg (show ∀ {x}, ¬ 512 + x < 256 by omega), if_neg (show ∀ {x}, ¬ 512 + x < 512 by omega),
    Nat.add_sub_cancel_left]
  by_cases h0 : π = 0
  · have h1 : onF π = 1 := by simp [onF, h0]
    simp only [if_pos h0, h1, one_mul, inF_sum, inF_ite, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [sum_comm, show (8 : ℕ) = 6 + 2 from rfl, sum_range_add, sum_eq_zero (s := range 2), add_zero]
    · refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [← lane_coef j k hp hu, Nat.cast_sum, mul_sum, ← ha _ (by rw [pow_add]; omega)]
      refine sum_congr rfl fun e _ => ?_
      split_ifs
      · simp [Rm.value, mul_comm]
      · simp
    · intro k hk
      have hk' := mem_range.1 hk
      have := ha (8 * j + (6 + k)) (by rw [pow_add]; omega)
      rw [ea, if_neg (by omega)] at this
      refine sum_eq_zero fun e _ => ?_
      split_ifs
      · exact mul_eq_zero_of_right _ this
      · exact mul_zero _
  · have h1 : onF π = 0 := by
      fin_cases π
      · exact absurd rfl h0
      · simp [onF]
    simp only [if_neg h0, h1, zero_mul, inF_zero, mul_zero, sum_const_zero]

theorem link_congr {b' : Tab K} (hτ : M.tau b π = M.tau b' π) (ho : only M.ids₂ b = only M.ids₂ b') {k0 : ℕ}
    (hk : k0 < 2) (ρ : ℕ) : M.linkVec a b π k0 ρ = M.linkVec a b' π k0 ρ := by
  funext t
  unfold Rm.linkVec
  refine congrArg _ (List.map_congr_left fun f hf => congrArg _ ?_)
  have := factors_col hk f hf
  unfold Rm.rootVec
  rw [hτ]
  split_ifs
  · rfl
  · refine sum_congr rfl fun key _ => if_congr ?_ rfl rfl
    have hp : f.1 - 256 < 216 := by omega
    refine (c2Bit_only (b := b) hp).symm.trans ?_
    rw [ho]
    exact c2Bit_only (b := b') hp
  · rfl
  · rfl

theorem lane_weight : ∀ p < 6, ∀ h < 4, ((factors 0 (28 + 4 * p + h)).map fun f => 2 ^ f.2).sum < 2 ^ 23 := by
  decide +kernel

theorem link_width (hM : M.Ok) {u : ℕ} (hτ : ∀ ρ < 2 ^ M.lr, M.tau b π ρ u ≤ prime π) (ρ : ℕ) :
    M.linkVec a b π 0 ρ u - M.linkVec a b π 1 ρ u < prime π * 2 ^ (M.n + 26) := by
  have hq := prime_pos π
  have hr : ∀ y, M.rootVec a b π y (ρ % 64) u ≤ 2 ^ M.n * (8 * prime π) := by
    intro y
    have b1 := hM.blocks.1.2
    have b2 := hM.blocks.2.1.2
    have b3 := hM.blocks.2.2.1.2
    rw [pow_add] at b1 b3
    unfold Rm.rootVec
    split_ifs
    · refine (sum_le_card_nsmul _ _ (8 * prime π) fun j hj => ?_).trans (by simp)
      refine (sum_le_card_nsmul _ _ (prime π) fun h hh => ?_).trans (by simp; omega)
      have := mem_range.1 hj
      have := mem_range.1 hh
      split_ifs
      · exact hτ _ (by omega)
      · exact Nat.zero_le _
    · refine (sum_le_card_nsmul _ _ (8 * prime π) fun j hj => ?_).trans (by simp)
      have := mem_range.1 hj
      split_ifs
      · exact (hτ _ (by omega)).trans (by omega)
      · exact Nat.zero_le _
    · refine (sum_le_card_nsmul _ _ (8 * prime π) fun j hj => ?_).trans (by simp)
      refine (sum_le_card_nsmul _ _ (prime π) fun h hh => ?_).trans (by simp)
      have := mem_range.1 hj
      have := mem_range.1 hh
      split_ifs
      · exact hτ _ (by omega)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hB : 0 < 2 ^ M.n * (8 * prime π) := by positivity
  have e : 2 ^ 23 * (2 ^ M.n * (8 * prime π)) = prime π * 2 ^ (M.n + 26) := by ring
  by_cases h : ρ / 64 = 13 ∨ 52 ≤ ρ / 64
  · rw [link_nil (k0 := 0) (by omega), Nat.zero_sub]; positivity
  by_cases h28 : ρ / 64 < 28
  · unfold Rm.linkVec
    rw [factors_old h28 (by omega), factors_old h28 (by omega)]
    exact (net_lt _ hB hr h28).trans_eq e
  · refine (Nat.sub_le _ _).trans_lt ((Prog.list_le (fun x => M.rootVec a b π x (ρ % 64) u) hr _).trans_lt ?_)
    have := lane_weight ((ρ / 64 - 28) / 4) (by omega) ((ρ / 64 - 28) % 4) (by omega)
    rw [show 28 + 4 * ((ρ / 64 - 28) / 4) + (ρ / 64 - 28) % 4 = ρ / 64 by omega] at this
    exact (Nat.mul_lt_mul_of_lt_of_le this le_rfl hB).trans_eq e

end Links

end Aggregate.Iop.Inner.Any.Pin
