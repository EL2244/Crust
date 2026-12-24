import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Inner.Proof.Verifier.Step
open Aggregate.Iop.Decode

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Prog

open Aggregate.Iop.Inner.Step Aggregate.Iop.Inner.Rm

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem mem_kept (M : Rm K) {g w h : ℕ} : (g, w, h) ∈ M.kept ↔
    (g < 4 ∧ w < (if g % 2 = 0 then 5 else 8) ∧ h < 2 ^ (M.le - M.hc)) ∧
      (if g < 2 then h * 2 ^ M.hc < 2 ^ M.lr
        else if g = 2 then h * 2 ^ M.hc < 2 ^ M.n else h * 2 ^ M.hc * 8 < M.nclear) := by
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
    (hi : 14 * 2 ^ (M.n + 4 - M.hc) ≤ 2 ^ (M.kappa - 1)) (hc : On g M.ids₂ c) :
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

section Links
variable {M : Rm K} {a b : Tab K} {π : Fin 2}

theorem ls_field {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {m u : ℕ}
    (hm : m < 19) (hu : u < 64) : inF π (M.linkVec a b π 0 (u + 64 * m)) =
      V.ls M.n (slots M.β M.n M.lr0 a) m u + inF π (M.linkVec a b π 1 (u + 64 * m)) := by
  have d : (u + 64 * m) / 64 = m := by omega
  have r : (u + 64 * m) % 64 = u := by omega
  have hk : ∀ k0 < 2, inF π (M.linkVec a b π k0 (u + 64 * m)) =
      ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, V.e M.n i.1 i.2 * ((((factors k0 m).map fun f => 2 ^ f.2 *
        plane (blk (slots M.β M.n M.lr0 a i.1)) f.1 (64 * i.2 + u)).sum : ℤ) : F π) := by
    intro k0 hk0
    unfold Rm.linkVec
    rw [d, r, inF_list π fun x => M.rootVec a b π x u]
    exact list_swap _ _ (fun (i : ℕ × ℕ) x =>
      plane (blk (slots M.β M.n M.lr0 a i.1)) x (64 * i.2 + u))
      (fun x => inF π (M.rootVec a b π x u)) _
      fun f hf => root_low he (factors_low k0 hk0 m hm f hf) u
  rw [hk 0 two_pos, hk 1 one_lt_two, ValsA.ls, ← sum_product', ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← seg_eq _ hm]
  push_cast
  ring

theorem lk_field (h6 : 6 ≤ M.n) (h1 : M.n ≤ M.hc) (h2 : M.hc ≤ M.n + 4)
    {B : ValsB (F π)} (hk : ∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) {v u : ℕ}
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
  simp only [if_neg (show ¬ 256 + 24 * v + i < 256 by omega)]
  rw [inF_sum, mul_sum]
  refine sum_congr rfl fun key hkey => ?_
  rw [inF_ite, show 256 + 24 * v + i - 256 = 24 * v + i by omega, ← hk key (mem_range.1 hkey)]
  by_cases hb : c2Bit M.β M.n M.hc b π key u (24 * v + i)
  · rw [if_pos hb, if_pos ((c2Bit_only h6 h1 h2 (mem_range.1 hkey) hu (by omega)).2 hb)]
    simp [Rm.value, mul_comm]
  · rw [if_neg hb, if_neg fun h => hb ((c2Bit_only h6 h1 h2 (mem_range.1 hkey) hu (by omega)).1 h)]
    simp

theorem factors_col : ∀ k0 < 2, ∀ m < 28, ∀ f ∈ factors k0 m, f.1 < 480 := by decide

theorem link_congr (h6 : 6 ≤ M.n) (h1 : M.n ≤ M.hc) (h2 : M.hc ≤ M.n + 4) {b' : Tab K}
    (hτ : M.tau b π = M.tau b' π) (ho : only M.ids₂ b = only M.ids₂ b') {k0 : ℕ} (hk : k0 < 2)
    (ρ : ℕ) : M.linkVec a b π k0 ρ = M.linkVec a b' π k0 ρ := by
  funext t
  unfold Rm.linkVec
  rcases lt_or_ge (ρ / 64) 28 with h | h
  · refine congrArg _ (List.map_congr_left fun f hf => congrArg _ ?_)
    have := factors_col k0 hk _ h f hf
    unfold Rm.rootVec
    rw [hτ]
    split_ifs
    · rfl
    · refine sum_congr rfl fun key hkey => if_congr ?_ rfl rfl
      have hu : ρ % 64 < 64 := Nat.mod_lt _ (by norm_num)
      have hp : f.1 - 256 < 224 := by omega
      refine (c2Bit_only (b := b) h6 h1 h2 (mem_range.1 hkey) hu hp).symm.trans ?_
      rw [ho]
      exact c2Bit_only (b := b') h6 h1 h2 (mem_range.1 hkey) hu hp
  · simp only [factors_none h, List.map_nil]

end Links

theorem digit_get {B : ℕ} (hB : 0 < B) : ∀ (t m : ℕ) (k : ℕ → ℕ), (∀ u, k u < B) → t < m →
    (∑ u ∈ range m, B ^ u * k u) / B ^ t % B = k t
  | t, m + 1, k, hk, ht => by
    have e : ∑ u ∈ range (m + 1), B ^ u * k u = k 0 + B * ∑ u ∈ range m, B ^ u * k (u + 1) := by
      rw [sum_range_succ', mul_sum, pow_zero, one_mul, add_comm]
      exact congrArg _ (sum_congr rfl fun u _ => by ring)
    rw [e]
    cases t with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hk 0)]
    | succ t =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hk 0), zero_add]
      exact digit_get hB t m (fun u => k (u + 1)) (fun u => hk _) (by omega)

theorem field_get (k : ℕ → ℕ) (hk : ∀ t, k t < 2 ^ 40) {t : ℕ} (ht : t < 9) :
    (∑ u ∈ range 9, 2 ^ (40 * u) * k u) / 2 ^ (40 * t) % 2 ^ 40 = k t := by
  simp only [pow_mul]
  exact digit_get (by positivity) t 9 k hk ht

end Aggregate.Iop.Inner.Prog
