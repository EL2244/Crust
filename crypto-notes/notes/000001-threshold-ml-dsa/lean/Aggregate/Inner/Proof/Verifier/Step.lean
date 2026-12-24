import Aggregate.Inner.Statement.Step
open Aggregate.Iop.Decode

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner

namespace Step

theorem cast_prime (π : Fin 2) : ((prime π : ℕ) : F π) = 0 := by
  rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]

theorem inF_congr (π : Fin 2) {u v : ℕ → ℕ} (h : ∀ t < 9, u t = v t) : inF π u = inF π v :=
  sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]

theorem inF_add (π : Fin 2) (u v : ℕ → ℕ) : inF π (fun t => u t + v t) = inF π u + inF π v := by
  simp only [inF, Nat.cast_add, add_mul, sum_add_distrib]

theorem inF_mul (π : Fin 2) (c : ℕ) (v : ℕ → ℕ) : inF π (fun t => c * v t) = c * inF π v := by
  simp only [inF, Nat.cast_mul, mul_assoc, mul_sum]

theorem inF_zero (π : Fin 2) : inF π (fun _ => 0) = 0 := by simp [inF]

theorem inF_sum {ι : Type} (π : Fin 2) (S : Finset ι) (v : ι → ℕ → ℕ) :
    inF π (fun t => ∑ i ∈ S, v i t) = ∑ i ∈ S, inF π (v i) := by
  simp only [inF, Nat.cast_sum, sum_mul]
  exact sum_comm

theorem inF_ite (π : Fin 2) (p : Prop) [Decidable p] (v : ℕ → ℕ) :
    inF π (fun t => if p then v t else 0) = if p then inF π v else 0 := by
  split_ifs
  · rfl
  · exact inF_zero π

theorem inF_one (π : Fin 2) (p : Prop) [Decidable p] :
    inF π (fun t => if p ∧ t = 0 then 1 else 0) = if p then 1 else 0 := by
  by_cases h : p
  · unfold inF
    rw [sum_eq_single 0 (fun t _ ht => by simp [ht]) (by simp)]
    simp [h]
  · simp [h, inF]

theorem inF_list (π : Fin 2) (g : ℕ → ℕ → ℕ) : ∀ L : List (ℕ × ℕ),
    inF π (fun t => (L.map fun f => 2 ^ f.2 * g f.1 t).sum) =
      (L.map fun f => 2 ^ f.2 * inF π (g f.1)).sum
  | [] => inF_zero π
  | f :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [inF_add, inF_mul, inF_list π g L, Nat.cast_pow, Nat.cast_ofNat]

theorem list_swap {R ι : Type} [CommRing R] (S : Finset ι) (w : ι → R) (p : ι → ℕ → ℤ)
    (r : ℕ → R) : ∀ L : List (ℕ × ℕ), (∀ f ∈ L, r f.1 = ∑ i ∈ S, w i * (p i f.1 : R)) →
    (L.map fun f => 2 ^ f.2 * r f.1).sum =
      ∑ i ∈ S, w i * (((L.map fun f => 2 ^ f.2 * p i f.1).sum : ℤ) : R)
  | [], _ => by simp
  | f :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [list_swap S w p r L fun f hf => h f (List.mem_cons_of_mem _ hf), h f List.mem_cons_self,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem factors_none {k0 m : ℕ} (h : 28 ≤ m) : factors k0 m = [] := by
  unfold factors
  simp only
  split_ifs <;> first | rfl | omega

theorem factors_low : ∀ k0 < 2, ∀ m < 19, ∀ f ∈ factors k0 m, f.1 < 256 := by decide

theorem seg_eq (L : ℕ → BitVec 64) {m : ℕ} (hm : m < 19) (u : ℕ) :
    seg L m u + ((factors 1 m).map fun f => 2 ^ f.2 * plane L f.1 u).sum =
      ((factors 0 m).map fun f => 2 ^ f.2 * plane L f.1 u).sum := by
  interval_cases m <;>
    simp [seg, factors, loD, hiD, hc, yv, bits, sum_range_succ,
      List.range_succ] <;> ring

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {M : Rm K} {a b : Tab K} {π : Fin 2}

theorem row_field {ρ : ℕ} (h : M.RowTrue a b π ρ) :
    inF π (M.ltVec b π ρ) + inF π (M.linkVec a b π 0 ρ) + (if ρ = M.one then 1 else 0) =
      M.value b π ρ + inF π (M.linkVec a b π 1 ρ) := by
  have := inF_congr π h
  rw [inF_add, inF_add, inF_add, inF_add, inF_mul, cast_prime, zero_mul, add_zero, inF_one] at this
  exact this

theorem link_none {k0 ρ : ℕ} (h : 64 * 28 ≤ ρ) : inF π (M.linkVec a b π k0 ρ) = 0 := by
  unfold Rm.linkVec
  rw [factors_none (by omega)]
  exact inF_zero π

theorem runs {t : Items K} (h : M.Rows t a b) (π : Fin 2) : M.Runs t b π := by
  refine ⟨fun ρ hρ h28 => ?_, (h π).2.1, (h π).2.2.1⟩
  have := row_field ((h π).1 ρ hρ)
  rw [link_none h28, link_none h28, add_zero, add_zero] at this
  exact this.symm

theorem link_row (hM : M.Ok) {ρ : ℕ} (hρ : ρ < 64 * 28) (h : M.RowTrue a b π ρ) :
    M.value b π ρ + inF π (M.linkVec a b π 1 ρ) = inF π (M.linkVec a b π 0 ρ) := by
  have h0 : inF π (M.ltVec b π ρ) = 0 := by
    refine (inF_congr π fun t _ => ?_).trans (inF_zero π)
    exact sum_eq_zero fun i hi => by rw [hM.bare.2 ρ (Or.inl hρ) i (mem_range.1 hi)]
  have h1 : ρ ≠ M.one := by have := hM.bare.1; omega
  have := row_field h
  rw [h0, if_neg h1, zero_add, add_zero] at this
  exact this.symm

theorem plane_eq (j x u : ℕ) : plane (blk (slots M.β M.n M.lr0 a j)) x u =
    if planeBit M.β M.n M.lr0 a j x u then 1 else 0 := by
  have hi : 4 * (u % 16) + x % 4 < 64 := by omega
  simp only [plane, blk, slots, planeBit, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, add_assoc]
  split_ifs with h
  · rw [h]; rfl
  · rw [Bool.eq_false_iff.2 h]; rfl

theorem root_low {e : ℕ → ℕ → F π}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = e j h) {x : ℕ} (hx : x < 256)
    (u : ℕ) : inF π (M.rootVec a b π x u) = ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, e i.1 i.2 *
      (plane (blk (slots M.β M.n M.lr0 a i.1)) x (64 * i.2 + u) : F π) := by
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

theorem ls_eq (hM : M.Ok) {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {m u : ℕ}
    (hm : m < 19) (hu : u < 64) (h : M.RowTrue a b π (u + 64 * m)) :
    M.value b π (u + 64 * m) = V.ls M.n (slots M.β M.n M.lr0 a) m u := by
  have h1 := link_row hM (by omega) h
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
  rw [hk 0 two_pos, hk 1 one_lt_two] at h1
  rw [eq_sub_of_add_eq h1, ← sum_sub_distrib, ValsA.ls, sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  rw [← seg_eq _ hm]
  push_cast
  ring

theorem c2Bit_only (h6 : 6 ≤ M.n) (h1 : M.n ≤ M.hc) (h2 : M.hc ≤ M.n + 4) {key u pl : ℕ}
    (hk : key < 2 ^ M.n) (hu : u < 64) (hp : pl < 224) :
    c2Bit M.β M.n M.hc (only M.ids₂ b) π key u pl ↔ c2Bit M.β M.n M.hc b π key u pl := by
  have hw : (pl % 16 * 64 + u) * (2 ^ M.n / 64) + key / 64 < 2 ^ M.hc * 2 ^ (M.n + 4 - M.hc) := by
    obtain ⟨k, hn⟩ := Nat.exists_eq_add_of_le h6
    have e1 : 2 ^ M.n = 64 * 2 ^ k := by rw [hn, pow_add]; norm_num
    have e2 : 2 ^ M.hc * 2 ^ (M.n + 4 - M.hc) = 1024 * 2 ^ k := by
      rw [← pow_add, show M.hc + (M.n + 4 - M.hc) = 10 + k by omega, pow_add]; norm_num
    rw [e2, e1, Nat.mul_div_cancel_left _ (by norm_num)]
    have : key / 64 < 2 ^ k := Nat.div_lt_of_lt_mul (e1 ▸ hk)
    have : pl % 16 * 64 + u ≤ 1023 := by omega
    nlinarith
  have hc : pl / 16 * 2 ^ (M.n + 4 - M.hc) +
      ((pl % 16 * 64 + u) * (2 ^ M.n / 64) + key / 64) / 2 ^ M.hc ∈ M.ids₂ := by
    have := Nat.div_lt_of_lt_mul hw
    have h13 : pl / 16 ≤ 13 := by omega
    have := Nat.mul_le_mul_right (2 ^ (M.n + 4 - M.hc)) h13
    exact mem_range.2 (by omega)
  simp only [c2Bit, only, if_pos hc]

theorem lk_eq (hM : M.Ok) (h6 : 6 ≤ M.n) (h1 : M.n ≤ M.hc) (h2 : M.hc ≤ M.n + 4)
    {B : ValsB (F π)} (hk : ∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) {v u : ℕ}
    (hv : v < 9) (hu : u < 64) (h : M.RowTrue a b π (u + 64 * (19 + v))) :
    M.value b π (u + 64 * (19 + v)) = B.lk M.n (fInt M.β M.n M.hc (only M.ids₂ b) π) u v := by
  have h0 := link_row hM (by omega) h
  have d : (u + 64 * (19 + v)) / 64 = 19 + v := by omega
  have r : (u + 64 * (19 + v)) % 64 = u := by omega
  have f1 : factors 1 (19 + v) = [] := by interval_cases v <;> rfl
  have f0 : factors 0 (19 + v) = (List.range 23).map fun i => (256 + 24 * v + i, 0 + i) := by
    interval_cases v <;> rfl
  unfold Rm.linkVec at h0
  rw [d, r, f1, f0, inF_list π fun x => M.rootVec a b π x u,
    inF_list π fun x => M.rootVec a b π x u, List.map_nil, List.sum_nil, add_zero, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h0
  rw [h0, ValsB.lk]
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

theorem limb_zero (h : ℕ) : limb M.β 0 h = 0 := by simp [limb, wordNat, bit]

theorem ehat_eq {l : Decode.InnerStmt} (hbm : M.bm = l.bm) (hC : M.Count) {t : Items K} (h : M.Rows t a b)
    {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {key : ℕ}
    (hk : key < 2 ^ M.n) : M.ehatValue b π key = V.ehat M.n l key := by
  have hw := (h π).2.2.2 key hk
  unfold ValsA.ehat Rm.ehatValue readF
  rw [← hbm]
  by_cases hb : key ∈ M.bm
  · have hs : M.slotOf key < 2 ^ M.n := by
      have : (M.bm.filter (· < key)).card < M.bm.card :=
        card_lt_card (filter_ssubset.2 ⟨key, hb, lt_irrefl _⟩)
      have h1 := hC.1
      have h2 := hC.2
      unfold Rm.slotOf
      omega
    have := he _ hs 0 (by norm_num)
    rw [if_pos hb, show l.slot key = M.slotOf key by rw [InnerStmt.slot, Rm.slotOf, hbm]]
    simp only [ValsA.e, mul_zero, pow_zero, mul_one, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun u hu => ?_
    rw [hw (u / 2) (by have := mem_range.1 hu; omega), if_pos hb]
    rfl
  · rw [if_neg hb]
    refine sum_eq_zero fun u hu => ?_
    rw [hw (u / 2) (by have := mem_range.1 hu; omega), if_neg hb, limb_zero]
    simp

end Step

open Aggregate.Iop.Inner.Step in
theorem step_checks : StepStmt := by
  intro K _ _ M l nq t a b hM h6 h1 h2 hbm hC hT h π
  obtain ⟨hE, hK, c1, c2, c3, c4⟩ := hT t b π (runs h π)
  have hlr : 2 ^ 11 ≤ 2 ^ M.lr := Nat.pow_le_pow_right two_pos hM.sizes.1
  exact ⟨c1 _ fun m hm u hu => ls_eq hM hE hm hu ((h π).1 _ (by omega)), c2,
    c3 fun key hk => ehat_eq hbm hC h hE hk,
    c4 _ fun v hv u hu => lk_eq hM h6 h1 h2 hK hv hu ((h π).1 _ (by omega))⟩

end Aggregate.Iop.Inner
