import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpLimb
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

/-- Column j + 3 of t + (x + y B + z B^2) b + (m + n B + o B^2) P. -/
def col (t b P : ℕ → ℕ) (x y z m n o j : ℕ) : ℕ :=
  t (j + 3) + x * b (j + 3) + m * P (j + 3) + y * b (j + 2) + n * P (j + 2) + z * b (j + 1) + o * P (j + 1)

theorem col_sum {t b P : ℕ → ℕ} {N : ℕ} (ht : ∀ i, N ≤ i → t i = 0) (hb : ∀ i, N ≤ i → b i = 0)
    (hP : ∀ i, N ≤ i → P i = 0) {x y z m n o c0 c1 c2 : ℕ}
    (e0 : c0 * 2 ^ 29 = t 0 + x * b 0 + m * P 0)
    (e1 : c1 * 2 ^ 29 = t 1 + c0 + x * b 1 + m * P 1 + y * b 0 + n * P 0)
    (e2 : c2 * 2 ^ 29 = t 2 + c1 + x * b 2 + m * P 2 + y * b 1 + n * P 1 + z * b 0 + o * P 0) :
    (val29 (col t b P x y z m n o) N + c2) * 2 ^ 87 = val29 t N
      + (x + y * 2 ^ 29 + z * 2 ^ 58) * val29 b N + (m + n * 2 ^ 29 + o * 2 ^ 58) * val29 P N := by
  have k (f : ℕ → ℕ) (hf : ∀ i, N ≤ i → f i = 0) :
      val29 f N = f 0 + 2 ^ 29 * val29 (fun j => f (j + 1)) N ∧
      val29 (fun j => f (j + 1)) N = f 1 + 2 ^ 29 * val29 (fun j => f (j + 2)) N ∧
      val29 (fun j => f (j + 2)) N = f 2 + 2 ^ 29 * val29 (fun j => f (j + 3)) N :=
    ⟨val29_peel (hf _ le_rfl), val29_peel (f := fun j => f (j + 1)) (hf _ (by omega)),
      val29_peel (f := fun j => f (j + 2)) (hf _ (by omega))⟩
  obtain ⟨t0, t1, t2⟩ := k t ht
  obtain ⟨b0, b1, b2⟩ := k b hb
  obtain ⟨p0, p1, p2⟩ := k P hP
  unfold col
  simp only [val29_add, val29_mul]
  rw [t0, t1, t2, b0, p0]
  zify at *
  linear_combination (exp := 1) e0 + 2 ^ 29 * e1 + 2 ^ 58 * e2 - (x + y * 2 ^ 29) * 2 ^ 29 * b1
    - x * 2 ^ 58 * b2 - (m + n * 2 ^ 29) * 2 ^ 29 * p1 - m * 2 ^ 58 * p2

theorem redc29 {t m ni p0 c : ℕ} (h : (ni * p0 + 1) % 2 ^ 29 = 0) (hm : m = t % 2 ^ 29 * ni % 2 ^ 29)
    (hc : c = (t + m * p0) / 2 ^ 29) : c * 2 ^ 29 = t + m * p0 := by
  have h1 : m ≡ t * ni [MOD 2 ^ 29] := hm ▸ (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
  have h2 : t + m * p0 ≡ t * (ni * p0 + 1) [MOD 2 ^ 29] := by
    rw [show t * (ni * p0 + 1) = t + t * ni * p0 by ring]; exact (h1.mul_right _).add_left _
  have h3 : t * (ni * p0 + 1) ≡ t * 0 [MOD 2 ^ 29] := Nat.ModEq.mul_left _ h
  exact hc ▸ Nat.div_mul_cancel (Nat.modEq_zero_iff_dvd.1 (h2.trans h3))

theorem usucc (i n : Usize) (h : i.val < n.val) : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by
  step as ⟨r, hr⟩
  exact hr

theorem shift_spec (K : ℕ) (t : Array U64 L) (P b : Array U32 L) (x m : Array U64 3#usize) (hP : Norm P)
    (hb : Norm b) (hx : ∀ i, g64 x i < 2 ^ 29) (hm : ∀ i, g64 m i < 2 ^ 29) (hL : 3 ≤ L.val)
    (ht : ∀ i, g64 t i ≤ K) (hK : K + 6 * 2 ^ 58 < 2 ^ 64) :
    fp.shift t P b x m ⦃ r => ∀ j, j + 3 < L.val → g64 r j ≤ K + 6 * 2 ^ 58 ∧ g64 r j =
      col (g64 t) (g32 b) (g32 P) (g64 x 0) (g64 x 1) (g64 x 2) (g64 m 0) (g64 m 1) (g64 m 2) j ⦄ := by
  unfold fp.shift fp.shift_loop
  apply loop.spec_decr_nat (fun (s : Array U64 L × Usize) => L.val - s.2.val)
    (fun s => 3 ≤ s.2.val ∧ s.2.val ≤ L.val ∧ (∀ j, s.2.val ≤ j + 3 → g64 s.1 j = g64 t j) ∧
      ∀ j, j + 3 < s.2.val → g64 s.1 j ≤ K + 6 * 2 ^ 58 ∧ g64 s.1 j =
      col (g64 t) (g32 b) (g32 P) (g64 x 0) (g64 x 1) (g64 x 2) (g64 m 0) (g64 m 1) (g64 m 2) j)
  · rintro ⟨r, j⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.shift_loop.body
    split
    · have hj : j.val < L.val := by scalar_tac
      have := ht j.val; have := h3 j.val (by omega)
      have := hx 0; have := hx 1; have := hx 2; have := hm 0; have := hm 1; have := hm 2
      step with idx64 as ⟨vi, hvi⟩
      step as ⟨vi1, hvi1⟩
      subst hvi1
      step with idx64 as ⟨vi2, hvi2⟩
      step with idx29 as ⟨vi3, hvi3, bvi3⟩
      step with up64 as ⟨vi4, hvi4⟩
      step with mul29 as ⟨vi5, hvi5, bvi5⟩
      step with add64 as ⟨vi6, hvi6⟩
      step with idx64 as ⟨vi7, hvi7⟩
      step with idx29 as ⟨vi8, hvi8, bvi8⟩
      step with up64 as ⟨vi9, hvi9⟩
      step with mul29 as ⟨vi10, hvi10, bvi10⟩
      step with add64 as ⟨vu, hvu⟩
      step with idx64 as ⟨vi11, hvi11⟩
      step as ⟨vi12, hvi12⟩
      step with idx29 as ⟨vi13, hvi13, bvi13⟩
      step with up64 as ⟨vi14, hvi14⟩
      step with mul29 as ⟨vi15, hvi15, bvi15⟩
      step with add64 as ⟨vi16, hvi16⟩
      step with idx64 as ⟨vi17, hvi17⟩
      step with idx29 as ⟨vi18, hvi18, bvi18⟩
      step with up64 as ⟨vi19, hvi19⟩
      step with mul29 as ⟨vi20, hvi20, bvi20⟩
      step with add64 as ⟨vv, hvv⟩
      step with idx64 as ⟨vi21, hvi21⟩
      step as ⟨vi22, hvi22⟩
      step with idx29 as ⟨vi23, hvi23, bvi23⟩
      step with up64 as ⟨vi24, hvi24⟩
      step with mul29 as ⟨vi25, hvi25, bvi25⟩
      step with add64 as ⟨vi26, hvi26⟩
      step with idx64 as ⟨vi27, hvi27⟩
      step with idx29 as ⟨vi28, hvi28, bvi28⟩
      step with up64 as ⟨vi29, hvi29⟩
      step with mul29 as ⟨vi30, hvi30, bvi30⟩
      step with add64 as ⟨vi31, hvi31⟩
      step as ⟨vi32, hvi32⟩
      step with upd64 as ⟨va, hva⟩
      step with usucc j L hj as ⟨vj1, hvj1⟩
      refine ⟨by omega, by omega, fun u hu => ?_, fun u hu => ?_, by omega⟩
      · rw [hva, if_neg (by omega)]; exact h3 u (by omega)
      · rw [hva]
        split_ifs with c
        · refine ⟨by omega, ?_⟩
          unfold col
          rw [show u + 3 = j.val by omega, show u + 2 = vi12.val by omega, show u + 1 = vi22.val by omega]
          simp only [*]
        · exact h4 u (by omega)
    · obtain e : j.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h4
  · exact ⟨by simp, by simpa using hL, fun _ _ => rfl, fun j hj => by simp at hj⟩

theorem g64_three (x y z : U64) (B : ℕ) (hx : x.val < B) (hy : y.val < B) (hz : z.val < B) (i : ℕ) :
    g64 (Array.make 3#usize [x, y, z]) i < B := by
  rcases i with _ | _ | _ | i
  exacts [hx, hy, hz, by rw [g64_of_le _ (by simp)]; omega]

set_option maxHeartbeats 1000000 in
theorem step_spec (K : ℕ) {P : Array U32 L} {ninv : U64} (hm : Mont P ninv p) (t : Array U64 L) (x y z : U64)
    (b : Array U32 L) (hb : Norm b) (hx : x.val < 2 ^ 29) (hy : y.val < 2 ^ 29) (hz : z.val < 2 ^ 29)
    (ht : ∀ i, g64 t i ≤ K) (hK : K + 6 * 2 ^ 58 + 2 ^ 36 < 2 ^ 64) :
    fp.step P ninv t x y z b ⦃ r => (∀ i, g64 r i ≤ K + (6 * 2 ^ 58 + 2 ^ 35)) ∧ ∃ M < 2 ^ 87,
      cv r * 2 ^ 87 = cv t + (x.val + y.val * 2 ^ 29 + z.val * 2 ^ 58) * lv b + M * p ⦄ := by
  unfold fp.step
  have hP := hm.norm; have := hm.ok.lo; have := hm.ninv_lt
  have := ht 0; have := ht 1; have := ht 2
  step with idx64 as ⟨vi, hvi⟩
  step with idx29 as ⟨vi1, hvi1, bvi1⟩
  step with up64 as ⟨vi2, hvi2⟩
  step with mul29 x vi2 (by omega) (by omega) as ⟨vi3, hvi3, bvi3⟩
  step with add64 vi vi3 (by omega) as ⟨vt0, hvt0⟩
  step with m29_spec as ⟨vi4, hvi4⟩
  step with mul29 vi4 ninv (by omega) (by omega) as ⟨vi5, hvi5, bvi5⟩
  step with m29_spec as ⟨vm, hvm⟩
  step with idx29 as ⟨vi6, hvi6, bvi6⟩
  step with up64 as ⟨vi7, hvi7⟩
  step with mul29 vm vi7 (by omega) (by omega) as ⟨vi8, hvi8, bvi8⟩
  step with add64 vt0 vi8 (by omega) as ⟨vi9, hvi9⟩
  step with shr_spec 29 as ⟨vc0, hvc0⟩
  step with idx64 as ⟨vi10, hvi10⟩
  step with add64 vi10 vc0 (by omega) as ⟨vi11, hvi11⟩
  step with idx29 as ⟨vi12, hvi12, bvi12⟩
  step with up64 as ⟨vi13, hvi13⟩
  step with mul29 x vi13 (by omega) (by omega) as ⟨vi14, hvi14, bvi14⟩
  step with add64 vi11 vi14 (by omega) as ⟨vi15, hvi15⟩
  step with idx29 as ⟨vi16, hvi16, bvi16⟩
  step with up64 as ⟨vi17, hvi17⟩
  step with mul29 vm vi17 (by omega) (by omega) as ⟨vi18, hvi18, bvi18⟩
  step with add64 vi15 vi18 (by omega) as ⟨vi19, hvi19⟩
  step with up64 as ⟨vi20, hvi20⟩
  step with mul29 y vi20 (by omega) (by omega) as ⟨vi21, hvi21, bvi21⟩
  step with add64 vi19 vi21 (by omega) as ⟨vt1, hvt1⟩
  step with m29_spec as ⟨vi22, hvi22⟩
  step with mul29 vi22 ninv (by omega) (by omega) as ⟨vi23, hvi23, bvi23⟩
  step with m29_spec as ⟨vn, hvn⟩
  step with up64 as ⟨vi24, hvi24⟩
  step with mul29 vn vi24 (by omega) (by omega) as ⟨vi25, hvi25, bvi25⟩
  step with add64 vt1 vi25 (by omega) as ⟨vi26, hvi26⟩
  step with shr_spec 29 as ⟨vc1, hvc1⟩
  step with idx64 as ⟨vi27, hvi27⟩
  step with add64 vi27 vc1 (by omega) as ⟨vi28, hvi28⟩
  step with idx29 as ⟨vi29, hvi29, bvi29⟩
  step with up64 as ⟨vi30, hvi30⟩
  step with mul29 x vi30 (by omega) (by omega) as ⟨vi31, hvi31, bvi31⟩
  step with add64 vi28 vi31 (by omega) as ⟨vi32, hvi32⟩
  step with idx29 as ⟨vi33, hvi33, bvi33⟩
  step with up64 as ⟨vi34, hvi34⟩
  step with mul29 vm vi34 (by omega) (by omega) as ⟨vi35, hvi35, bvi35⟩
  step with add64 vi32 vi35 (by omega) as ⟨vi36, hvi36⟩
  step with up64 as ⟨vi37, hvi37⟩
  step with mul29 y vi37 (by omega) (by omega) as ⟨vi38, hvi38, bvi38⟩
  step with add64 vi36 vi38 (by omega) as ⟨vs2, hvs2⟩
  step with up64 as ⟨vi39, hvi39⟩
  step with mul29 vn vi39 (by omega) (by omega) as ⟨vi40, hvi40, bvi40⟩
  step with add64 vs2 vi40 (by omega) as ⟨vi41, hvi41⟩
  step with up64 as ⟨vi42, hvi42⟩
  step with mul29 z vi42 (by omega) (by omega) as ⟨vi43, hvi43, bvi43⟩
  step with add64 vi41 vi43 (by omega) as ⟨vt2, hvt2⟩
  step with m29_spec as ⟨vi44, hvi44⟩
  step with mul29 vi44 ninv (by omega) (by omega) as ⟨vi45, hvi45, bvi45⟩
  step with m29_spec as ⟨vo, hvo⟩
  step with up64 as ⟨vi46, hvi46⟩
  step with mul29 vo vi46 (by omega) (by omega) as ⟨vi47, hvi47, bvi47⟩
  step with add64 vt2 vi47 (by omega) as ⟨vi48, hvi48⟩
  step with shr_spec 29 as ⟨vc2, hvc2⟩
  have bm : vm.val < 2 ^ 29 := by omega
  have bn : vn.val < 2 ^ 29 := by omega
  have bo : vo.val < 2 ^ 29 := by omega
  have bc : vc2.val < 2 ^ 35 := by omega
  step with shift_spec K t P b _ _ hP hb (g64_three _ _ _ _ hx hy hz) (g64_three _ _ _ _ bm bn bo)
    (by omega) ht (by omega) as ⟨vt3, hvt3⟩
  step as ⟨vi49, hvi49⟩
  step with idx29 as ⟨vi50, hvi50, bvi50⟩
  step with up64 as ⟨vi51, hvi51⟩
  step with mul29 z vi51 (by omega) (by omega) as ⟨vi52, hvi52, bvi52⟩
  step with idx29 as ⟨vi53, hvi53, bvi53⟩
  step with up64 as ⟨vi54, hvi54⟩
  step with mul29 vo vi54 (by omega) (by omega) as ⟨vi55, hvi55, bvi55⟩
  step with add64 vi52 vi55 (by omega) as ⟨vtop, hvtop⟩
  step as ⟨vi56, hvi56⟩
  step with idx29 as ⟨vi57, hvi57, bvi57⟩
  step with up64 as ⟨vi58, hvi58⟩
  step with mul29 y vi58 (by omega) (by omega) as ⟨vi59, hvi59, bvi59⟩
  step with add64 vtop vi59 (by omega) as ⟨vi60, hvi60⟩
  step with idx29 as ⟨vi61, hvi61, bvi61⟩
  step with up64 as ⟨vi62, hvi62⟩
  step with mul29 vn vi62 (by omega) (by omega) as ⟨vi63, hvi63, bvi63⟩
  step with add64 vi60 vi63 (by omega) as ⟨vi64, hvi64⟩
  step as ⟨vi65, hvi65⟩
  step with upd64 as ⟨vt4, hvt4⟩
  step with idx29 as ⟨vi66, hvi66, bvi66⟩
  step with up64 as ⟨vi67, hvi67⟩
  step with mul29 z vi67 (by omega) (by omega) as ⟨vi68, hvi68, bvi68⟩
  step with idx29 as ⟨vi69, hvi69, bvi69⟩
  step with up64 as ⟨vi70, hvi70⟩
  step with mul29 vo vi70 (by omega) (by omega) as ⟨vi71, hvi71, bvi71⟩
  step with add64 vi68 vi71 (by omega) as ⟨vi72, hvi72⟩
  step with upd64 as ⟨vt5, hvt5⟩
  step with upd64 as ⟨vt6, hvt6⟩
  step with idx64 as ⟨vi73, hvi73⟩
  have q0 := hvt3 0 (by omega)
  rw [hvt6, if_neg (by omega), hvt5, if_neg (by omega), hvt4, if_neg (by omega)] at hvi73
  step with add64 vi73 vc2 (by omega) as ⟨vi74, hvi74⟩
  step with upd64 as ⟨r, hr⟩
  have key : ∀ j, g64 vt6 j ≤ K + 6 * 2 ^ 58 ∧
      g64 vt6 j = col (g64 t) (g32 b) (g32 P) x.val y.val z.val vm.val vn.val vo.val j := by
    intro j
    by_cases c : j + 3 < L.val
    · rw [hvt6, if_neg (by omega), hvt5, if_neg (by omega), hvt4, if_neg (by omega)]; exact hvt3 j c
    unfold col
    rw [g64_of_le t (by omega), g32_of_le b (i := j + 3) (by omega), g32_of_le P (i := j + 3) (by omega)]
    by_cases c3 : j + 3 = L.val
    · rw [hvt6, if_neg (by omega), hvt5, if_neg (by omega), hvt4, if_pos (by omega),
        show j + 2 = vi56.val by omega, show j + 1 = vi49.val by omega]
      refine ⟨by omega, ?_⟩
      simp only [hvi64, hvi60, hvi63, hvtop, hvi59, hvi52, hvi55, hvi62, hvi58, hvi51, hvi54, hvi61, hvi57, hvi50, hvi53]
      ring
    rw [g32_of_le b (i := j + 2) (by omega), g32_of_le P (i := j + 2) (by omega)]
    by_cases c2 : j + 2 = L.val
    · rw [hvt6, if_neg (by omega), hvt5, if_pos (by omega), show j + 1 = vi56.val by omega]
      refine ⟨by omega, ?_⟩
      simp only [hvi72, hvi68, hvi71, hvi67, hvi70, hvi66, hvi69]
      ring
    rw [g32_of_le b (i := j + 1) (by omega), g32_of_le P (i := j + 1) (by omega)]
    by_cases c1 : j + 1 = L.val
    · rw [hvt6, if_pos (by omega)]; simp
    · rw [g64_of_le _ (by omega)]; simp
  have e0 := redc29 hm.ninv_eq (hvm.trans (by rw [hvi5, hvi4])) (hvc0.trans (by rw [hvi9, hvi8, hvi7, hvi6]))
  have e1 := redc29 hm.ninv_eq (hvn.trans (by rw [hvi23, hvi22])) (hvc1.trans (by rw [hvi26, hvi25, hvi24, hvi6]))
  have e2 := redc29 hm.ninv_eq (hvo.trans (by rw [hvi45, hvi44])) (hvc2.trans (by rw [hvi48, hvi47, hvi46, hvi6]))
  rw [hvt0, hvi, hvi3, hvi2, hvi1] at e0
  rw [hvt1, hvi19, hvi15, hvi11, hvi10, hvi14, hvi13, hvi12, hvi18, hvi17, hvi16, hvi21, hvi20, hvi1] at e1
  rw [hvt2, hvi41, hvs2, hvi36, hvi32, hvi28, hvi27, hvi31, hvi30, hvi29, hvi35, hvi34, hvi33, hvi38, hvi37,
    hvi12, hvi40, hvi39, hvi16, hvi43, hvi42, hvi1] at e2
  have s := col_sum (fun i => g64_of_le t) (fun i => g32_of_le b) (fun i => g32_of_le P) e0 e1 e2
  refine ⟨fun j => ?_, vm.val + vn.val * 2 ^ 29 + vo.val * 2 ^ 58, by omega, ?_⟩
  · have := (key j).1
    rw [hr]; split_ifs <;> omega
  · rw [← hm.eq, lv, lv, cv, cv, ← s, ← val29_congr fun j _ => (key j).2, val29_peel (g64_of_le r le_rfl),
      val29_peel (g64_of_le vt6 le_rfl), hr 0, if_pos rfl,
      val29_congr (f := fun j => g64 r (j + 1)) fun j _ => (hr _).trans (if_neg (by omega)), hvi74, hvi73,
      hvt6 0, if_neg (by omega), hvt5, if_neg (by omega), hvt4, if_neg (by omega)]
    ring

theorem fp_finish_spec {P : Array U32 L} {ninv : U64} (hm : Mont P ninv p) (t : Array U64 L)
    (ht : ∀ i < L.val, g64 t i + 2 ^ 35 < 2 ^ 64) (h : cv t < 2 * p) :
    (do let a ← fp.carry t; fp.csub P a) ⦃ r => Norm r ∧ lv r < p ∧ (lv r : ZMod p) = cv t ⦄ := by
  have := hm.ok.lt; have hP := hm.norm; have e := hm.eq
  step with carry_spec as ⟨a, ha, ea⟩
  step as ⟨r, hr, h1, h2⟩
  exact ⟨hr, e ▸ h1, by rw [h2, e, ea]; simp⟩

theorem mont_lazy_spec {P : Array U32 L} {ninv : U64} (hm : Mont P ninv p) (a b : Array U32 L)
    (ha : Norm a) (hb : Norm b) (hlt : lv a * lv b ≤ 2 ^ (29 * L.val) * p) :
    fp.mont_lazy P ninv a b ⦃ r => Norm r ∧ lv r < 2 * p ∧
      (lv r : ZMod p) * 2 ^ (29 * L.val) = lv a * lv b ⦄ := by
  have h3 := hm.ok.three; have hhi := hm.ok.hi
  have loop : fp.mont_lazy_loop P ninv a b (Array.repeat L 0#u64) 0#usize ⦃ t =>
      (∀ i, g64 t i ≤ 10 * (6 * 2 ^ 58 + 2 ^ 35)) ∧
      ∃ M < 2 ^ (29 * L.val), cv t * 2 ^ (29 * L.val) = lv a * lv b + M * p ⦄ := by
    unfold fp.mont_lazy_loop
    apply loop.spec_decr_nat (fun (s : Array U64 L × Usize) => L.val - s.2.val)
      (fun s => s.2.val % 3 = 0 ∧ s.2.val ≤ L.val ∧ (∀ i, g64 s.1 i ≤ s.2.val / 3 * (6 * 2 ^ 58 + 2 ^ 35)) ∧
        ∃ M < 2 ^ (29 * s.2.val), cv s.1 * 2 ^ (29 * s.2.val) = val29 (g32 a) s.2.val * lv b + M * p)
    · rintro ⟨t, i⟩ ⟨h1, h2, h4, M, hM, e⟩
      dsimp only at h1 h2 h4 hM e ⊢
      unfold fp.mont_lazy_loop.body
      split
      · have hi : i.val < L.val := by scalar_tac
        step with idx29 as ⟨x, hx, bx⟩
        step with up64 as ⟨x', hx'⟩
        step as ⟨j, hj⟩
        step with idx29 as ⟨y, hy, by'⟩
        step with up64 as ⟨y', hy'⟩
        step as ⟨k, hk⟩
        step with idx29 as ⟨z, hz, bz⟩
        step with up64 as ⟨z', hz'⟩
        step with step_spec _ hm t x' y' z' b hb (by omega) (by omega) (by omega) h4 (by omega)
          as ⟨t', ht', M', hM', e'⟩
        step as ⟨i', hi'⟩
        have ep : 2 ^ (29 * i'.val) = 2 ^ 87 * 2 ^ (29 * i.val) := by rw [hi']; ring
        refine ⟨by omega, by omega, fun u => (ht' u).trans (by omega),
          ⟨M + M' * 2 ^ (29 * i.val), ?_, ?_⟩, by omega⟩
        · rw [ep]; nlinarith [Nat.mul_le_mul_right (2 ^ (29 * i.val)) (show M' + 1 ≤ 2 ^ 87 from hM')]
        · rw [ep, hi', show i.val + 3 = i.val + 2 + 1 from rfl, val29_succ, val29_succ, val29_succ, pow29_succ,
            show 29 * (i.val + 1 + 1) = 58 + 29 * i.val by ring, pow_add]
          rw [hx', hy', hz', hx, hy, hz, hj, hk] at e'
          zify at e e' ⊢
          linear_combination e + 2 ^ (29 * i.val) * e'
      · obtain e' : i.val = L.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [e'] at h4 hM e
        exact ⟨fun u => (h4 u).trans (by omega), M, hM, e⟩
    · exact ⟨by simp, by simp, fun i => by simp [g64_repeat], 0, by simp, by simp [cv_zero]⟩
  unfold fp.mont_lazy
  step with loop as ⟨t, ht, M, hM, e⟩
  have hlt' : cv t < 2 * p := by
    have h2 := Nat.mul_lt_mul_of_pos_right hM (show 0 < p by have := hm.ok.gt; omega)
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (29 * L.val)) ?_
    rw [e]; linarith
  have := hm.ok.lt
  apply WP.spec_mono (carry_spec t (fun i _ => by have := ht i; omega) (by omega))
  rintro r ⟨h1, h4⟩
  refine ⟨h1, by omega, ?_⟩
  simpa [h4] using congrArg (Nat.cast : ℕ → ZMod p) e

@[step] theorem mont_spec {P : Array U32 L} {ninv : U64} (hm : Mont P ninv p) (a b : Array U32 L)
    (ha : Norm a) (hb : Norm b) (hlt : lv b < p) :
    fp.mont P ninv a b ⦃ r => Norm r ∧ lv r < p ∧
      (lv r : ZMod p) * 2 ^ (29 * L.val) = lv a * lv b ⦄ := by
  unfold fp.mont
  have e := hm.eq
  step with mont_lazy_spec hm a b ha hb (Nat.mul_le_mul (lv_lt ha).le hlt.le) as ⟨t, h1, h2, h3⟩
  apply WP.spec_mono (fp_csub_spec P t hm.norm h1 (by omega))
  rintro r ⟨r1, r2, r3⟩
  exact ⟨r1, e ▸ r2, by rw [← h3, r3, e]; simp⟩

@[step] theorem reduce_cols_spec {c : fp.FpCtx L} (hc : FpCtx.WF c p) (t : Array U64 L)
    (ht : ∀ i < L.val, g64 t i < 2 ^ 63) (hlt : cv t < 2 ^ 87 * p) :
    fp.reduce_cols c t ⦃ r => Norm r ∧ lv r < p ∧ (lv r : ZMod p) * 2 ^ 87 = cv t ⦄ := by
  unfold fp.reduce_cols
  have ht' : ∀ i, g64 t i ≤ 2 ^ 63 := fun i => by
    by_cases h : i < L.val
    · exact (ht i h).le
    · rw [g64_of_le _ (by omega)]; omega
  step with step_spec _ hc.mont t 0#u64 0#u64 0#u64 _ hc.mont.norm (by simp) (by simp) (by simp) ht' (by norm_num)
    as ⟨s, hs, M, hM, e⟩
  simp only [zero_mul, add_zero] at e
  have hlt' : cv s < 2 * p := by
    have h2 := Nat.mul_le_mul_right p hM.le
    omega
  apply WP.spec_mono (fp_finish_spec hc.mont s (fun i _ => by have := hs i; omega) hlt')
  rintro r ⟨h1, h2, h4⟩
  refine ⟨h1, h2, ?_⟩
  have := congrArg (Nat.cast : ℕ → ZMod p) e
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_pow] at this
  rw [h4]; exact_mod_cast this

end Sylvanite.Impl
