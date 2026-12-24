import Sylvanite.Proof.Impl.NizkPkFormMath
import Sylvanite.Proof.Impl.NizkStmtDefs
/-! The batched form of the key proof, part by part. -/
open Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {L : KeyLayout P} {K : P.FullKey} {Af Bf Uf Vf : ℕ → ℕ → ZMod P.q} {tf : ℕ → ZMod P.q}

/-- Where the weights of the `U` equations, the `V` equations, the groups and the bits start. -/
def offU (L : KeyLayout P) : ℕ := L.J + offCount P.s ((P.e + 1) * P.N)
def offV (L : KeyLayout P) : ℕ := offU L + P.n * nT P * P.N
def offG (L : KeyLayout P) : ℕ := offV L + P.m * nT P * P.N
noncomputable def offB (L : KeyLayout P) : ℕ := offG L + (grpAll L).length

structure KeyFns (L : KeyLayout P) (K : P.FullKey) (Af Bf Uf Vf : ℕ → ℕ → ZMod P.q) (tf : ℕ → ZMod P.q) : Prop where
  A : ∀ (a i : Fin P.n), ∀ c < P.N, Af (a * P.n + i) c = L.hat c (K.A a i)
  B : ∀ (a : Fin P.n) (i : Fin P.m), ∀ c < P.N, Bf (a * P.m + i) c = L.hat c (K.B a i)
  U : ∀ (i : Fin P.n) (j : P.Col), ∀ c < P.N, Uf (i * nT P + (j.1 * P.m + j.2)) c = L.hat c (K.U i j)
  V : ∀ (i : Fin P.m) (j : P.Col), ∀ c < P.N, Vf (i * nT P + (j.1 * P.m + j.2)) c = L.hat c (K.V i j)
  t : ∀ c < P.N, tf c = L.hat c P.tinv

theorem batch_keyCons (hK : KeyFns L K Af Bf Uf Vf tf) (x : ℕ → ZMod P.q) :
    L.J + L.nc = offB L + (L.nr * L.k - L.bo₀) ∧
    (∀ w, (batch (L.cons K) fun u => x (L.J + u)).lin w =
      ∑ j ∈ range ((P.e + 1) * P.N), (if P.s ∣ j then 0 else x (L.J + offCount P.s j)) *
        L.coef (first₂ P + j / P.N) (j % P.N) w +
      ∑ e ∈ range (ne P), ∑ c ∈ range P.N, linkF P Af Bf (fun e c => x (offU L + e * P.N + c))
        (fun e c => x (offV L + e * P.N + c)) tf e c * w (posE P e c) +
      (batch (grpAll L) fun u => x (offG L + u)).lin w -
      ∑ u ∈ range (L.nr * L.k - L.bo₀), x (offB L + u) * w (L.bo₀ + u)) ∧
    (∀ w, (batch (L.cons K) fun u => x (L.J + u)).quad w = (batch (grpAll L) fun u => x (offG L + u)).quad w +
      ∑ u ∈ range (L.nr * L.k - L.bo₀), x (offB L + u) * w (L.bo₀ + u)) ∧
    (batch (L.cons K) fun u => x (L.J + u)).rhs =
      ∑ e ∈ range (P.n * nT P), ∑ c ∈ range P.N, x (offU L + e * P.N + c) * Uf e c +
      ∑ e ∈ range (P.m * nT P), ∑ c ∈ range P.N, x (offV L + e * P.N + c) * Vf e c +
      (batch (grpAll L) fun u => x (offG L + u)).rhs := by
  have e : L.cons K = L.consSub ++ (L.consU K ++ (L.consV K ++ (grpAll L ++ L.consBit))) := by
    simp only [KeyLayout.cons, grpAll, List.append_assoc]
  have lS : L.consSub.length = offCount P.s ((P.e + 1) * P.N) := by rw [consSub_eq, List.length_map]; rfl
  have lU : (L.consU K).length = P.n * nT P * P.N := by rw [consU_eq hK.A hK.U]; exact (batch_grid _ _ _ x).1
  have lV : (L.consV K).length = P.m * nT P * P.N := by rw [consV_eq hK.B hK.V hK.t]; exact (batch_grid _ _ _ x).1
  have lB : L.consBit.length = L.nr * L.k - L.bo₀ := by simp [consBit]
  obtain ⟨a1, a2, a3⟩ := batch_append L.consSub (L.consU K ++ (L.consV K ++ (grpAll L ++ L.consBit)))
    fun u => x (L.J + u)
  obtain ⟨b1, b2, b3⟩ := batch_append (L.consU K) (L.consV K ++ (grpAll L ++ L.consBit)) fun u => x (offU L + u)
  obtain ⟨c1, c2, c3⟩ := batch_append (L.consV K) (grpAll L ++ L.consBit) fun u => x (offV L + u)
  obtain ⟨d1, d2, d3⟩ := batch_append (grpAll L) L.consBit fun u => x (offG L + u)
  simp only [lS, lU, lV, ← add_assoc] at a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3
  change _ = _ + (batch _ fun u => x (offU L + u)).lin at a1
  change _ = _ + (batch _ fun u => x (offU L + u)).quad at a2
  change _ = _ + (batch _ fun u => x (offU L + u)).rhs at a3
  change _ = _ + (batch _ fun u => x (offV L + u)).lin at b1
  change _ = _ + (batch _ fun u => x (offV L + u)).quad at b2
  change _ = _ + (batch _ fun u => x (offV L + u)).rhs at b3
  change _ = _ + (batch _ fun u => x (offG L + u)).lin at c1
  change _ = _ + (batch _ fun u => x (offG L + u)).quad at c2
  change _ = _ + (batch _ fun u => x (offG L + u)).rhs at c3
  change _ = _ + (batch _ fun u => x (offB L + u)).lin at d1
  change _ = _ + (batch _ fun u => x (offB L + u)).quad at d2
  change _ = _ + (batch _ fun u => x (offB L + u)).rhs at d3
  rw [e, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, consSub_eq, consU_eq hK.A hK.U, consV_eq hK.B hK.V hK.t,
    consBit_eq]
  simp only [batch_filter, batch_grid, batch_range]
  refine ⟨?_, fun w => ?_, fun w => ?_, ?_⟩
  · rw [← L.length_cons K, e]
    simp only [List.length_append, lS, lU, lV, lB, offB, offG, offV, offU]; omega
  · rw [sum_comm (s := range (ne P)),
      sum_congr rfl fun c _ => link_sum (Af := Af) (Bf := Bf) (tf := tf) _ _ (fun e c => w (posE P e c)) c,
      sum_add_distrib, sum_comm (s := range P.N), sum_comm (s := range P.N) (t := range (P.m * nT P))]
    simp only [LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply, LinearMap.neg_apply, apply_ite (fun f : (ℕ → ZMod P.q) →ₗ[ZMod P.q] ZMod P.q => f w),
      LinearMap.zero_apply, mul_neg, sum_neg_distrib, add_assoc, sub_eq_add_neg]
  · simp
  · simp [add_assoc]

theorem nv_conj (h : L.ψ ^ P.N = -1) (f : ℕ → ZMod P.q) (e c : ℕ) :
    nv L.C.logN h c (cj true (ringF P.N f e)) = ∑ j ∈ range P.N, f (e * P.N + j) * (L.pt c)⁻¹ ^ j := by
  have hm : L.pt c * (L.pt c)⁻¹ = 1 := mul_inv_cancel₀ fun e => by
    have := Neg.nttPoint_pow L.C.logN h c
    rw [show nttPoint L.C.logN L.ψ c = 0 from e, zero_pow (NeZero.ne _)] at this
    simp at this
  have hz : (L.pt c)⁻¹ ^ P.N = -1 := by rw [inv_pow, Neg.nttPoint_pow _ h]; simp
  rw [cj, if_pos rfl, nv, Neg.evalAt_conj _ _ hz hm, ringF, Neg.evalAt_ofCoeff, sum_range]; rfl

theorem elem_sum (ok : L.Ok) (cf w : ℕ → ZMod P.q) (W : ℕ → ℕ → ZMod P.q)
    (h : ∀ i < ne P * P.N, cf i = W (i / P.N) (perm P.N (i % P.N))) :
    ∑ i ∈ range (ne P * P.N), cf i * w i = ∑ e ∈ range (ne P), ∑ c ∈ range P.N, W e c * w (posE P e c) := by
  rw [sum_range_mul]
  refine sum_congr rfl fun e he => ?_
  refine sum_nbij' (perm P.N) (perm P.N) (fun c hc => mem_range.2 (perm_lt ok.even (mem_range.1 hc)))
    (fun c hc => mem_range.2 (perm_lt ok.even (mem_range.1 hc))) (fun c hc => perm_perm ok.even (mem_range.1 hc))
    (fun c hc => perm_perm ok.even (mem_range.1 hc)) fun c hc => ?_
  have hc := mem_range.1 hc
  rw [h _ (calc e * P.N + c < (e + 1) * P.N := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (mem_range.1 he)), (div_pair e hc).1, (div_pair e hc).2, posE,
    perm_perm ok.even hc]

theorem coef_sum (g w : ℕ → ZMod P.q) :
    ∑ e ∈ range (ne P), ∑ c ∈ range P.N,
      (∑ j ∈ range P.N, (P.N : ZMod P.q)⁻¹ * g (e * P.N + j) * (L.pt c)⁻¹ ^ j) * w (posE P e c) =
    ∑ j ∈ range (ne P * P.N), g j * L.coef (j / P.N) (j % P.N) w := by
  rw [sum_range_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [(div_pair e (mem_range.1 hj)).1, (div_pair e (mem_range.1 hj)).2, coef]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem sub_sum (g y : ℕ → ZMod P.q) (F : ℕ → ℕ → ZMod P.q) :
    ∑ j ∈ range (ne P * P.N), (g j + if first₂ P * P.N ≤ j ∧ j < first₂ P * P.N + (P.e + 1) * P.N ∧
        ¬ P.s ∣ j - first₂ P * P.N then y (offCount P.s (j - first₂ P * P.N)) else 0) * F (j / P.N) (j % P.N) =
    ∑ j ∈ range (ne P * P.N), g j * F (j / P.N) (j % P.N) + ∑ j ∈ range ((P.e + 1) * P.N),
      (if P.s ∣ j then 0 else y (offCount P.s j)) * F (first₂ P + j / P.N) (j % P.N) := by
  simp only [add_mul (g _), sum_add_distrib]
  congr 1
  have hN : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [show ne P * P.N = first₂ P * P.N + (P.e + 1) * P.N by simp only [ne, first₂, first₁]; ring, sum_range_add,
    sum_eq_zero fun j hj => by rw [if_neg (by have := mem_range.1 hj; omega), zero_mul], zero_add]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [Nat.add_sub_cancel_left, mul_comm (first₂ P), Nat.mul_add_div hN, Nat.mul_add_mod]
  by_cases hd : P.s ∣ j
  · rw [if_pos hd, if_neg (by simp [hd])]
  · rw [if_neg hd, if_pos ⟨by omega, by omega, hd⟩]

theorem sum_getD_append {α M : Type} [Inhabited α] [AddCommMonoid M] (a b : List α) (F : ℕ → α → M) :
    ∑ u ∈ range (a ++ b).length, F u (a ++ b)[u]! =
      ∑ u ∈ range a.length, F u a[u]! + ∑ u ∈ range b.length, F (a.length + u) b[u]! := by
  rw [List.length_append, sum_range_add]
  congr 1
  · exact sum_congr rfl fun u hu => by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (mem_range.1 hu)]
  · exact sum_congr rfl fun u _ => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]

theorem sum_getD_map {α M : Type} [Inhabited α] [AddCommMonoid M] (n : ℕ) (f : ℕ → α) (F : ℕ → α → M) :
    ∑ u ∈ range ((List.range n).map f).length, F u ((List.range n).map f)[u]! = ∑ u ∈ range n, F u (f u) := by
  rw [List.length_map, List.length_range]
  exact sum_congr rfl fun u hu => by simp [mem_range.1 hu]

theorem group_sum {F : Type} [CommRing F] {hb k first count : ℕ} (o : ℕ) (cf w : ℕ → F) :
    ∑ u ∈ range (groupTerms (2 * hb) first count).length, ∑ c ∈ range k, cf ((o + u) * k + c) *
      (((groupTerms (2 * hb) first count)[u]!).map fun uv => w (uv.1 * k + c)).sum =
    ∑ c ∈ range (hb * k), cf (o * k + c) * ∑ e ∈ Ico first (first + count), w (e * (2 * (hb * k)) + c) := by
  unfold groupTerms
  rw [sum_getD_map _ _ fun u (l : List (ℕ × ℕ)) => ∑ c ∈ range k, cf ((o + u) * k + c) *
    (l.map fun uv => w (uv.1 * k + c)).sum, sum_range_mul, Nat.mul_div_cancel_left _ two_pos]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [List.map_map, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, List.range'_eq_map_range, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 1
  · congr 1; ring
  · exact sum_congr rfl fun e _ => by simp only [Function.comp]; congr 1; ring

theorem quad_sum (ok : L.Ok) (cf qd dl w : ℕ → ZMod P.q)
    (h6 : ∀ i < 3 * (P.N / 2), cf (L.nr * L.k + i) = qd i)
    (h7 : ∀ i < L.nr * L.k - L.bo₀, cf (L.nr * L.k + 3 * (P.N / 2) + i) = dl i) :
    (L.nr + (quadTerms L).length) * L.k = L.nr * L.k + 3 * (P.N / 2) + (L.nr * L.k - L.bo₀) ∧
    ∑ c ∈ range (P.N / 2), (qd c * ∑ e ∈ Ico 0 (first₁ P), w (e * P.N + c) +
         qd (P.N / 2 + c) * ∑ e ∈ Ico (first₁ P) (first₂ P), w (e * P.N + c) +
         qd (2 * (P.N / 2) + c) * ∑ e ∈ Ico (first₂ P) (ne P), w (e * P.N + c)) +
      ∑ u ∈ range (L.nr * L.k - L.bo₀), dl u * w (L.bo₀ + u) =
    ∑ u ∈ range (quadTerms L).length, ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
      (((quadTerms L)[u]!).map fun uv => w (uv.1 * L.k + c)).sum := by
  obtain ⟨hb, hH⟩ := ok.dvd
  rw [mul_comm] at hH
  have hN : P.N = 2 * (hb * L.k) := hH ▸ ok.even
  have hr : P.N / L.k = 2 * hb := by rw [hN, ← mul_assoc, Nat.mul_div_cancel _ L.k_pos]
  obtain ⟨bo, hbo⟩ : ∃ b, L.bo₀ = b * L.k := ⟨_, rfl⟩
  have hle : bo ≤ L.nr := Nat.le_of_mul_le_mul_right (hbo ▸ L.bo₀_le) L.k_pos
  obtain ⟨r, hrr⟩ := Nat.exists_eq_add_of_le hle
  have hrk : L.nr * L.k - L.bo₀ = r * L.k := by rw [hbo, hrr, add_mul]; omega
  have lg : ∀ f c, (groupTerms (2 * hb) f c).length = hb := fun f c => by simp [groupTerms]
  have e : quadTerms L = groupTerms (2 * hb) 0 (first₁ P) ++ groupTerms (2 * hb) (first₁ P) (P.m * nT P) ++
      groupTerms (2 * hb) (first₂ P) (P.e + 1) ++ (List.range r).map fun u => [(bo + u, bo + u)] := by
    rw [quadTerms, hr, hbo, Nat.mul_div_cancel _ L.k_pos, show L.nr - bo = r by omega, List.range'_eq_map_range,
      List.map_map]; rfl
  rw [hrk, hH] at h7 ⊢
  rw [hH] at h6
  refine ⟨by rw [e]; simp only [List.length_append, lg, List.length_map, List.length_range]; ring, ?_⟩
  rw [e, sum_getD_append _ _ fun u (l : List (ℕ × ℕ)) => ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
      (l.map fun uv => w (uv.1 * L.k + c)).sum,
    sum_getD_append _ _ fun u (l : List (ℕ × ℕ)) => ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
      (l.map fun uv => w (uv.1 * L.k + c)).sum,
    sum_getD_append _ _ fun u (l : List (ℕ × ℕ)) => ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
      (l.map fun uv => w (uv.1 * L.k + c)).sum]
  simp only [List.length_append, lg, ← add_assoc L.nr, ← add_assoc (L.nr + hb)]
  rw [sum_getD_map _ _ fun u (l : List (ℕ × ℕ)) => ∑ c ∈ range L.k, cf ((L.nr + hb + hb + hb + u) * L.k + c) *
      (l.map fun uv => w (uv.1 * L.k + c)).sum]
  have g0 := group_sum (hb := hb) (k := L.k) (first := 0) (count := first₁ P) L.nr cf w
  have g1 := group_sum (hb := hb) (k := L.k) (first := first₁ P) (count := P.m * nT P) (L.nr + hb) cf w
  have g2 := group_sum (hb := hb) (k := L.k) (first := first₂ P) (count := P.e + 1) (L.nr + hb + hb) cf w
  rw [lg] at g0 g1 g2
  rw [← hN] at g0 g1 g2
  rw [show first₂ P + (P.e + 1) = ne P from add_assoc ..] at g2
  rw [g0, g1, g2, sum_add_distrib, sum_add_distrib, sum_range_mul r, zero_add]
  congr 1
  · congr 1
    · congr 1
      · exact sum_congr rfl fun c hc => by rw [h6 c (by have := mem_range.1 hc; omega)]
      · exact sum_congr rfl fun c hc => by
          rw [← h6 _ (by have := mem_range.1 hc; omega), add_mul, add_assoc]
    · exact sum_congr rfl fun c hc => by
        rw [← h6 _ (by have := mem_range.1 hc; omega),
          show (L.nr + hb + hb) * L.k + c = L.nr * L.k + (2 * (hb * L.k) + c) by ring]
  · refine sum_congr rfl fun u hu => sum_congr rfl fun c hc => ?_
    rw [← h7 _ (calc u * L.k + c < (u + 1) * L.k := by rw [Nat.succ_mul]; have := mem_range.1 hc; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (mem_range.1 hu)), hbo]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 2 <;> ring

theorem lin_sum' (ok : L.Ok) (cf w gf y gr bt xf dl : ℕ → ZMod P.q) (GH LK : ℕ → ℕ → ZMod P.q) {nb : ℕ}
    (hnb : nb ≤ L.nr * L.k - L.bo₀)
    (hG : ∀ e c, GH e c = ∑ j ∈ range P.N, (P.N : ZMod P.q)⁻¹ * (gf (e * P.N + j) +
      if first₂ P * P.N ≤ e * P.N + j ∧ e * P.N + j < first₂ P * P.N + (P.e + 1) * P.N ∧
        ¬ P.s ∣ e * P.N + j - first₂ P * P.N then y (offCount P.s (e * P.N + j - first₂ P * P.N)) else 0) *
      (L.pt c)⁻¹ ^ j)
    (c1 : ∀ i < ne P * P.N, cf i = GH (i / P.N) (perm P.N (i % P.N)) + LK (i / P.N) (perm P.N (i % P.N)))
    (c2 : ∀ i < L.yo - L.go₀, cf (ne P * P.N + i) = gr i)
    (c3 : ∀ i < L.J, cf (ne P * P.N + (L.yo - L.go₀) + i) = xf i)
    (c4 : ∀ i, ne P * P.N + (L.yo - L.go₀) + L.J ≤ i → i < L.bo₀ → cf i = 0)
    (c5 : ∀ i < L.nr * L.k - L.bo₀, cf (L.bo₀ + i) = (if i < nb then bt i else 0) - dl i) :
    ∑ i ∈ range (L.nr * L.k), cf i * w i =
      ∑ j ∈ range (ne P * P.N), gf j * L.coef (j / P.N) (j % P.N) w + ∑ r ∈ range L.J, xf r * w (L.yo + r) +
      (∑ j ∈ range ((P.e + 1) * P.N), (if P.s ∣ j then 0 else y (offCount P.s j)) *
        L.coef (first₂ P + j / P.N) (j % P.N) w +
      ∑ e ∈ range (ne P), ∑ c ∈ range P.N, LK e c * w (posE P e c) +
      (∑ i ∈ range (L.yo - L.go₀), gr i * w (L.go₀ + i) + ∑ i ∈ range nb, bt i * w (L.bo₀ + i)) -
      ∑ u ∈ range (L.nr * L.k - L.bo₀), dl u * w (L.bo₀ + u)) := by
  have b2 := L.le_bo₀
  have b3 := L.bo₀_le
  have b5 : L.go₀ ≤ L.yo := by unfold yo go₂ go₁; omega
  have b7 : L.go₀ = ne P * P.N := rfl
  have s1 : ∑ i ∈ range (L.nr * L.k), cf i * w i = ∑ i ∈ range L.bo₀, cf i * w i +
      ∑ i ∈ range (L.nr * L.k - L.bo₀), cf (L.bo₀ + i) * w (L.bo₀ + i) := by
    rw [← sum_range_add, Nat.add_sub_cancel' b3]
  have s2 : ∑ i ∈ range L.bo₀, cf i * w i = ∑ i ∈ range (ne P * P.N + (L.yo - L.go₀) + L.J), cf i * w i :=
    (sum_subset (range_mono (by omega)) fun i h1 h2 => by
      rw [c4 i (by simpa using h2) (mem_range.1 h1), zero_mul]).symm
  have s3 := elem_sum ok cf w (fun e c => GH e c + LK e c) c1
  have s4 : ∑ i ∈ range (L.nr * L.k - L.bo₀), cf (L.bo₀ + i) * w (L.bo₀ + i) =
      ∑ i ∈ range nb, bt i * w (L.bo₀ + i) - ∑ u ∈ range (L.nr * L.k - L.bo₀), dl u * w (L.bo₀ + u) := by
    rw [sum_congr rfl fun i hi => by rw [c5 i (mem_range.1 hi), sub_mul, ite_mul, zero_mul], sum_sub_distrib,
      ← sum_filter, show (range (L.nr * L.k - L.bo₀)).filter (· < nb) = range nb by
        ext i; simp only [mem_filter, mem_range]; omega]
  have s5 := coef_sum (L := L) (fun i => gf i + if first₂ P * P.N ≤ i ∧ i < first₂ P * P.N + (P.e + 1) * P.N ∧
        ¬ P.s ∣ i - first₂ P * P.N then y (offCount P.s (i - first₂ P * P.N)) else 0) w
  rw [sub_sum gf y fun e j => L.coef e j w] at s5
  simp only [← hG] at s5
  simp only [add_mul (GH _ _), sum_add_distrib] at s3
  rw [s1, s2, sum_range_add, sum_range_add, s3, s4, s5,
    sum_congr rfl (s₁ := range (L.yo - L.go₀)) fun i hi => by rw [c2 i (mem_range.1 hi), ← b7],
    sum_congr rfl (s₁ := range L.J) fun i hi => by
      rw [c3 i (mem_range.1 hi), show ne P * P.N + (L.yo - L.go₀) = L.yo by omega]]
  ring

end Sylvanite.Impl
