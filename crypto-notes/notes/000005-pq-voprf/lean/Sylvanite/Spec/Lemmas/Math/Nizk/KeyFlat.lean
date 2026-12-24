import Sylvanite.Spec.Math.Ntt
import Sylvanite.Spec.Nizk.Key
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Key
/-!
Flat witness layout of the key NIZK: unrolled row tables, bit decompositions, paired-row products, the constraint
system, and values recovered by the inverse transform.
-/
open Finset
namespace Sylvanite.Nizk
open Math.PkCert Sylvanite.Neg

section
variable {F : Type} [Field F] {nr k : ℕ}

theorem unroll_row (W : Fin nr → Fin k → F) (i : Fin nr) (c : Fin k) :
    unroll nr k W (i * k + c) = W i c := by
  have hk : 0 < k := c.pos
  have h1 : (i * k + c : ℕ) / k = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt c.2, zero_add]
  have h2 : (i * k + c : ℕ) % k = c := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
  simp only [unroll, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_pos ⟨by rw [h1]; exact i.2, hk⟩]
  congr 1 <;> exact Fin.ext ‹_›

theorem exists_row {p : ℕ} (hp : p < nr * k) : ∃ (i : Fin nr) (c : Fin k), p = i * k + c := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  exact ⟨⟨p / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨p % k, Nat.mod_lt _ hk⟩,
    (Nat.div_add_mod' p k).symm⟩

theorem mul_le_of_le_add {a i j : ℕ} (h : a * k ≤ i * k + j) (hj : j < k) : a * k ≤ i * k :=
  Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (a := k)
    (by rw [Nat.succ_mul i]; omega) (Nat.zero_le _)))

theorem unroll_tableOf (f : ℕ → F) {p : ℕ} (hp : p < nr * k) : unroll nr k (tableOf nr k f) p = f p := by
  obtain ⟨i, c, rfl⟩ := exists_row hp
  rw [unroll_row]; rfl

theorem lin_sum (ℓ : (ℕ → F) →ₗ[F] F) (W : Fin nr → Fin k → F) :
    ∑ i, ∑ c, ℓ (unroll nr k (Pi.single i (Pi.single c 1))) * W i c = ℓ (unroll nr k W) := by
  have hW : W = ∑ i, ∑ c, W i c • (Pi.single i (Pi.single c 1) : Fin nr → Fin k → F) := by
    ext a b
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_rhs => rw [hW]
  simp [map_sum, mul_comm]

omit [Field F] in
theorem glue_left {n p : ℕ} (f g : ℕ → F) (h : p < n) : glue n f g p = f p := if_pos h
omit [Field F] in
theorem glue_right {n : ℕ} (f g : ℕ → F) (p : ℕ) : glue n f g (n + p) = g p := by
  simp [glue]

theorem bitOf_sq (v : ℤ) (u : ℕ) : (bitOf v u : F) * bitOf v u = bitOf v u := by
  unfold bitOf; split <;> simp

theorem sum_bitOf {n : ℕ} {v : ℤ} (h : 0 ≤ v ∧ v < 2 ^ n) :
    ∑ u ∈ range n, (2 : F) ^ u * bitOf v u = v := by
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  have key : ∀ n, ∑ u ∈ range n, (2 : F) ^ u * bitOf (b : ℤ) u = (b % 2 ^ n : ℕ) := by
    intro n
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mod_pow_succ, bitOf, Int.toNat_natCast,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ n) with e | e <;> simp [e]
  rw [key, Nat.mod_eq_of_lt (by exact_mod_cast h.2), Int.cast_natCast]

theorem bitsAt_apply (o n : ℕ) (w : ℕ → F) : bitsAt o n w = ∑ u ∈ range n, 2 ^ u * w (o + u) := by
  simp [bitsAt]

/-- The constraint holds for the vector `w` and the products `w₂`. -/
def Con.Holds (w w₂ : ℕ → F) (x : Con F) : Prop := x.lin w + x.quad w₂ = x.rhs

end

namespace KeyLayout
variable {P : Params} (L : KeyLayout P)

/-- What the layout needs from the sizes. -/
structure Ok : Prop where
  pow : P.N = 2 ^ L.C.logN
  even : P.N = 2 * (P.N / 2)
  dvd : L.k ∣ P.N / 2

/-- The products of paired rows. -/
def prodTab (W : L.Tab) : L.Tab := fun i c => ((L.pairs i).map fun p => W p.1 c * W p.2 c).sum

theorem length_cons (K : P.FullKey) : (L.cons K).length = L.nc := by
  simp [nc, cons, consU, consV, List.length_flatMap]

theorem holds_iff {St : Type} (key : St → P.FullKey) (st : St) (W : L.Tab) :
    (L.quad key).Holds st W ↔
      ∀ x ∈ L.cons (key st), x.Holds (unroll _ _ W) (unroll _ _ (L.prodTab W)) := by
  have h : ∀ n, (L.quad key).lhs st W n = ((L.cons (key st)).getD n ⟨0, 0, 0⟩).lin (unroll _ _ W) +
      ((L.cons (key st)).getD n ⟨0, 0, 0⟩).quad (unroll _ _ (L.prodTab W)) := fun n => by
    rw [← lin_sum, ← lin_sum]; rfl
  simp only [Quad.Holds, h, List.forall_mem_iff_getElem]
  constructor
  · intro H i hi
    have := H ⟨i, L.length_cons _ ▸ hi⟩
    simpa [quad, List.getElem?_eq_getElem hi, Con.Holds] using this
  · intro H n
    have hi : (n : ℕ) < (L.cons (key st)).length := by rw [length_cons]; exact n.2
    simpa [quad, List.getElem?_eq_getElem hi, Con.Holds] using H n hi

theorem go₀_le_bo₀ : L.go₀ ≤ L.bo₀ := by
  have := L.le_bo₀; unfold yo go₂ go₁ at this; omega

theorem bits_le : L.bo₂ + bl P L.C.g₂ ≤ L.nr * L.k := by
  have := L.k_pos
  unfold nr
  have h := Nat.div_add_mod (L.bo₂ + bl P L.C.g₂ + L.k - 1) L.k
  have := Nat.mod_lt (L.bo₂ + bl P L.C.g₂ + L.k - 1) L.k_pos
  rw [mul_comm] at h; omega

theorem perm_lt {N c : ℕ} (hN : N = 2 * (N / 2)) (hc : c < N) : perm N c < N := by
  unfold perm; split <;> omega

theorem perm_perm {N c : ℕ} (hN : N = 2 * (N / 2)) (hc : c < N) : perm N (perm N c) = c := by
  unfold perm; split_ifs <;> omega

variable {L}

theorem posE_lt (ok : L.Ok) (e : Fin (ne P)) {c : ℕ} (hc : c < P.N) : posE P e c < L.go₀ := by
  have := perm_lt ok.even hc
  have h2 : ((e : ℕ) + 1) * P.N ≤ ne P * P.N := Nat.mul_le_mul_right _ e.2
  unfold posE go₀; rw [add_mul] at h2; omega

theorem prod_bit (W : L.Tab) {p : ℕ} (h1 : L.bo₀ ≤ p) (h2 : p < L.nr * L.k) :
    unroll _ _ (L.prodTab W) p = unroll _ _ W p * unroll _ _ W p := by
  obtain ⟨i, c, rfl⟩ := exists_row h2
  have hb : L.bo₀ ≤ i * L.k := mul_le_of_le_add h1 c.2
  have := L.go₀_le_bo₀
  rw [unroll_row, unroll_row, prodTab, pairs, if_neg (by omega), if_pos hb]
  simp

theorem prod_elem (ok : L.Ok) (W : L.Tab) (e : Fin (ne P)) {c : ℕ} (hc : c < P.N / 2) :
    unroll _ _ (L.prodTab W) (posE P e c)
      = unroll _ _ W (posE P e c) * unroll _ _ W (posE P e (P.N - 1 - c)) := by
  have hN := ok.even
  obtain ⟨u, hu⟩ := ok.dvd
  have hk := L.k_pos
  have l1 := posE_lt ok e (c := c) (by omega)
  have l2 := posE_lt ok e (c := P.N - 1 - c) (by omega)
  have l3 := L.go₀_le_bo₀
  have l4 := L.bo₀_le
  have e1 : posE P e c = e * P.N + c := by rw [posE, perm, if_pos hc]
  have e2 : posE P e (P.N - 1 - c) = posE P e c + u * L.k := by
    rw [e1, posE, perm, if_neg (by omega), mul_comm u]; omega
  obtain ⟨i, j, hij⟩ := exists_row (nr := L.nr) (k := L.k) (p := posE P e c) (by omega)
  have hdiv : P.N / 2 / L.k = u := by rw [hu, Nat.mul_div_cancel_left _ hk]
  have hlt : i + P.N / 2 / L.k < L.nr := by
    rw [hdiv]
    refine lt_of_mul_lt_mul_right (a := L.k) ?_ (Nat.zero_le _)
    rw [add_mul]; omega
  have hge : e * P.N ≤ i * L.k := by
    have hN' : P.N = 2 * (L.k * u) := hu ▸ hN
    have : e * P.N = (e * (2 * u)) * L.k := by rw [hN']; ring
    rw [this] at e1 ⊢
    exact mul_le_of_le_add (by omega) j.2
  have hmod : i * L.k % P.N < P.N / 2 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
    rw [hr, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  have e3 : posE P e c + u * L.k = (⟨_, hlt⟩ : Fin L.nr) * L.k + j := by
    simp only [hdiv, add_mul]; omega
  rw [e2, e3, hij, unroll_row, unroll_row, unroll_row, prodTab, pairs, if_pos (by omega),
    dif_pos ⟨hmod, hlt⟩]
  simp

/-- The inverse transform has the prescribed values. -/
theorem hat_coef (ok : L.Ok) (w : ℕ → ZMod P.q) (e : ℕ) {c : ℕ} (hc : c < P.N) :
    L.hat c (ofCoeff fun j : Fin P.N => L.coef e j w) = w (posE P e c) := by
  have hN0 := NeZero.ne P.N
  have h2N : (2 : ZMod P.q) * P.N ≠ 0 := by exact_mod_cast L.hψ.neZero'.out
  have hN : (P.N : ZMod P.q) ≠ 0 := right_ne_zero_of_mul h2N
  have hψ : L.ψ ^ P.N = -1 := by simpa using slot_pow L.hψ 0
  have h2 : (-1 : ZMod P.q) ≠ 1 := fun h => left_ne_zero_of_mul h2N (by linear_combination -h)
  have hp : ∀ c, L.pt c ^ P.N = -1 := nttPoint_pow _ hψ
  have h0 : ∀ c, L.pt c ≠ 0 := fun c h => by
    have := hp c; rw [h, zero_pow hN0] at this; simp at this
  have orth : ∀ c' < P.N, ∑ j ∈ range P.N, ((L.pt c')⁻¹ * L.pt c) ^ j
      = if c' = c then (P.N : ZMod P.q) else 0 := fun c' hc' => by
    split_ifs with h
    · subst h; simp [inv_mul_cancel₀ (h0 _)]
    · have : (L.pt c')⁻¹ * L.pt c ≠ 1 := fun e => h (nttPoint_inj h2 (ok.pow ▸ hψ)
        (ok.pow ▸ hc') (ok.pow ▸ hc) ((inv_mul_eq_one₀ (h0 _)).1 e))
      rw [geom_sum_eq this, mul_pow, inv_pow, hp, hp]; simp
  have : L.hat c (ofCoeff fun j : Fin P.N => L.coef e j w)
      = ∑ j ∈ range P.N, L.coef e j w * L.pt c ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => L.coef e j w * L.pt c ^ j)]
    exact Math.PkCert.evalAt_ofCoeff _ _ _ _
  rw [this]
  simp only [coef, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    sum_mul]
  rw [sum_comm, sum_congr rfl (g := fun c' => (P.N : ZMod P.q)⁻¹ * w (posE P e c') *
    if c' = c then (P.N : ZMod P.q) else 0) fun c' hc' => by
      rw [← orth c' (mem_range.1 hc'), mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_pow]; ring]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, hc, if_true]
  field_simp

theorem hat_eltOf (ok : L.Ok) (W : L.Tab) (a : Elem P) {c : ℕ} (hc : c < P.N) :
    L.hat c (L.eltOf W a) = unroll _ _ W (posE P (eIx P a) c) := hat_coef ok _ _ hc

end KeyLayout
end Sylvanite.Nizk
