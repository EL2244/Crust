import Sylvanite.Proof.Impl.NizkPkDefs
/-! From the flat identities that `pk_form` satisfies to the batched forms of tail B. -/
open Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {L : KeyLayout P}

theorem unroll_unit {F : Type} [Field F] {nr k : ℕ} (i : Fin nr) (c : Fin k) (p : ℕ) :
    unroll nr k (Pi.single i (Pi.single c (1 : F))) p = if p = i * k + c then 1 else 0 := by
  have hk : 0 < k := Fin.pos c
  by_cases hp : p < nr * k
  · obtain ⟨i', c', rfl⟩ := exists_row hp
    rw [unroll_row]
    by_cases e : i' = i ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := e; simp
    · rw [if_neg]
      · by_cases h1 : i' = i
        · subst h1; simp [Pi.single_apply]; tauto
        · simp [Pi.single_apply, h1]
      · intro h
        have h1 := congrArg (· / k) h
        have h2 := congrArg (· % k) h
        simp only [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt c.2,
          Nat.div_eq_of_lt c'.2, Nat.mod_eq_of_lt c.2, Nat.mod_eq_of_lt c'.2, add_zero] at h1 h2
        exact e ⟨Fin.ext h1, Fin.ext h2⟩
  · have : ¬ (p / k < nr ∧ 0 < k) := fun h => hp ((Nat.div_lt_iff_lt_mul hk).1 h.1)
    rw [if_neg]
    · exact dif_neg this
    · rintro rfl
      have := i.2; have := c.2
      exact hp (by nlinarith)

/-- Every pair of a term is the pair of its first row. -/
theorem pairs_of_term (ok : L.Ok) {T : List (ℕ × ℕ)} (hT : T ∈ quadTerms L) {uv : ℕ × ℕ} (h : uv ∈ T) :
    ∃ (hu : uv.1 < L.nr) (hv : uv.2 < L.nr), L.pairs ⟨uv.1, hu⟩ = [(⟨uv.1, hu⟩, ⟨uv.2, hv⟩)] := by
  obtain ⟨s, hs⟩ := ok.dvd
  have hk := L.k_pos
  have hN : P.N = 2 * s * L.k := by rw [ok.even, hs]; ring
  have hr : P.N / L.k = 2 * s := by rw [hN, Nat.mul_div_cancel _ hk]
  have hs' : P.N / 2 / L.k = s := by rw [hs, Nat.mul_div_cancel_left _ hk]
  have hb := L.bo₀_le
  have hg := go₀_le_bo₀ L
  have grp : ∀ first count, first + count ≤ ne P → T ∈ groupTerms (P.N / L.k) first count →
      ∃ (hu : uv.1 < L.nr) (hv : uv.2 < L.nr), L.pairs ⟨uv.1, hu⟩ = [(⟨uv.1, hu⟩, ⟨uv.2, hv⟩)] := by
    intro first count hle hT
    simp only [groupTerms, hr, List.mem_map, List.mem_range] at hT
    obtain ⟨b, hb', rfl⟩ := hT
    simp only [List.mem_map, List.mem_range'_1] at h
    obtain ⟨e, he, rfl⟩ := h
    have hbs : b < s := by omega
    have e2 : 2 * s / 2 = s := by omega
    have he' : e + 1 ≤ ne P := by omega
    have key : (e * (2 * s) + s + b + 1) * L.k ≤ L.go₀ := by
      unfold go₀; rw [hN]
      calc _ ≤ ((e + 1) * (2 * s)) * L.k := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ (ne P * (2 * s)) * L.k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he')
        _ = _ := by rw [← hN, mul_assoc, ← hN]
    have hv : e * (2 * s) + s + b < L.nr := by
      have : (e * (2 * s) + s + b + 1) * L.k ≤ L.nr * L.k := by omega
      have := Nat.le_of_mul_le_mul_right this hk; omega
    simp only [e2]
    refine ⟨by omega, hv, ?_⟩
    have h1 : (e * (2 * s) + b) * L.k < L.go₀ := by nlinarith
    have h2 : (e * (2 * s) + b) * L.k % P.N < P.N / 2 := by
      have : (e * (2 * s) + b) * L.k = P.N * e + b * L.k := by rw [hN]; ring
      have hb2 : b * L.k < P.N / 2 := by rw [hs]; nlinarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hb2
    unfold pairs
    rw [if_pos h1, dif_pos ⟨h2, by simp only [hs']; omega⟩]
    congr 2
    exact Fin.ext (by simp only [hs']; omega)
  simp only [quadTerms, List.mem_append] at hT
  rcases hT with ((hT | hT) | hT) | hT
  · exact grp _ _ (by unfold ne first₁; omega) hT
  · exact grp _ _ (by unfold ne first₁; omega) hT
  · exact grp _ _ (by unfold ne first₂ first₁; omega) hT
  · simp only [List.mem_map, List.mem_range'_1] at hT
    obtain ⟨r, hr', rfl⟩ := hT
    obtain rfl := List.mem_singleton.1 h
    have hd : L.bo₀ / L.k * L.k = L.bo₀ := by unfold bo₀; rw [Nat.mul_div_cancel _ hk]
    have h1 : L.bo₀ ≤ r * L.k := hd ▸ Nat.mul_le_mul_right _ hr'.1
    have hle : L.bo₀ / L.k ≤ L.nr := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hb)
    refine ⟨by omega, by omega, ?_⟩
    unfold pairs
    rw [if_neg (by simp only; omega), if_pos h1]

variable {St : Type} {key : St → P.FullKey} {B l η ρ nb dq : ℕ}
  {T : TailB (ZMod P.q) St (Raw B) (Fin L.nc) (Fin L.nr) L.nr L.k l η (L.J + 0) ρ nb dq}
  {s : St} {x : Raw B} {β : Fin (L.J + 0) ⊕ Fin L.nc → ZMod P.q} {xf : ℕ → ZMod P.q}

theorem batch_cons (hβ : ∀ u, β u = xf (finSumFinEquiv u)) :
    (∀ w, ∑ n, β (.inr n) * ((L.cons (key s)).getD n ⟨0, 0, 0⟩).lin w =
      (batch (L.cons (key s)) fun u => xf (L.J + u)).lin w) ∧
    (∀ w, ∑ n, β (.inr n) * ((L.cons (key s)).getD n ⟨0, 0, 0⟩).quad w =
      (batch (L.cons (key s)) fun u => xf (L.J + u)).quad w) ∧
    ∑ n, β (.inr n) * ((L.cons (key s)).getD n ⟨0, 0, 0⟩).rhs =
      (batch (L.cons (key s)) fun u => xf (L.J + u)).rhs := by
  obtain ⟨h1, h2, h3⟩ := batch_eq_sum (L.cons (key s)) fun u => xf (L.J + u)
  rw [h1, h2, h3, length_cons]
  simp only [hβ, finSumFinEquiv_apply_right, Fin.val_natAdd, add_zero, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun w => Fin.sum_univ_eq_sum_range (fun u => xf (L.J + u) * ((L.cons (key s)).getD u ⟨0, 0, 0⟩).lin w) _,
    fun w => Fin.sum_univ_eq_sum_range (fun u => xf (L.J + u) * ((L.cons (key s)).getD u ⟨0, 0, 0⟩).quad w) _,
    Fin.sum_univ_eq_sum_range (fun u => xf (L.J + u) * ((L.cons (key s)).getD u ⟨0, 0, 0⟩).rhs) _⟩

theorem formT_eq (hf : T.front = Front.ofProj L.guard L.noProj) (hq : T.quad = L.quad key)
    (hβ : ∀ u, β u = xf (finSumFinEquiv u)) (zf : Fin (L.J + 0) → ZMod P.q) :
    T.formT s x β zf = ∑ r ∈ range L.J, xf r * ext0 zf r + (batch (L.cons (key s)) fun u => xf (L.J + u)).rhs := by
  rw [TailB.formT, hq, hf, ← (batch_cons (key := key) (s := s) hβ).2.2]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun r => xf r * ext0 zf r)]
  refine sum_congr rfl fun r _ => ?_
  have : (Front.ofProj (L.guard (St := St)) L.noProj).b s x r = 0 := by
    have : r = Fin.castAdd 0 r := rfl
    rw [this]; simp only [Front.ofProj, Fin.addCases_left, Proj.b, KeyLayout.guard]; simp
  rw [this, hβ]
  simp [ext0]

theorem formA_eq (hf : T.front = Front.ofProj L.guard L.noProj) (hq : T.quad = L.quad key)
    (hβ : ∀ u, β u = xf (finSumFinEquiv u)) {cf : ℕ → ZMod P.q}
    (hl : ∀ w, ∑ i ∈ range (L.nr * L.k), cf i * w i =
      ∑ j ∈ range (ne P * P.N), (∑ r ∈ range L.J, xf (0 + r) * x.bin P.q (ne P * P.N) 0 r j) *
        L.coef (j / P.N) (j % P.N) w + ∑ r ∈ range L.J, xf r * w (L.yo + r) +
      (batch (L.cons (key s)) fun u => xf (L.J + u)).lin w) (i : Fin L.nr) (c : Fin L.k) :
    T.formA s x β i c = cf (i * L.k + c) := by
  have := hl (unroll _ _ (Pi.single i (Pi.single c 1) : L.Tab))
  rw [sum_eq_single (i * L.k + c) (fun p _ hp => by rw [unroll_unit, if_neg hp, mul_zero])
    (fun hp => absurd (mem_range.2 (by have := i.2; have := c.2; nlinarith)) hp), unroll_unit,
    if_pos rfl, mul_one] at this
  rw [this, TailB.formA, hq, hf, ← (batch_cons (key := key) (s := s) hβ).1]
  congr 1
  simp only [sum_mul, zero_add]
  rw [sum_comm, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  have e : r = Fin.castAdd 0 r := rfl
  have hk := L.k_pos
  rw [hβ, e]
  simp only [Front.ofProj, Fin.addCases_left, Proj.A, KeyLayout.guard, finSumFinEquiv_apply_left, Fin.val_castAdd,
    LinearMap.comp_apply, LinearMap.pi_apply, mul_add, mul_sum, mul_assoc]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun j => xf r * (x.bin P.q (ne P * P.N) 0 r j *
      L.coef (j / P.N) (j % P.N) (unroll _ _ (Pi.single i (Pi.single c 1) : L.Tab)))) _
  · rw [unroll_unit]
    congr 2
    simp only [Prod.mk.injEq, Fin.ext_iff, eq_iff_iff]
    constructor
    · rintro ⟨h1, h2⟩; rw [← h1, ← h2, mul_comm, Nat.div_add_mod]
    · intro h; rw [h]
      simp [Nat.mul_comm _ L.k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, Nat.mod_eq_of_lt c.2]

theorem interp_sum {ι : Type} (S : Finset ι) (a : ι → ZMod P.q) (v : ι → Fin L.k → ZMod P.q) :
    T.interp (fun c => ∑ u ∈ S, v u c * a u) = ∑ u ∈ S, C (a u) * T.interp (v u) := by
  have : (fun c => ∑ u ∈ S, v u c * a u) = ∑ u ∈ S, a u • v u := by
    funext c; simp [mul_comm]
  simp only [TailB.interp, this, map_sum, map_smul, smul_eq_C_mul]

theorem body_eq (ok : L.Ok) (hq : T.quad = L.quad key) (hβ : ∀ u, β u = xf (finSumFinEquiv u))
    {cf : ℕ → ZMod P.q} (hA : ∀ i c, T.formA s x β i c = cf (i * L.k + c))
    (hQ : ∀ w, (batch (L.cons (key s)) fun u => xf (L.J + u)).quad w =
      ∑ u ∈ range (quadTerms L).length, ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
        (((quadTerms L)[u]!).map fun uv => w (uv.1 * L.k + c)).sum) (R : Fin L.nr → (ZMod P.q)[X]) :
    T.body s x β R = ∑ i : Fin L.nr, T.interp (fun c => cf (i * L.k + c)) * R i +
      ∑ u ∈ range (quadTerms L).length, T.interp (fun c => cf ((L.nr + u) * L.k + c)) *
        (((quadTerms L)[u]!).map fun uv => ext0 R uv.1 * ext0 R uv.2).sum := by
  have hk := L.k_pos
  have hD : ∀ g, T.formD s β g = fun c : Fin L.k => ∑ u ∈ range (quadTerms L).length, cf ((L.nr + u) * L.k + c) *
      (((quadTerms L)[u]!).map fun uv => if uv.1 = g.val then (1 : ZMod P.q) else 0).sum := by
    intro g; funext c
    rw [TailB.formD, hq]
    refine ((batch_cons (key := key) (s := s) hβ).2.1 _).trans ((hQ _).trans (sum_congr rfl fun u _ => ?_))
    rw [sum_eq_single c.val (fun c' hc' hne => ?_) fun h => absurd (mem_range.2 c.2) h]
    · congr 3; funext uv; rw [unroll_unit]; simp [hk.ne']
    · rw [List.sum_eq_zero, mul_zero]
      intro y hy
      obtain ⟨uv, -, rfl⟩ := List.mem_map.1 hy
      rw [unroll_unit, if_neg]
      intro h
      have := congrArg (· % L.k) h
      simp only [Nat.mul_comm _ L.k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2,
        Nat.mod_eq_of_lt (mem_range.1 hc')] at this
      exact hne this
  rw [TailB.body]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [show T.formA s x β i = _ from funext (hA i)]
  simp only [hD, interp_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have hm : (quadTerms L)[u]! ∈ quadTerms L := by
    rw [getElem!_pos (quadTerms L) u (mem_range.1 hu)]; exact List.getElem_mem _
  have hp := fun uv => pairs_of_term ok hm (uv := uv)
  generalize (quadTerms L)[u]! = l at hp
  simp only [mul_assoc, mul_left_comm (Polynomial.C _), ← mul_sum]
  congr 1
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := hp a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, map_add, add_mul, sum_add_distrib,
      ih fun uv h => hp uv (List.mem_cons_of_mem _ h)]
    congr 1
    rw [sum_eq_single ⟨a.1, h1⟩ (fun g _ hg => by rw [if_neg fun h => hg (Fin.ext h.symm)]; simp) (by simp), hq]
    simp [quad, h3, ext0, h1, h2]

end Sylvanite.Impl
