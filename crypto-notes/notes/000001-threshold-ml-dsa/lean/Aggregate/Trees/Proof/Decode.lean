import Aggregate.Main
import Aggregate.Trees.Statement.Form

/-! # Digest sums under the trapdoor of the tree game -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Digest.Family Aggregate.Descent

section Ring
variable {n P : ℕ} [NeZero n] {s : Finset ℕ} {a b : ℕ → Digest.Poly n (ZMod P)} {k : Digest.Poly n ℤ} {E : ℕ → Digest.Poly n ℤ}
  {star : Option ℕ} {Λ : ℕ}
/-- Reduction of coefficients. -/
abbrev down (n P : ℕ) [NeZero n] : Digest.Poly n ℤ →+* Digest.Poly n (ZMod P) := Digest.Poly.map (Int.castRingHom _)

theorem phase_opened (hE : ∀ i, down n P (E i) = b i - down n P k * a i - if star = some i then Λ • 1 else 0)
    {x : ℕ → Digest.Poly n ℤ} {τ τ' : Digest.Poly n ℤ} {U L : Digest.Poly n (ZMod P)} (hU : U + down n P τ = ∑ i ∈ s, a i * down n P (x i))
    (hL : L + down n P τ' = ∑ i ∈ s, b i * down n P (x i)) : L - down n P k * U =
      down n P (Λ * (∑ i ∈ s, if star = some i then x i else 0) + (∑ i ∈ s, E i * x i + k * τ - τ')) := by
  rw [eq_sub_of_add_eq hU, eq_sub_of_add_eq hL]
  simp only [map_add, map_sub, map_mul, map_sum, map_natCast, hE, mul_sub, mul_sum, apply_ite (down n P), map_zero]
  rw [sub_sub_sub_comm, ← sum_sub_distrib, add_sub_assoc, ← add_assoc, ← sum_add_distrib, sub_eq_add_neg, neg_sub]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [nsmul_eq_mul]; ring
  · ring

theorem phase_centred {j : ℕ} (hj : j ∈ s) (hs : star = some j)
    (hE : ∀ i, down n P (E i) = b i - down n P k * a i - if star = some i then Λ • 1 else 0) (U L : Digest.Poly n (ZMod P))
    (c c' m : Digest.Poly n ℤ) : L + down n P c' - (∑ i ∈ s, b i) * down n P m -
      down n P k * (U + down n P c - (∑ i ∈ s, a i) * down n P m) =
      L - down n P k * U + down n P (c' - k * c - ∑ i ∈ s, E i * m - Λ * m) := by
  have : ∑ i ∈ s, down n P (E i) = ∑ i ∈ s, b i - down n P k * ∑ i ∈ s, a i - Λ := by
    simp only [hE, hs, Option.some.injEq, sum_sub_distrib, mul_sum, sum_ite_eq, if_pos hj, nsmul_eq_mul, mul_one]
  simp only [map_sub, map_mul, map_natCast, ← sum_mul, map_sum, this]
  ring

theorem noise_range (x : ℕ → Digest.Poly n ℤ) (τ τ' : Digest.Poly n ℤ) (bd : Fin n → ℕ) (u : Fin n)
    (hx : ∀ i ∈ s, ∀ v, 0 ≤ x i v ∧ x i v ≤ bd v) (hτ : ∀ v, 0 ≤ τ v ∧ τ v ≤ (25590 : ℕ))
    (low : 0 ≤ τ' u ∧ τ' u ≤ (67084670 : ℕ)) : let mid : Digest.Poly n ℤ := .of fun v => (half (bd v) : ℕ)
    let c := (k * .of fun _ => 12795 : Digest.Poly n ℤ) u - 33542335; let r := (∑ v, |k v|) * 12795 + 33542335
    let ν := (∑ i ∈ s, E i * x i + k * τ - τ') u
    ∑ i ∈ s, ((E i * mid) u - ∑ v, |E i (u - v)| * mid v) + (1 : ℕ) * (c - r) ≤ ν ∧
      ν ≤ ∑ i ∈ s, ((E i * mid) u + ∑ v, |E i (u - v)| * mid v) + (1 : ℕ) * (c + r) := by
  intro mid c r ν
  have each (i) (hi : i ∈ s) := abs_le.1 (abs_mul_le (E i) (x i - mid) mid
    (fun v => abs_sub_half (hx i hi v).1 (hx i hi v).2) u)
  have up := abs_le.1 (Digest.Poly.abs_mul_le k (τ - .of fun _ => 12795) 12795 (fun v => by
    have := hτ v
    rw [Digest.Poly.sub_apply, Digest.Poly.of_apply, abs_le]; omega) u)
  simp only [mul_sub, Digest.Poly.sub_apply] at each up
  have lo := sum_le_sum fun i hi => (each i hi).1
  have hi := sum_le_sum fun i hi => (each i hi).2
  simp only [sum_sub_distrib, sum_neg_distrib] at lo hi
  simp only [c, r, ν, sum_sub_distrib, sum_add_distrib, Digest.Poly.sub_apply, Digest.Poly.add_apply, Digest.Poly.sum_apply]
  omega

omit [NeZero n] in
theorem least_lift [NeZero P] (x : ZMod P) (y : ℤ) (h : (y : ZMod P) = x) : |x.valMinAbs| ≤ |y| := by
  have := ZMod.natAbs_min_of_le_div_two P x.valMinAbs y ((ZMod.coe_valMinAbs x).trans h.symm) (ZMod.natAbs_valMinAbs_le x)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast this

theorem step_apply (y e : Digest.Poly n ℤ) (u : Fin n) : down n P (Λ * y + e) u = ((Λ * y u + e u : ℤ) : ZMod P) := by
  rw [Digest.Poly.map_apply, Digest.Poly.add_apply, Digest.Poly.natCast_mul_apply, eq_intCast]

/-- A member of the family with one row of each kind and one column. -/
abbrev single (n P Λ : ℕ) [NeZero n] [NeZero P] (bound : Fin 1 → Fin 1 → Fin n → ℕ) (ρ ρ' ηK ηE limit : ℕ) : Params :=
  { n, P, rank := 1, width := 1, cols := 1, Λ, bound, ρ, ρ', ηK, ηE, limit }

theorem decode_single [NeZero P] {bound ρ ρ' ηK ηE limit} (K : Digest.Family.Trapdoor (single n P Λ bound ρ ρ' ηK ηE limit))
    (G : KeyMatrix (single n P Λ bound ρ ρ' ηK ηE limit)) (D : Value (single n P Λ bound ρ ρ' ηK ηE limit)) {u : Fin n}
    (hu : bound 0 0 u ≠ 0) : decode _ K G D 0 0 u = (ZMod.val ((D (.inr 0) 0 + down n P (.of fun _ => (half ρ' : ℕ)) -
      G (.inr 0) 0 * down n P (.of fun v => (half (bound 0 0 v) : ℕ)) - down n P (K 0 0) * (D (.inl 0) 0 +
        down n P (.of fun _ => (half ρ : ℕ)) - G (.inl 0) 0 * down n P (.of fun v => (half (bound 0 0 v) : ℕ)))) u +
      ((Λ * half (bound 0 0 u) + Λ / 2 : ℕ) : ZMod P)) / Λ : ℕ) := by
  simp only [decode, Matrix.of_apply, Digest.Poly.of_apply, if_neg hu, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.toRows₁_apply, Matrix.toRows₂_apply, Matrix.add_apply, red, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr,
    univ_unique, sum_singleton]
  rfl

/-- The decoder returns x, from the ranges of the noise. -/
theorem rounds [NeZero P] {j : ℕ} (hj : j ∈ s) (hs : star = some j)
    (hE : ∀ i, down n P (E i) = b i - down n P k * a i - if star = some i then Λ • 1 else 0) (U L : Digest.Poly n (ZMod P))
    (bd : Fin n → ℕ) (u : Fin n) (x ν : ℤ) (ci : ℕ) (hci : ci ≤ 64) (hx : 0 ≤ x ∧ x ≤ bd u) (room : Λ * (bd u + 1) ≤ P)
    (R : ℤ) (wide : 2 * (R + (∑ v, |k v|) * (half (64 * 25590) : ℕ) + (half (64 * 67084670) : ℕ)) < Λ) :
    let mid : Digest.Poly n ℤ := .of fun v => (half (bd v) : ℕ)
    let c := (k * .of fun _ => 12795 : Digest.Poly n ℤ) u - 33542335; let r := (∑ v, |k v|) * 12795 + 33542335
    ∑ i ∈ s, ∑ v, |E i (u - v)| * mid v ≤ R →
    ∑ i ∈ s, ((E i * mid) u - ∑ v, |E i (u - v)| * mid v) + ci * (c - r) ≤ ν →
    ν ≤ ∑ i ∈ s, ((E i * mid) u + ∑ v, |E i (u - v)| * mid v) + ci * (c + r) →
    (L - down n P k * U) u = ((Λ * x + ν : ℤ) : ZMod P) →
    ((ZMod.val ((L + down n P (.of fun _ => (half (64 * 67084670) : ℕ)) - (∑ i ∈ s, b i) * down n P mid - down n P k *
      (U + down n P (.of fun _ => (half (64 * 25590) : ℕ)) - (∑ i ∈ s, a i) * down n P mid)) u +
      ((Λ * half (bd u) + Λ / 2 : ℕ) : ZMod P)) / Λ : ℕ) : ℤ) = x := by
  intro mid c r rad lo hi ph
  have e1 : half (64 * 25590) = 818880 := by norm_num [half]
  have e2 : half (64 * 67084670) = 2146709440 := by norm_num [half]
  have cen := abs_le.1 (Digest.Poly.abs_mul_le k (.of fun _ => 12795) 12795 (fun _ => by simp) u)
  have big : (k * .of fun _ => ((818880 : ℕ) : ℤ) : Digest.Poly n ℤ) u = 64 * (k * .of fun _ => 12795 : Digest.Poly n ℤ) u := by
    rw [show (.of fun _ => ((818880 : ℕ) : ℤ) : Digest.Poly n ℤ) = ((64 : ℕ) : Digest.Poly n ℤ) * .of fun _ => 12795 from
      Digest.Poly.ext fun v => by rw [Digest.Poly.natCast_mul_apply]; simp, mul_left_comm, Digest.Poly.natCast_mul_apply]
    simp
  rw [e1, e2] at wide ⊢
  rw [phase_centred hj hs hE, Digest.Poly.add_apply, ph, Digest.Poly.map_apply]
  simp only [c, r, sum_sub_distrib, sum_add_distrib] at lo hi
  simp only [Digest.Poly.sub_apply, Digest.Poly.natCast_mul_apply, Digest.Poly.sum_apply, big]
  generalize (k * .of fun _ => 12795 : Digest.Poly n ℤ) u = c at *
  generalize ∑ i ∈ s, (E i * mid) u = m at *
  generalize ∑ v, |k v| = κ at *
  refine Eq.trans ?_ (Digest.round_eq (m := P) Λ x (ν + 2146709440 - 64 * c - m) hx.1 ?_ ?_)
  · congr 3
    generalize Λ / 2 = z
    simp only [eq_intCast, mid, Digest.Poly.of_apply]
    push_cast
    ring
  · have : ((Λ * (bd u + 1) : ℕ) : ℤ) ≤ P := by exact_mod_cast room
    push_cast at this
    nlinarith [hx.2, Int.natCast_nonneg Λ]
  · have hc : (ci : ℤ) ≤ 64 := by exact_mod_cast hci
    push_cast at wide
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by norm_num)) wide
    · nlinarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ κ * 12795 + 33542335 - (c - 33542335) by omega)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ κ * 12795 + 33542335 + (c - 33542335) by omega)]
end Ring

variable {K : Digest.Family.Trapdoor treeRing} {M : ℕ → KeyMatrix treeRing} {star : Option ℕ}

theorem down_noise (i : ℕ) : down 4096 Digest.P (noise K M star i) =
    M i (.inr 0) 0 - down 4096 Digest.P (K 0 0) * M i (.inl 0) 0 - if star = some i then Digest.Λ • 1 else 0 := by
  ext u
  rw [Digest.Poly.map_apply, noise, Digest.Poly.of_apply, eq_intCast, ZMod.coe_valMinAbs]
  rfl

theorem product (G : KeyMatrix treeRing) (Y : Digits treeRing) (t : Row treeRing) :
    (G * red treeRing Y : Value treeRing) t 0 = G t 0 * down 4096 Digest.P (Y 0 0) := by
  rw [Matrix.mul_apply]
  exact Fin.sum_univ_one _

theorem bound_spot (u : Fin 4096) : treeRing.bound 0 0 u ≠ 0 ↔ u.val % 16 < 11 := by
  dsimp only
  split_ifs <;> omega

theorem digits_eq {Y : Digits treeRing} (h : InRange treeRing Y) : digitsOf (fun u => Y 0 0 u.1) = Y := by
  ext c g u
  obtain rfl : c = 0 := Subsingleton.elim _ _
  obtain rfl : g = 0 := Subsingleton.elim _ _
  simp only [digitsOf, Matrix.of_apply, Digest.Poly.of_apply]
  split_ifs with hu
  · rfl
  · have := h 0 0 u
    rw [not_not.1 (mt (bound_spot u).1 hu)] at this
    omega

theorem Proof.opened : Opened := by
  intro K M star valid s d X hs ⟨hX, hτ⟩ hv
  obtain ⟨τ, sum, within⟩ := remainders (p := ring 6048) hτ
  have part (t : Row treeRing) : valueOf d t 0 + down 4096 Digest.P (τ t 0) =
      ∑ i ∈ s, M i t 0 * down 4096 Digest.P (X i 0 0) :=
    (congrFun (congrFun sum t) 0).trans ((Matrix.sum_apply _ _ _ _).trans (sum_congr rfl fun i _ => product (M i) (X i) t))
  have ph := phase_opened (down_noise (K := K) (M := M) (star := star)) (part (.inl 0)) (part (.inr 0))
  refine ⟨rfl, hs, (by norm_num : 1 ≤ 64), fun u => (∑ i ∈ s, if star = some i then X i 0 0 else 0 : RZ treeRing) u.1,
    fun u => (∑ i ∈ s, noise K M star i * X i 0 0 + K 0 0 * τ (.inl 0) 0 - τ (.inr 0) 0 : RZ treeRing) u.1, ?_, fun h => ?_,
    fun u => ?_⟩
  · rintro ⟨j, hj, e⟩
    obtain rfl : star = some j := e
    simp only [Option.some.injEq, sum_ite_eq, if_pos (show j ∈ s from hj)]
    have e := digits_eq (Y := X j) (hX j hj)
    exact ⟨e.symm ▸ hX j hj, e.symm ▸ hv j rfl hj⟩
  · funext u
    have : (∑ i ∈ s, if star = some i then X i 0 0 else 0 : RZ treeRing) = 0 := sum_eq_zero fun i hi => if_neg (h i hi)
    rw [this]
    rfl
  · have r := noise_range (s := s) (k := K 0 0) (E := noise K M star) (fun i => X i 0 0) (τ (.inl 0) 0) (τ (.inr 0) 0)
      (treeRing.bound 0 0) u.1 (fun i hi => hX i hi 0 0) (fun v => within (.inl 0) 0 v 25590 rfl)
      (within (.inr 0) 0 u.1 67084670 (if_neg ((bound_spot u.1).2 u.2)))
    exact ⟨r.1, r.2, (congrFun ph u.1).trans (step_apply _ _ _)⟩

/-- A decodable tuple that holds the planted index decodes, under a narrow trapdoor, to digits that are good. -/
theorem decoded {valid s cs ci d j} (hn : IsNarrow treeRing M s j K)
    (h : Decodable (trapdoor K M (some j) valid) ⟨s, cs, ci, phase K d⟩) :
    valid (decode treeRing K (∑ i ∈ s, M i) (valueOf d)) := by
  obtain ⟨hj, E, hE, narrow⟩ := hn
  obtain ⟨-, -, hci, X, ν, good, -, hν⟩ := h
  obtain ⟨range, v⟩ := good ⟨j, hj, rfl⟩
  convert v
  ext c g u
  obtain rfl : c = 0 := Subsingleton.elim _ _
  obtain rfl : g = 0 := Subsingleton.elim _ _
  by_cases hu : u.val % 16 < 11
  swap
  · simp only [decode, digitsOf, Matrix.of_apply, Digest.Poly.of_apply, dif_neg hu, if_pos (not_not.1 (mt (bound_spot u).1 hu))]
  obtain ⟨lo, hi, ph⟩ := hν ⟨u, hu⟩
  have least (i) (hi : i ∈ s) (v) : |noise K M (some j) i v| ≤ |E i 0 0 v| := by
    have e := congrFun (congrFun (hE i hi) 0) 0
    have : down 4096 Digest.P (noise K M (some j) i) = down 4096 Digest.P (E i 0 0) := by
      rw [down_noise, show M i (.inr 0) 0 = _ from e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply,
        show ∀ f : Fin treeRing.rank → RP treeRing, ∑ t, f t = f 0 from fun f => Fin.sum_univ_one f]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Matrix.smul_apply, Matrix.one_apply_eq]
        exact (fun a b c : RP treeRing => (by ring : a + b + c - a - c = b)) _ _ _
      · rw [if_neg hij, if_neg fun e => hij (Option.some.inj e).symm, Matrix.zero_apply]
        exact (fun a b c : RP treeRing => (by ring : a + b + c - a - c = b)) _ _ _
    rw [noise, Digest.Poly.of_apply]
    exact least_lift _ _ ((congrFun this v).symm.trans (congrFun (down_noise i) v))
  have wide := narrow 0 0 u ((bound_spot u).2 hu)
  simp only [show ∀ f : Fin treeRing.rank → ℤ, ∑ t, f t = f 0 from fun f => Fin.sum_univ_one f] at wide
  have xu : digitsOf X 0 0 u = X ⟨u, hu⟩ := dif_pos hu
  have x := range 0 0 u
  rw [xu] at x ⊢
  refine (decode_single K _ _ ((bound_spot u).2 hu)).trans ?_
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact rounds hj rfl (down_noise (K := K) (M := M) (star := some j)) _ _ (treeRing.bound 0 0) u _ _ ci hci x
    ((Digest.Main.members.2 6048).1 0 0 u) _ wide (sum_le_sum fun i hi => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (least i hi _) (Int.natCast_nonneg _)) lo hi ph

end Aggregate.Tree
