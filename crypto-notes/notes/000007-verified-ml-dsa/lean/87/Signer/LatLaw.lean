import Signer.LatRing
import Orc.Octets
/-! Independent uniform draws as means over boxes. -/
open Finset
namespace MlDsa.Signer.Lat
open Skel Skel.Dist Classical Rejected.Lat
open Rejected (Zq Idx avg ival)
open Problems (Mat draws unifNat matLaw matOf)
noncomputable section
variable {α β ι : Type}

theorem lsum_cast (u : List α) (g : α → ℚ) : ((lsum u g : ℚ) : ℝ) = (u.map fun a => (g a : ℝ)).sum := by
  induction u with
  | nil => simp
  | cons a u ih => rw [lsum_cons, List.map_cons, List.sum_cons, ← ih]; push_cast; rfl
theorem sum_cast (S : Finset β) (g : β → ℚ) : ((lsum S.toList g : ℚ) : ℝ) = ∑ b ∈ S, (g b : ℝ) := by
  rw [lsum_cast, sum_map_toList]
/-- φ takes each value of S with chance p. -/
theorem E_fin (d : Skel.Dist α) (φ : α → β) (S : Finset β) (p : ℚ) (hs : ∀ x, d.Supp x → φ x ∈ S)
    (hp : ∀ b ∈ S, d.E (fun x => if φ x = b then 1 else 0) = p) (G : β → ℚ) :
    ((d.E fun x => G (φ x) : ℚ) : ℝ) = p * ∑ b ∈ S, (G b : ℝ) := by
  have e : d.E (fun x => G (φ x)) = d.E fun x => lsum S.toList fun b => (if φ x = b then 1 else 0) * G b :=
    E_congr_supp fun x hx => by
      rw [← lsum_ite_eq (nodup_toList S) (mem_toList.2 (hs x hx)) G]
      exact lsum_congr fun b _ => by split <;> simp
  rw [e, E_lsum, lsum_congr (g := fun b => p * G b) fun b hb => by rw [E_mul_right, hp b (mem_toList.1 hb)], lsum_mul_left,
    Rat.cast_mul, sum_cast]
theorem prodF_hit (d : Skel.Dist α) (φ : α → β) (e₀ : Nat → α) (f : Nat → β) (p : ℚ) {u : List Nat} (hn : u.Nodup)
    (hp : ∀ j ∈ u, d.E (fun x => if φ x = f j then 1 else 0) = p) :
    (prodF (fun _ => d) e₀ u).E (fun e => if ∀ j ∈ u, φ (e j) = f j then 1 else 0) = p ^ u.length := by
  induction u with
  | nil => simp [prodF]
  | cons j u ih =>
    have h := List.nodup_cons.1 hn
    simp only [prodF, E_bind, E_map, List.length_cons]
    have e : ∀ (x : α) (e : Nat → α), (if ∀ i ∈ j :: u, φ (setAt e j x i) = f i then (1 : Rat) else 0) =
        (if φ x = f j then 1 else 0) * if ∀ i ∈ u, φ (e i) = f i then 1 else 0 := fun x e => by
      have a : (∀ i ∈ j :: u, φ (setAt e j x i) = f i) ↔ φ x = f j ∧ ∀ i ∈ u, φ (e i) = f i := by
        rw [List.forall_mem_cons, setAt_self]
        exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
          rw [setAt_ne e x fun (z : i = j) => h.1 (z ▸ hi)]
      by_cases c : φ x = f j <;> by_cases c' : ∀ i ∈ u, φ (e i) = f i
      · rw [if_pos (a.2 ⟨c, c'⟩), if_pos c, if_pos c', Rat.mul_one]
      · rw [if_neg fun z => c' (a.1 z).2, if_neg c', Rat.mul_zero]
      · rw [if_neg fun z => c (a.1 z).1, if_neg c, Rat.zero_mul]
      · rw [if_neg fun z => c (a.1 z).1, if_neg c, Rat.zero_mul]
    simp only [e, E_mul_left, ih h.2 fun i hi => hp i (List.mem_cons_of_mem _ hi), E_mul_right, hp j List.mem_cons_self,
      Rat.pow_succ, Rat.mul_comm]
/-- The places e i, for i in ι, are the numbers below n. -/
theorem draws_avg [Fintype ι] [DecidableEq ι] {n : Nat} (e : ι → Nat) (g : Nat → ι) (he : ∀ i, e i < n) (ge : ∀ i, g (e i) = i)
    (eg : ∀ m, m < n → e (g m) = m) (hc : Fintype.card ι = n) (d : Skel.Dist α) (a : α) (φ : α → β) (T : Finset β)
    (hs : ∀ x, d.Supp x → φ x ∈ T) (hp : ∀ b ∈ T, d.E (fun x => if φ x = b then 1 else 0) = (T.card : ℚ)⁻¹) (G : (ι → β) → ℚ) :
    (((draws d a n).E fun y => G fun i => φ (y (e i)) : ℚ) : ℝ) = avg (Fintype.piFinset fun _ : ι => T) fun f => (G f : ℝ) := by
  rw [E_fin (draws d a n) (fun y i => φ (y (e i))) (Fintype.piFinset fun _ : ι => T) (((T.card : ℚ)⁻¹) ^ n)
    (fun y hy => Fintype.mem_piFinset.2 fun i => hs _ ((Orc.draws_supp hy).1 _ (he i))) (fun f hf => ?_) G]
  · unfold avg
    rw [Fintype.card_piFinset, prod_const, card_univ, hc, div_eq_inv_mul]
    push_cast
    rw [inv_pow]
  · have := prodF_hit d φ (fun _ => a) (fun m => f (g m)) _ (List.nodup_range (n := n))
      fun j _ => hp _ (Fintype.mem_piFinset.1 hf _)
    rw [List.length_range] at this
    refine Eq.trans (E_congr _ fun y => ?_) this
    have c : ((fun i => φ (y (e i))) = f) ↔ ∀ j ∈ List.range n, φ (y j) = f (g j) :=
      ⟨fun z j hj => by rw [← z]; dsimp only; rw [eg j (List.mem_range.1 hj)],
       fun z => funext fun i => by rw [z _ (List.mem_range.2 (he i)), ge]⟩
    by_cases z : (fun i => φ (y (e i))) = f
    · rw [if_pos z, if_pos (c.1 z)]
    · rw [if_neg z, if_neg fun w => z (c.2 w)]
theorem point_nat {N x₀ : Nat} (φ : Nat → β) (inj : ∀ x, x < N → φ x = φ x₀ → x = x₀) (h : x₀ < N) :
    (unifNat N).E (fun x => if φ x = φ x₀ then 1 else 0) = (N : ℚ)⁻¹ := by
  unfold unifNat
  rw [E_unif, List.length_range, lsum_congr (g := fun x => if x₀ = x then 1 else 0) fun x hx => by
      by_cases c : x₀ = x
      · rw [if_pos c, if_pos (by rw [c])]
      · rw [if_neg c, if_neg fun z => c (inj x (List.mem_range.1 hx) z).symm],
    lsum_ite_eq List.nodup_range (List.mem_range.2 h) fun _ => 1, Rat.mul_one]

/-- N values from hi down. -/
theorem down_avg (N : Nat) (lo hi : Int) (hN : lo + N = hi + 1) (hq : N ≤ 8380417) (G : V 7 → ℚ) :
    (((draws ((unifNat N).map fun x : Nat => hi - (x : Int)) 0 1792).E fun y => G (ofZ 7 y) : ℚ) : ℝ) =
      avg (box lo hi) fun f => (G f : ℝ) := by
  have card : (ival Rejected.q lo hi).card = N := by
    rw [Rejected.card_ival (by rw [Rejected.Fips.hq]; omega)]; omega
  refine draws_avg (ι := Idx 7) (fun i => 256 * i.1 + i.2) (fun m => (⟨m / 256 % 7, by omega⟩, ⟨m % 256, by omega⟩))
    (fun i => by have := i.1.2; have := i.2.2; omega)
    (fun i => by have := i.1.2; have := i.2.2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    (fun m hm => by dsimp only; omega) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) _ 0
    (fun t : Int => (t : Zq)) (ival Rejected.q lo hi) (fun x hx => ?_) (fun b hb => ?_) G
  · obtain ⟨y, hy, rfl⟩ := supp_map hx
    have := Problems.PF.unifNat_supp hy
    exact Rejected.Boxes.mem_ival.2 ⟨_, by omega, by omega, rfl⟩
  · obtain ⟨t, h1, h2, rfl⟩ := Rejected.Boxes.mem_ival.1 hb
    obtain ⟨x, rfl⟩ : ∃ x : Nat, t = hi - x := ⟨(hi - t).toNat, by omega⟩
    rw [E_map, card]
    exact point_nat (fun x : Nat => ((hi - (x : Int) : Int) : Zq))
      (fun y hy z => by have := Rejected.Fips.cast_inj z (by omega) (by omega); omega) (by omega)
theorem mask_avg (G : V 7 → ℚ) :
    ((maskLaw.E fun y => G (ofZ 7 y) : ℚ) : ℝ) = avg (box (-524287) 524288) fun f => (G f : ℝ) :=
  down_avg _ _ _ (by decide) (by decide) G
theorem pass_avg {b : Nat} (hb : b < 2 ^ 18) (G : V 7 → ℚ) : (((passLaw b).E fun y => G (ofZ 7 y) : ℚ) : ℝ) =
    avg (box (-(524168 - b - 1)) (524168 - b - 1)) fun f => (G f : ℝ) := by
  unfold passLaw
  rw [show (524167 : Int) - b = 524168 - b - 1 by omega]
  exact down_avg _ _ _ (by omega) (by omega) G
theorem mask_supp {y : Nat → Int} (h : maskLaw.Supp y) (n : Nat) (hn : n < 1792) : (y n).natAbs ≤ 524288 := by
  obtain ⟨x, hx, e⟩ := supp_map ((Orc.draws_supp h).1 n hn)
  have := Problems.PF.unifNat_supp hx
  omega
theorem pass_supp {b : Nat} {y : Nat → Int} (hb : b < 2 ^ 18) (h : (passLaw b).Supp y) (n : Nat) (hn : n < 1792) :
    (y n).natAbs ≤ 524288 := by
  obtain ⟨x, hx, e⟩ := supp_map ((Orc.draws_supp h).1 n hn)
  have := Problems.PF.unifNat_supp hx
  omega

theorem mat_avg (G : Rejected.Mat 8 7 → ℚ) : ((matLaw.E fun A => G (rejA A) : ℚ) : ℝ) = avg univ fun M => (G M : ℝ) := by
  have card : (univ : Finset Zq).card = 8380417 := by rw [card_univ, ZMod.card]; rfl
  have h := draws_avg (ι := Fin 8 × Fin 7 × Fin 256) (n := 56 * 256) (fun i => 256 * (7 * i.1 + i.2.1) + i.2.2)
    (fun m => (⟨m / 1792 % 8, by omega⟩, ⟨m / 256 % 7, by omega⟩, ⟨m % 256, by omega⟩))
    (fun i => by have := i.1.2; have := i.2.1.2; have := i.2.2.2; omega)
    (fun i => by
      have := i.1.2; have := i.2.1.2; have := i.2.2.2
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))
    (fun m hm => by dsimp only; omega) (by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin])
    (unifNat 8380417) 0 (fun x : Nat => ((x : Int) : Zq)) univ (fun _ _ => mem_univ _)
    (fun b _ => by
      have lt : b.val < 8380417 := ZMod.val_lt b
      rw [card, ← Rejected.Fips.cast_val b]
      exact point_nat (fun x : Nat => ((x : Int) : Zq))
        (fun y hy z => by have := Rejected.Fips.cast_inj z (by omega) (by omega); omega) lt)
    fun f => G fun r l j => f (r, l, j)
  have e : ∀ v : Nat → Nat, rejA (matOf v) = fun (r : Fin 8) (l : Fin 7) (j : Fin 256) => (((v (256 * (7 * r + l) + j) : Nat) : Int) : Zq) :=
    fun v => funext fun r => funext fun l => funext fun j => by
      unfold rejA matOf
      rw [Sig.Polys.coef_ofInts _ j.2, ZMod.intCast_eq_intCast_iff', Rejected.Fips.hq]
      omega
  unfold matLaw
  rw [E_map]
  simp only [e]
  refine h.trans ?_
  let k : (Fin 8 × Fin 7 × Fin 256 → Zq) ≃ Rejected.Mat 8 7 :=
    ⟨fun f r l j => f (r, l, j), fun M i => M i.1 i.2.1 i.2.2, fun _ => rfl, fun _ => rfl⟩
  unfold avg
  rw [Fintype.piFinset_univ, card_univ, card_univ]
  refine congrArg₂ (· / ·) (sum_equiv k (fun _ => by simp only [mem_univ]) fun _ _ => ?_) (congrArg _ (Fintype.card_congr k))
  rfl
end
end MlDsa.Signer.Lat
