import Model.Layer
import Model.PE.LawGen
/-! Exponential moments of Gauss, of sums of draws, and Markov's bound. -/
namespace Threshold.Moulin.Hon.Mo
open E2E Skel Skel.Dist Sig

theorem lsum_cast (F : Nat → Int) : ∀ N, Skel.lsum (List.range N) (fun x => ((F x : Int) : Rat)) = ((sumTo N F : Int) : Rat)
  | 0 => by simp [Skel.lsum, sumTo]
  | N + 1 => by
    rw [List.range_succ, lsum_append, lsum_cast F N, sumTo_succ, Rat.intCast_add]
    simp only [Skel.lsum, Rat.add_zero]
theorem split_at (G : Int → Rat) (y : Int) (h : -155 ≤ y ∧ y ≤ 155) :
    G y = Skel.lsum (List.range 311) fun i => (((iv (y = (i : Int) - 155) : Int) : Int) : Rat) * G ((i : Int) - 155) := by
  have m : (y + 155).toNat ∈ List.range 311 := List.mem_range.2 (by omega)
  have e := lsum_ite_eq List.nodup_range m fun i => G ((i : Int) - 155)
  rw [show (((y + 155).toNat : Nat) : Int) - 155 = y by omega] at e
  rw [← e]
  refine lsum_congr fun i _ => ?_
  unfold iv
  by_cases c : (y + 155).toNat = i
  · rw [if_pos c, if_pos (by omega)]; simp
  · rw [if_neg c, if_neg (by omega)]; simp
theorem unif_E (N : Nat) (g : Nat → Int) (hg : ∀ x, -155 ≤ g x ∧ g x ≤ 155) (G : Int → Rat) :
    (unifNat N).E (fun x => G (g x)) = Skel.lsum (List.range 311) fun i =>
      (N : Rat)⁻¹ * ((sumTo N fun x => (iv (g x = (i : Int) - 155) : Int) : Int) : Rat) * G ((i : Int) - 155) := by
  rw [E_congr _ fun x => split_at G (g x) (hg x), E_lsum]
  refine lsum_congr fun i _ => ?_
  rw [E_mul_right]; unfold unifNat
  rw [E_unif, lsum_cast, List.length_range]
def cnt (i : Nat) : Rat := ((2 ^ 128 : Nat) : Rat)⁻¹ *
  (((if (i : Int) - 155 = 0 then 2 ^ 128 - 2 * 164999023481687556270983098898619259518 else (gaussM ((i : Int) - 155).natAbs : Int)) : Int) : Rat)
theorem gauss_E (G : Int → Rat) : gaussLaw.E G = Skel.lsum (List.range 311) fun i => cnt i * G ((i : Int) - 155) := by
  unfold gaussLaw
  rw [E_map, unif_E _ _ (gauss_range gaussM)]
  refine lsum_congr fun i hi => ?_
  have := List.mem_range.1 hi
  rw [gauss_count gaussM (by rw [gauss_ends.1]; decide) _ (by omega), gauss_ends.1]
  rfl

def pw (B β : Rat) (g : Int) : Rat := if 0 ≤ g then B ^ g.toNat else β ^ (-g).toNat
def mom (B β : Rat) : Rat := Skel.lsum (List.range 311) fun i => cnt i * pw B β ((i : Int) - 155)
theorem inv_le {y z : Rat} (hy : 0 < y) (h : 1 ≤ z * y) : y⁻¹ ≤ z := by
  have a := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.2 hy))
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel y (Rat.ne_of_gt hy), Rat.mul_one] at a
  exact a
section
variable {ρ B β : Rat} {a : Nat} (hρ : 0 < ρ) (hB : ρ ^ a ≤ B) (hβ : 1 ≤ β * ρ ^ a)
include hρ hB in
theorem up_le (k : Nat) : ρ ^ ((a : Int) * (k : Int)) ≤ B ^ k := by
  rw [← Int.natCast_mul, Rat.zpow_natCast, pow_mul']
  exact pow_le_pow_left (Rat.pow_nonneg (Rat.le_of_lt hρ)) hB k
include hρ hβ in
theorem dn_le (k : Nat) : ρ ^ (-((a : Int) * (k : Int))) ≤ β ^ k := by
  rw [Rat.zpow_neg, ← Int.natCast_mul, Rat.zpow_natCast, pow_mul']
  refine inv_le (Rat.pow_pos (Rat.pow_pos hρ)) ?_
  rw [← mul_pow']; exact one_le_pow hβ k
include hρ hB hβ in
theorem pw_le (g : Int) : ρ ^ ((a : Int) * g) ≤ pw B β g ∧ ρ ^ (-((a : Int) * g)) ≤ pw β B g := by
  unfold pw
  by_cases c : 0 ≤ g
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le c
    simp only [c, if_true, Int.toNat_natCast]
    exact ⟨up_le hρ hB k, dn_le hρ hβ k⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -g by omega)
    obtain rfl : g = -(k : Int) := by omega
    simp only [c, if_false, Int.neg_neg, Int.toNat_natCast, Int.mul_neg]
    exact ⟨dn_le hρ hβ k, up_le hρ hB k⟩
include hρ hB hβ in
theorem gauss_mom : gaussLaw.E (fun g => ρ ^ ((a : Int) * g)) ≤ mom B β ∧ gaussLaw.E (fun g => ρ ^ (-((a : Int) * g))) ≤ mom β B :=
  ⟨Rat.le_trans (E_mono _ fun g => (pw_le hρ hB hβ g).1) (le_of_eq' (gauss_E _)),
   Rat.le_trans (E_mono _ fun g => (pw_le hρ hB hβ g).2) (le_of_eq' (gauss_E _))⟩
end

def prodN (c : Nat → Rat) : Nat → Rat | 0 => 1 | n + 1 => prodN c n * c n
theorem prodN_const (c : Rat) : ∀ n, prodN (fun _ => c) n = c ^ n
  | 0 => (Rat.pow_zero c).symm
  | n + 1 => by rw [prodN, prodN_const c n, Rat.pow_succ]
theorem draws_mom {α : Type} (d : Dist α) (z : α) {ρ : Rat} (hρ : 0 < ρ) (φ : Nat → α → Int) (c : Nat → Rat) :
    ∀ n, (∀ i, i < n → d.E (fun x => ρ ^ φ i x) ≤ c i) → (draws d z n).E (fun e => ρ ^ sumTo n fun i => φ i (e i)) ≤ prodN c n
  | 0, _ => by
    show (Dist.pure _).E _ ≤ 1
    rw [E_pure, sumTo_zero, Rat.zpow_zero]; exact Rat.le_refl
  | n + 1, h => by
    have ih := draws_mom d z hρ φ c n fun i hi => h i (by omega)
    have p := fun k : Int => Rat.le_of_lt (Rat.zpow_pos (n := k) hρ)
    unfold draws at ih ⊢
    rw [PE.prodF_succ]
    have e : ∀ (e : Nat → α) x, ρ ^ (sumTo (n + 1) fun i => φ i (setAt e n x i)) = ρ ^ (sumTo n fun i => φ i (e i)) * ρ ^ φ n x := fun e x => by
      rw [sumTo_succ, Rat.zpow_add (Rat.ne_of_gt hρ), setAt_self, sumTo_congr fun i hi => by rw [setAt_ne e x (show i ≠ n by omega)]]
    simp only [e, E_mul_left, E_mul_right]
    exact mul_le_mul' ih (h n (by omega)) (E_nonneg _ fun _ => p _) (E_nonneg _ fun _ => p _)

theorem bern_lo {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 1 + n * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := Rat.mul_le_mul_of_nonneg_right (bern_lo hx n) (show 0 ≤ 1 + x by grind)
    have q : 0 ≤ (n : Rat) * x * x := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hx) hx
    rw [Rat.pow_succ, Rat.natCast_add]
    generalize (1 + x) ^ n = y at *
    generalize (n : Rat) = m at *
    simp only [Rat.natCast_ofNat] at *
    grind
theorem bern_hi {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, (1 + x) ^ n * (1 - n * x) ≤ 1
  | 0 => by simp; grind
  | n + 1 => by
    have ih := bern_hi hx n
    have p : 0 ≤ (1 + x) ^ n := Rat.pow_nonneg (by grind)
    have q : 0 ≤ (1 + x) ^ n * (((n : Rat) + 1) * x * x) :=
      Rat.mul_nonneg p (Rat.mul_nonneg (Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg (by decide)) hx) hx)
    rw [Rat.pow_succ, Rat.natCast_add]
    generalize (1 + x) ^ n = y at *
    generalize (n : Rat) = m at *
    simp only [Rat.natCast_ofNat] at *
    grind
theorem pow_lo {x : Rat} (hx : 0 ≤ x) {c m a : Nat} (h : c * m ≤ a) : (1 + c * x) ^ m ≤ (1 + x) ^ a :=
  Rat.le_trans (pow_le_pow_left (Rat.add_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg hx)) (bern_lo hx c) m)
    (by rw [← pow_mul']; exact pow_le_pow_right (by grind) h)
theorem pow_hi {x u : Rat} (hx : 0 ≤ x) {c m a : Nat} (h : a ≤ c * m) (h0 : 0 < 1 - c * x) (hu : 1 ≤ u * (1 - c * x)) : (1 + x) ^ a ≤ u ^ m := by
  refine Rat.le_trans (pow_le_pow_right (by grind) h) ?_
  rw [pow_mul']
  have p : 0 ≤ (1 + x) ^ c := Rat.pow_nonneg (by grind)
  refine pow_le_pow_left p ?_ m
  have b := bern_hi hx c
  generalize (1 + x) ^ c = y at *
  generalize 1 - c * x = w at *
  refine Rat.le_of_mul_le_mul_right (Rat.le_trans b hu) h0
theorem one_le {x : Rat} (hx : 0 ≤ x) : 1 ≤ 1 + x ∧ 0 < 1 + x := by grind
theorem markov {ρ L : Rat} (hρ : 1 ≤ ρ) {T : Nat} (hL : L ≤ ρ ^ T) (S : Int) :
    L * ind (decide (T < S.natAbs)) ≤ ρ ^ S + ρ ^ (-S) := by
  have h0 : 0 < ρ := by grind
  have p := Rat.le_of_lt (Rat.zpow_pos (n := S) h0)
  have q := Rat.le_of_lt (Rat.zpow_pos (n := -S) h0)
  by_cases c : T < S.natAbs
  · have m := Rat.le_trans hL (pow_le_pow_right hρ (Nat.le_of_lt c))
    rw [← Rat.zpow_natCast] at m
    simp only [c, decide_true, ind, if_true, Rat.mul_one]
    rcases Int.natAbs_eq S with e | e
    · rw [← e] at m; grind
    · rw [show ((S.natAbs : Nat) : Int) = -S by omega] at m; grind
  · simp only [c, decide_false, ind, Bool.false_eq_true, if_false, Rat.mul_zero]; grind
end Threshold.Moulin.Hon.Mo
