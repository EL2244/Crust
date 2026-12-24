import Complete.Digits
import Complete.Pin
/-! In each slot, the places 16 i carry the powers of one root of order 32, up to sign. So a short polynomial takes a given value in a
slot with a chance that the counts of Digits bound. -/
namespace MlDsa.Complete
open Lean.Grind Sig Sig.NP Digits Skel Skel.Dist Classical
open Sig.Polys (ofInts)
open Sig.Codec (ζ ζ_pow_256)
open Problems (polysQ unifNat draws)
attribute [local instance] Semiring.natCast Ring.intCast

/-- The place that carries the power j of the root in slot k. -/
def place (k j : Nat) : Nat := 16 * (j * (2 * k + 1) ^ 3 % 16)
theorem place_lt (k j : Nat) : place k j < 256 := by unfold place; omega
theorem place_inj : ∀ k < 256, ∀ j < 16, ∀ j' < 16, place k j = place k j' → j = j' := by decide +kernel
theorem place_num : ∀ k < 256, ∀ j < 16, powMod 1753 ((2 * k + 1) * place k j) 8380417 = root ^ j % 8380417 ∨
    powMod 1753 ((2 * k + 1) * place k j) 8380417 = (8380417 - root ^ j % 8380417) % 8380417 := by decide +kernel
theorem place_pow {k j : Nat} (hk : k < 256) (hj : j < 16) :
    (ζ ^ (2 * k + 1)) ^ place k j = (root : Fq) ^ j ∨ (ζ ^ (2 * k + 1)) ^ place k j = -(root : Fq) ^ j := by
  have a : ((ζ ^ (2 * k + 1)) ^ place k j).val = powMod 1753 ((2 * k + 1) * place k j) 8380417 := by
    rw [← Sig.pow_mul', ZP.val_pow, powMod_eq]; rfl
  have b : ((root : Fq) ^ j).val = root ^ j % 8380417 := by rw [← Semiring.natCast_pow]; rfl
  refine (place_num k hk j hj).imp (fun e => ZP.ext ?_) fun e => ZP.ext ?_
  · rw [a, b, e]
  · rw [a, ZP.val_neg, b, e]
theorem slot_eq (k : Nat) (v : Nat → Int) (l : Nat) :
    slot ζ k (polysQ v l) = sumTo 256 fun i => (v (256 * l + i) : Fq) * (ζ ^ (2 * k + 1)) ^ i :=
  sumTo_congr fun i hi => by rw [polysQ, ofInts, coeff_ofCoeffs _ hi]
theorem slot_set (k : Nat) (v : Nat → Int) (l : Nat) {p : Nat} (hp : p < 256) (x : Int) : slot ζ k (polysQ (setAt v (256 * l + p) x) l) =
    slot ζ k (polysQ (setAt v (256 * l + p) 0) l) + (x : Fq) * (ζ ^ (2 * k + 1)) ^ p := by
  rw [slot_eq, slot_eq, ← if_pos (c := p = p) (e := 0) (t := (x : Fq) * (ζ ^ (2 * k + 1)) ^ p) rfl,
    ← sumTo_single 256 p (fun i => if i = p then (x : Fq) * (ζ ^ (2 * k + 1)) ^ p else 0) hp fun i _ n => if_neg n, ← sumTo_add]
  refine sumTo_congr fun i _ => ?_
  by_cases c : i = p
  · rw [c, setAt_self, setAt_self, if_pos rfl, Ring.intCast_zero]; grind
  · rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega), if_neg c]; grind
theorem slot_other (k : Nat) (v : Nat → Int) {l l' p : Nat} (h : l' < l) (x : Int) :
    slot ζ k (polysQ (setAt v (256 * l + p) x) l') = slot ζ k (polysQ v l') := by
  rw [slot_eq, slot_eq]
  exact sumTo_congr fun i hi => by rw [setAt_ne _ _ (by omega)]

/-- Uniform on -η, …, η. -/
def small (η : Nat) : Dist Int := (unifNat (2 * η + 1)).map fun x : Nat => (x : Int) - η
theorem small_rev (η : Nat) (g : Int → Rat) : (small η).E g = (unifNat (2 * η + 1)).E fun x : Nat => g (η - x) := by
  rw [small, E_map, unifNat, Problems.PF.unif_perm (List.reverse_perm _).symm, List.range_eq_range', List.reverse_range', Problems.PF.unif_map,
    ← List.range_eq_range']
  refine E_congr_supp fun x hx => congrArg g ?_
  have := List.mem_range.1 (Orc.unif_supp hx)
  omega
theorem small_neg (η : Nat) (g : Int → Rat) : (small η).E (fun x => g (-x)) = (small η).E g := by
  rw [small_rev η g, small, E_map]
  exact E_congr _ fun x => congrArg g (by omega)
theorem cast_total (f : Nat → Nat) : ∀ n, ((total f n : Nat) : Rat) = lsum (List.range n) fun e => (f e : Rat)
  | 0 => rfl
  | n + 1 => by rw [total, Rat.natCast_add, cast_total f n, List.range_succ, lsum_append]; simp
/-- The chance that y plus the terms at j places is zero. -/
noncomputable def hits (η k l j : Nat) : Fq → Rat := ((List.range j).map fun j => 256 * l + place k j).foldl
  (fun f i y => (small η).E fun x => f (y + (x : Fq) * (ζ ^ (2 * k + 1)) ^ (i - 256 * l))) fun y => ind (decide (y = 0))
theorem hits_eq (η l : Nat) {k : Nat} (hk : k < 256) (j : Nat) (hj : j ≤ 16) :
    ∃ z : Fq, ∀ y, hits η k l j y * (2 * η + 1 : Nat) ^ j = count 8380417 (2 * η + 1) root j (y + z).val := by
  induction j with
  | zero =>
    refine ⟨0, fun y => ?_⟩
    rw [Rat.pow_zero, Rat.mul_one, Semiring.add_zero, count]
    show ind (decide (y = 0)) = _
    by_cases c : y = 0
    · rw [decide_eq_true c, c, if_pos ZP.val_zero]; rfl
    · rw [decide_eq_false c, if_neg fun e => c (ZP.ext (e.trans ZP.val_zero.symm))]; rfl
  | succ j ih =>
    obtain ⟨z, ih⟩ := ih (by omega)
    refine ⟨z + (η : Fq) * (root : Fq) ^ j, fun y => ?_⟩
    have a : hits η k l (j + 1) y = (small η).E fun x => hits η k l j (y + (x : Fq) * (root : Fq) ^ j) := by
      rw [hits, List.range_succ, List.map_append, List.foldl_append, ← hits]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel_left]
      rcases place_pow hk (show j < 16 by omega) with e | e <;> rw [e]
      rw [← small_neg]
      exact E_congr _ fun x => congrArg _ (by rw [Ring.intCast_neg]; grind)
    have n : ((2 * η + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (Nat.succ_pos _))
    rw [a, small_rev, Rat.pow_succ, ← Rat.mul_assoc, ← E_mul_right, count, cast_total, lsum_eq_length_mul_unif, List.length_range, Rat.mul_comm]
    refine congrArg _ (E_congr _ fun e => (ih _).trans (congrArg _ (congrArg _ ?_)))
    have r : ((root : Fq) ^ j).val = root ^ j % 8380417 := by rw [← Semiring.natCast_pow]; rfl
    have m : ((e : Fq) * (root : Fq) ^ j).val = e * (root ^ j % 8380417) % 8380417 := by rw [ZP.val_mul, r, ZP.val_natCast, Nat.mod_mul_mod]
    rw [show y + (((η : Int) - (e : Int) : Int) : Fq) * (root : Fq) ^ j + z = y + (z + (η : Fq) * (root : Fq) ^ j) + -((e : Fq) * (root : Fq) ^ j) by
      rw [Ring.intCast_sub, Ring.intCast_natCast, Ring.intCast_natCast]; grind, ZP.val_add, ZP.val_neg, m]
    have := Nat.mod_lt (e * (root ^ j % 8380417)) (show 0 < 8380417 by decide)
    omega
/-- The chance that the first ℓ polynomials are zero in slot k. -/
theorem zero_le {η m M N k : Nat} (hk : k < 256) (hm : m ≤ 16) (hM : ∀ y < 8380417, count 8380417 (2 * η + 1) root m y ≤ M) (ℓ : Nat)
    (hN : 256 * ℓ ≤ N) : (draws (small η) 0 N).Pr (fun v => decide (∀ l < ℓ, slot ζ k (polysQ v l) = 0)) ≤
      ((M : Rat) / (2 * η + 1 : Nat) ^ m) ^ ℓ := by
  have p : (0 : Rat) < (2 * η + 1 : Nat) ^ m := Rat.pow_pos (Rat.natCast_pos.2 (Nat.succ_pos _))
  have b := div_nonneg' (Rat.natCast_nonneg (a := M)) (Rat.le_of_lt p)
  induction ℓ with
  | zero => rw [Rat.pow_zero]; exact E_test_le_one _ (test_ind _)
  | succ ℓ ih =>
    rw [Rat.pow_succ]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (ih (by omega)) b)
    refine Rat.le_trans (le_of_eq' (E_congr _ fun v => ?_)) (smooth (d := small η)
      ((Problems.PF.mass_map ..).trans (Problems.PF.unifNat_mass (Nat.succ_pos _))) (fun _ => 0) List.nodup_range 0
      (fun i x y => y + (x : Fq) * (ζ ^ (2 * k + 1)) ^ (i - 256 * ℓ)) (fun v => ind_nonneg (decide (∀ l < ℓ, slot ζ k (polysQ v l) = 0)))
      ((List.range m).map fun j => 256 * ℓ + place k j) (FinSum.nodup_map_of_injOn _ List.nodup_range fun a ha b hb e => ?_) (fun i hi => ?_)
      (fun v => slot ζ k (polysQ v ℓ)) (fun i hi v x => ?_) (fun y => ind (decide (y = 0))) fun y => ?_)
    · by_cases c : ∀ l < ℓ, slot ζ k (polysQ v l) = 0
      · rw [decide_eq_true c, ind_true, Rat.one_mul]
        exact congrArg ind (decide_eq_decide.2 ⟨fun h => h ℓ (Nat.lt_succ_self ℓ), fun h l hl => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim (c l) (· ▸ h)⟩)
      · rw [decide_eq_false c, ind_false, Rat.zero_mul]
        exact congrArg ind (decide_eq_false fun h => c fun l hl => h l (Nat.lt_succ_of_lt hl))
    · exact place_inj k hk a (by have := List.mem_range.1 ha; omega) b (by have := List.mem_range.1 hb; omega) (by omega)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      have := place_lt k j
      exact ⟨List.mem_range.2 (by omega), fun v x => congrArg ind (decide_eq_decide.2 (forall_congr' fun l => forall_congr' fun hl => by
        rw [slot_other k v hl]))⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      rw [Nat.add_sub_cancel_left]
      exact slot_set k v ℓ (place_lt k j) x
    · obtain ⟨z, e⟩ := hits_eq η ℓ hk m hm
      refine Rat.le_of_mul_le_mul_right (Rat.le_trans (le_of_eq' (e y)) ?_) p
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt p), Rat.mul_one]
      exact Rat.natCast_le_natCast.2 (hM _ (ZP.val_lt _))
end MlDsa.Complete
