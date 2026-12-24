import Complete.Signs
/-! The mean of a product of weights over the places of the signs. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc
open Problems (unifNat)
open Problems.PF (unifNat_mass E_one)

/-- Where the sign at place p ends. -/
def pull : List Nat → Nat → Nat → Nat
  | [], _, p => p
  | j :: rest, i, p => if 256 ≤ i then p else if i < j then pull rest i p else pull rest (i + 1) (if p = j then i else p)
theorem places_eq (b : List Nat) (i : Nat) (ps : List Nat) : places b i ps = ps.map (pull b i) ++ places b i [] := by
  induction b generalizing i ps with
  | nil => simp [places, show pull [] i = id from rfl]
  | cons j b ih =>
    rw [places, places, show pull (j :: b) i = fun p => pull (j :: b) i p from rfl]
    simp only [pull]
    split
    · simp
    · split
      · exact ih i ps
      · rw [ih, ih _ (move [] i j)]; simp [move]
theorem sum_pull {f : Nat → Rat} (hf : ∀ p, 0 ≤ f p) (b : List Nat) (i : Nat) (hi : i ≤ 256) :
    lsum (List.range i) (fun p => f (pull b i p)) ≤ lsum (List.range 256) f := by
  have base : ∀ i ≤ 256, lsum (List.range i) f ≤ lsum (List.range 256) f := fun i hi => by
    have := lsum_nonneg (u := (List.range (256 - i)).map (i + ·)) fun p _ => hf p
    rw [show 256 = i + (256 - i) by omega, List.range_add, lsum_append]; grind
  induction b generalizing i with
  | nil => exact base i hi
  | cons j b ih =>
    simp only [pull]
    split
    · exact base i hi
    · split
      · exact ih i hi
      · refine Rat.le_trans ?_ (ih (i + 1) (by omega))
        rw [List.range_succ, lsum_append, lsum_cons, lsum_nil, Rat.add_zero]
        generalize pull b (i + 1) = π
        have k : lsum (List.range i) (fun p => if j = p then f (π i) else 0) ≤ f (π i) := by
          by_cases c : j ∈ List.range i
          · exact le_of_eq' (lsum_ite_eq List.nodup_range c fun _ => f (π i))
          · rw [lsum_congr (g := fun _ => 0) fun p hp => if_neg fun e : j = p => c (e ▸ hp), lsum_zero]; exact hf _
        refine Rat.le_trans (lsum_le (g := fun p => f (π p) + if j = p then f (π i) else 0) fun p _ => ?_) ?_
        · have := hf (π p)
          by_cases c : p = j
          · rw [if_pos c, if_pos c.symm]; grind
          · rw [if_neg c, if_neg fun e => c e.symm, Rat.add_zero]; exact Rat.le_refl
        · rw [lsum_add]; exact Rat.add_le_add_left.2 k
/-- The bound with k places left to fill. -/
def most (m : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => (1 + m / (256 - k : Nat)) * most m k
theorem one_le_most {m : Rat} (hm : 0 ≤ m) : ∀ k, 1 ≤ most m k
  | 0 => Rat.le_refl
  | k + 1 => by
    have := div_nonneg' hm (Rat.natCast_nonneg (a := 256 - k))
    have := mul_le_mul' (show 1 ≤ 1 + m / (256 - k : Nat) by grind) (one_le_most hm k) zero_le_one' zero_le_one'
    rwa [Rat.one_mul] at this
theorem prod_nonneg {α : Type} {f : α → Rat} (h : ∀ a, 0 ≤ f a) : ∀ l, 0 ≤ prod f l
  | [] => zero_le_one'
  | a :: l => Rat.mul_nonneg (h a) (prod_nonneg h l)
theorem prod_le {α : Type} {f g : α → Rat} (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a) : ∀ l, prod f l ≤ prod g l
  | [] => Rat.le_refl
  | a :: l => mul_le_mul' (h a) (prod_le h0 h l) (h0 a) (prod_nonneg h0 l)
theorem mean_places {f : Nat → Rat} {m : Rat} (hf : ∀ p, 0 ≤ f p) (hm : lsum (List.range 256) f ≤ m) (n k : Nat) (hk : k ≤ 256) :
    (iid (unifNat 256) n).E (fun b => prod (fun p => 1 + f p) (places b (256 - k) [])) ≤ most m k := by
  have m0 : 0 ≤ m := Rat.le_trans (lsum_nonneg fun p _ => hf p) hm
  induction n generalizing k with
  | zero => rw [iid, E_pure]; exact one_le_most m0 k
  | succ n ih =>
    rw [iid_cons, E_comm]
    cases k with
    | zero => exact E_le_const _ zero_le_one' fun _ _ => E_le_const _ zero_le_one' fun _ _ => Rat.le_refl
    | succ k =>
      let P := fun i b => prod (fun p => 1 + f p) (places b i [])
      have one : ∀ b, (unifNat 256).E (fun j => P (256 - (k + 1)) (j :: b)) ≤
          (256 : Rat)⁻¹ * (((256 - k : Nat) + m) * P (256 - k) b + k * P (256 - (k + 1)) b) := fun b => by
        have s := Rat.le_trans (sum_pull hf b (256 - k) (by omega)) hm
        have p : 0 ≤ P (256 - k) b := prod_nonneg (fun p => by have := hf p; grind) _
        rw [unifNat, E_unif, List.length_range, show List.range 256 = List.range (256 - k + k) by rw [Nat.sub_add_cancel (by omega)],
          List.range_add, lsum_append, lsum_map,
          lsum_congr (g := fun j => (1 + f (pull b (256 - k) j)) * P (256 - k) b) (fun j hj => by
            have := List.mem_range.1 hj
            simp only [P, places]
            rw [if_neg (by omega), if_neg (by omega), show 256 - (k + 1) + 1 = 256 - k by omega, places_eq]; rfl),
          lsum_congr (u := List.range k) (g := fun _ => P (256 - (k + 1)) b) (fun j _ => by
            simp only [P, places]
            rw [if_neg (by omega), if_pos (by omega)]), lsum_mul_right, lsum_add, lsum_const, lsum_const, List.length_range, List.length_range]
        refine Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_right ?_ p)) (by decide +kernel)
        grind
      refine Rat.le_trans (E_mono _ one) ?_
      rw [E_mul_left, E_add, E_mul_left, E_mul_left]
      have a := Rat.mul_le_mul_of_nonneg_left (ih k (by omega)) (Rat.add_nonneg (Rat.natCast_nonneg (a := 256 - k)) m0)
      have b := Rat.mul_le_mul_of_nonneg_left (ih (k + 1) hk) (Rat.natCast_nonneg (a := k))
      have c : ((256 - k : Nat) : Rat) + k = 256 := by rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]; rfl
      have d : ((256 - k : Nat) : Rat) ≠ 0 := by rw [Ne, Rat.natCast_eq_zero_iff]; omega
      have e : (((256 - k : Nat) : Rat) + m) * most m k = (256 - k : Nat) * most m (k + 1) := by rw [most]; grind
      simp only [P]
      rw [e] at a
      generalize ((256 - k : Nat) : Rat) = x at *
      have : x * most m (k + 1) + k * most m (k + 1) = 256 * most m (k + 1) := by rw [← c]; grind
      grind
end MlDsa.Complete
