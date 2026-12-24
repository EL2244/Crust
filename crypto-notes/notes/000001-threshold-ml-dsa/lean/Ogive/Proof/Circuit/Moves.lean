import Ogive.Proof.Circuit.Plays
import Ogive.Proof.Circuit.Models
import Ogive.Proof.Integers.Kit
/-! # A control: one false string inside the circuit moves the law of the number -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common Ints.Kit

theorem kit_mass {ρ : Row} {a : ℕ} {n thr al : List ℕ} (tab : (Alias.of (lowMasses ρ.g)).thr = thr ∧ (Alias.of (lowMasses ρ.g)).alias = al) (h : Ints.Kit.Table ρ.g a n thr al)
    (hL : 2 ≤ ρ.links) {k : ℕ} (hk : k < 2 ^ ρ.g) : ρ.kitLaw k = .ofReal (n.getD k 0 / 2 ^ (80 + ρ.g)) * 2⁻¹ := by
  have num (idx coin b) : ρ.number idx coin b =
      (if ones b = ρ.links then 2 ^ ρ.g - 1 else Ints.Kit.pick thr al idx (ones coin)) + 2 ^ ρ.g * min (ones b) (ρ.links - 1) := by
    rw [Row.number, tab.1, tab.2]; rfl
  rw [← mean_ind_eq, Row.kitLaw, mean_map', mean_unif_prod]
  simp only [mean_unif_prod, num, Ints.Kit.chain (h.lt _ _) (show 0 < ρ.links by omega), mean_add, mean_mul_const, mean_const]
  rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, h.mass hk, if_pos (by omega), ind_neg (by nlinarith), zero_mul, add_zero, zero_add, pow_one]
theorem kit_lt {ρ : Row} (h : Shaped ρ) : ρ.kitLaw (2 ^ (ρ.g - 1)) < ρ.kitLaw 0 := by
  have key {a n thr al} (tab : (Alias.of (lowMasses ρ.g)).thr = thr ∧ (Alias.of (lowMasses ρ.g)).alias = al) (t : Ints.Kit.Table ρ.g a n thr al) (hL : 2 ≤ ρ.links)
      (h0 : 0 < ρ.g) (lt : n.getD (2 ^ (ρ.g - 1)) 0 < n.getD 0 0) : ρ.kitLaw (2 ^ (ρ.g - 1)) < ρ.kitLaw 0 := by
    rw [kit_mass tab t hL (Nat.pow_lt_pow_right one_lt_two (by omega)), kit_mass tab t hL (Nat.two_pow_pos _)]
    refine ENNReal.mul_lt_mul_left (by simp) (by simp) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_)
    gcongr
  have hL : 2 ≤ ρ.links := by unfold Row.links; rcases h.cases with e | e | e | e <;> simp [e.1, e.2.1, e.2.2]
  rcases (show ρ.g = 3 ∨ ρ.g = 4 by rcases h.cases with e | e | e | e <;> simp [e.1]) with e | e
  · exact key (e ▸ table_three) (e ▸ Ints.Kit.three) hL (by omega) (by rw [e]; decide)
  · exact key (e ▸ table_four) (e ▸ four) hL (by omega) (by rw [e]; decide)
theorem numeral_flip {n j : ℕ} (hj : j < n) {x y : ℕ → ZMod 2} (h : ∀ i < n, y i = x i + if i = j then 1 else 0) : numeral n y = numeral n x ^^^ 2 ^ j := by
  rw [← numeral_bits (Nat.xor_lt_two_pow (numeral_lt n x) (Nat.pow_lt_pow_right one_lt_two hj))]
  refine numeral_congr fun i hi => ?_
  rw [h i hi, ← testBit_numeral x hi, Nat.testBit_xor, Nat.testBit_two_pow]
  cases (numeral n x).testBit i <;> by_cases e : i = j <;> simp [bit, e, eq_comm (a := j), CharTwo.add_self_eq_zero]
theorem flip_low {ρ : Row} (h : Shaped ρ) : ρ.g - 1 < ρ.bits ∧ ∀ E < 128, (E + ρ.lo) ^^^ 2 ^ (ρ.g - 1) = (E ^^^ 2 ^ (ρ.g - 1)) + ρ.lo := by
  unfold Row.lo
  rcases h.cases with e | e | e | e <;> simp only [e.1, e.2.1, e.2.2] <;> decide +kernel
attribute [local irreducible] made early
theorem moves : Moves := fun ρ h => ⟨kit_lt h, fun J c s => by
  have ord := (counts ρ h).1
  obtain ⟨t₀, first, lt, low, w, hw, e⟩ := (forms ρ h).flip
  obtain ⟨n₁, n₂, n₃, -⟩ := three c
  let δ : (circuit ρ).Strings J := fun t => if t.val = t₀ then 1 else 0
  let s' := update s c ((s c).1, (s c).2 + δ)
  refine ⟨_, mine_follows ord c s', fun a pad x hx n => ?_⟩
  have told := hx.told_eq; have heard := hx.heard_eq
  rw [update_of_ne n₁.symm] at told; rw [update_of_ne n₃] at heard
  have link : (x (c + 2)).2.z = (x (c + 1)).1.z := hx.changed.trans (add_eq_left.2 (ext_sum_zero.2 rfl))
  have off (t) (ht : t < (circuit ρ).size) : (x (c + 1)).2.z t = (circuit ρ).term c (x (c + 1)).2 (x (c + 2)).1 t + if t = t₀ then 1 else 0 := by
    have := mine_meets ord c s' ((circuit ρ).seen c pad x).1 t ht
    simp only [s', update_self, update_of_ne n₂, Circuit.term_eq, ext_add, Pi.add_apply, show ext δ t = if t = t₀ then 1 else 0 from dif_pos ht] at this
    rw [told, heard, Circuit.term_eq, add_right_comm, add_right_comm _ _ (ite ..)]
    exact this.trans (congrArg _ (Circuit.cross_congr rfl rfl (ord.reads ht fun _ _ => ⟨rfl, rfl⟩)))
  refine ⟨fun k => ?_, fun v => ?_⟩
  · have := congrFun (add_eq_left.1 ((off t₀ lt).symm.trans (k.2 t₀ lt))) n
    rw [if_pos rfl] at this; exact one_ne_zero this
  let R g := ext (update s (c + 1) a g).1
  let Z t := ∑ g, (beside c x g).z t
  have eq (t) (ht : t < (circuit ρ).size) : Z t = Gate.value R Z ((circuit ρ).gates.getD t []) + if t = t₀ then 1 else 0 := by
    rw [← show (fun g => (beside c x g).bit) = R from funext hx.bits, ← sum_term, sum_from c, ← hx.others link n₁ t ht, ← hx.others link n₂ t ht]
    simp only [Z, sum_from c, beside, if_true, if_neg n₂, off t ht]; abel
  have below (t) : t ≤ t₀ → Z t = ((circuit ρ).plain R).getD t 0 + if t = t₀ then 1 else 0 := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      rw [eq t (by omega), show ((circuit ρ).plain R).getD t 0 = _ from ord.plain R t (by omega), Gate.value_congr (z' := (((circuit ρ).plain R).getD · 0))
        (ord.reads (by omega) fun u hu => by rw [ih u hu (by omega), if_neg (by omega), add_zero])]
  have same {w : Wire} (hw : w.most (· + 1) ≤ t₀) : w.value R Z = (circuit ρ).value R w :=
    Wire.value_congr (Wire.reads_of_most (fun u hu => by rw [below u (by omega), if_neg (by omega), add_zero]) hw)
  obtain ⟨-, len, num⟩ := number_clear h R n
  have small : drawn ρ R n < 128 := by
    have := num.symm.trans_lt ((numeral_lt _ _).trans_eq (congrArg (2 ^ ·) len))
    have := Nat.pow_le_pow_right two_pos (show ρ.bits ≤ 7 by rcases h.cases with e | e | e | e <;> omega); omega
  rw [← verdict_of h R n (z := Z) (good := (· ≠ t₀)) (fun t ht g => (eq t ht).trans (by rw [if_neg g, add_zero])) (fun t ht => by omega) ?_ v,
    ← show (fun g => (beside c x g).bit) = R from funext hx.bits, ← sum_pieces, Finset.sum_apply]
  · rfl
  rw [← (flip_low h).2 _ small, ← num]
  refine numeral_flip (len ▸ (flip_low h).1) fun i _ => ?_
  split_ifs with hi
  · rw [hi, e]
    show w.value R Z n + Z (t₀ + 0) n = w.value R _ n + ((circuit ρ).plain R).getD (t₀ + 0) 0 n + 1
    rw [same hw, add_zero, below t₀ le_rfl, if_pos rfl, add_assoc]; rfl
  · exact (congrFun (same (low i hi)) n).trans (add_zero _).symm⟩
end Ogive.Wires
