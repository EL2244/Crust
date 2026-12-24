import Orc.Octets
/-! Chernoff bounds for independent draws, and for the squares of the low parts of uniform residues. -/
namespace MlDsa.Complete
open Skel Skel.Dist
open Problems (unifNat draws tab)
open Orc (iid_add iid_take iid_supp iid_mass draws_iid)
variable {α : Type} {d : Dist α} {f : α → Nat} {b m : Rat}

theorem moment (hb : 0 ≤ b) (h : d.E (fun x => b ^ f x) ≤ m) : ∀ n, (iid d n).E (fun l => b ^ (l.map f).sum) ≤ m ^ n
  | 0 => by simp [iid, Rat.pow_zero]
  | n + 1 => by
    have m0 : 0 ≤ m := Rat.le_trans (E_nonneg _ fun _ => Rat.pow_nonneg hb) h
    rw [Rat.pow_succ m n]
    simp only [iid, E_bind, E_map, List.map_cons, List.sum_cons, pow_add', E_mul_left]
    refine Rat.le_trans (E_mono _ fun x => Rat.mul_le_mul_of_nonneg_left (moment hb h n) (Rat.pow_nonneg hb)) ?_
    rw [E_mul_right, Rat.mul_comm (m ^ n)]
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg m0)
/-- An event on which b^(sum) is at least c. -/
theorem markov (hb : 0 ≤ b) (h : d.E (fun x => b ^ f x) ≤ m) (n : Nat) {c : Rat} (hc : 0 < c) (p : List α → Bool)
    (hp : ∀ l, l.length = n → p l = true → c ≤ b ^ (l.map f).sum) : (iid d n).Pr p ≤ m ^ n / c := by
  have i := Rat.le_of_lt (Rat.inv_pos.2 hc)
  rw [Rat.div_def]
  refine Rat.le_trans (E_mono_supp (g := fun l => b ^ (l.map f).sum * c⁻¹) fun l hl => ?_) ?_
  · cases e : p l
    · exact Rat.mul_nonneg (Rat.pow_nonneg hb) i
    · have := Rat.mul_le_mul_of_nonneg_right (hp l (iid_supp hl).1 e) i
      rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt hc)] at this
  · rw [E_mul_right]; exact Rat.mul_le_mul_of_nonneg_right (moment hb h n) i
/-- n places from o on. -/
theorem window (hd : d.mass = 1) (a : α) {N o n : Nat} (h : o + n ≤ N) (G : List α → Rat) :
    (draws d a N).E (fun v => G (tab n fun j => v (o + j))) = (iid d n).E G := by
  obtain ⟨r, rfl⟩ : ∃ r, N = o + (n + r) := ⟨N - o - n, by omega⟩
  have e : ∀ v : Nat → α, (tab n fun j => v (o + j)) = ((tab (o + (n + r)) v).drop o).take n := fun v => by
    apply List.ext_getElem <;> simp [tab]
  simp only [e]
  rw [draws_iid d a _ fun l => G ((l.drop o).take n), iid_add,
    E_congr_supp (g := fun _ => (iid d n).E G) fun l hl => ?_, E_const, iid_mass hd, Rat.one_mul]
  simp only [List.drop_left' (iid_supp hl).1]
  exact iid_take hd (Nat.le_add_right n r) G

/-- The size of the low part of a residue a modulo 2^13. -/
def mag (a : Nat) : Nat := if a ≤ 4096 then a else 8192 - a
theorem mag_eq (x : Nat) : (Rounding.power2Round (x % 8380417 : Nat)).2.natAbs = mag (x % 8380417 % 8192) := by
  simp only [Rounding.power2Round_eq, Rounding.modpm, mag]
  split <;> split <;> omega
theorem mean_mod (n k : Nat) (F : Nat → Rat) : (unifNat (n * k + 1)).E (fun x => F (x % n)) =
    ((n * k + 1 : Nat) : Rat)⁻¹ * (k * lsum (List.range n) F + F 0) := by
  rw [unifNat, E_unif, List.length_range, List.range_succ, lsum_append,
    Problems.PF.lsum_range_mul k n fun a _ => F a, lsum_const, List.length_range]
  simp
theorem coarse (g : Nat) (hg : 0 < g) (l : List Nat) : l.sum ≤ g * ((l.map (· / g)).sum + l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := Nat.div_add_mod x g
    have := Nat.mod_lt x hg
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at *
    omega
/-- An upper bound on T (p / E)^k, with (p / E)^64 at most R / S. -/
def above (p E R S T k : Nat) : Nat := R ^ (k / 64) * p ^ (k % 64) * T / (S ^ (k / 64) * E ^ (k % 64)) + 1
theorem le_above {p E R S T : Nat} (hb : 0 ≤ b) (hp : b * E = p) (hR : b ^ 64 * S ≤ R) (h0 : 0 < S ∧ 0 < E) (k : Nat) :
    b ^ k * T ≤ above p E R S T k := by
  have d : 0 < S ^ (k / 64) * E ^ (k % 64) := Nat.mul_pos (Nat.pow_pos h0.1) (Nat.pow_pos h0.2)
  have a := Rat.natCast_le_natCast.2 (Nat.le_of_lt (Nat.lt_mul_div_succ (R ^ (k / 64) * p ^ (k % 64) * T) d))
  have c := Rat.mul_le_mul_of_nonneg_right (pow_le_pow_left (Rat.mul_nonneg (Rat.pow_nonneg hb) Rat.natCast_nonneg) hR (k / 64))
    (Rat.mul_nonneg (Rat.pow_nonneg (n := k % 64) (Rat.natCast_nonneg (a := p))) (Rat.natCast_nonneg (a := T)))
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.natCast_pos.2 d)
  rw [Rat.natCast_mul (S ^ _ * _), Rat.mul_comm] at a
  refine Rat.le_trans ?_ a
  simp only [Rat.natCast_mul, Rat.natCast_pow]
  conv => lhs; rw [← Nat.div_add_mod k 64, pow_add', pow_mul', Nat.div_add_mod]
  rw [mul_pow'] at c
  conv at c => lhs; rw [← hp, mul_pow']
  grind
theorem sum_above {p E R S T : Nat} (hb : 0 ≤ b) (hp : b * E = p) (hR : b ^ 64 * S ≤ R) (h0 : 0 < S ∧ 0 < E ∧ 0 < T) (f : Nat → Nat) (l : List Nat) :
    lsum l (fun a => b ^ f a) ≤ ((l.map fun a => above p E R S T (f a)).sum : Nat) / T := by
  have t : (0 : Rat) < T := Rat.natCast_pos.2 h0.2.2
  refine Rat.le_of_mul_le_mul_right ?_ t
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt t), Rat.mul_one, ← lsum_mul_right]
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have := le_above (T := T) hb hp hR ⟨h0.1, h0.2.1⟩ (f a)
    rw [lsum_cons, List.map_cons, List.sum_cons, Rat.natCast_add]; grind
theorem div_pow_le {x ρ : Rat} {g : Nat} (hx : 0 ≤ x) (hb : 0 < b) (h0 : 0 < ρ) (h : ρ ≤ b ^ g) (k : Nat) :
    x / b ^ k ≤ x / (ρ ^ (k / g) * b ^ (k % g)) := by
  have p := Rat.mul_pos (Rat.pow_pos (n := k / g) h0) (Rat.pow_pos (n := k % g) hb)
  have a := Rat.mul_le_mul_of_nonneg_right (pow_le_pow_left (Rat.le_of_lt h0) h (k / g)) (Rat.le_of_lt (Rat.pow_pos (n := k % g) hb))
  rw [← pow_mul', ← pow_add', Nat.div_add_mod] at a
  have q := Rat.pow_pos (n := k) hb
  generalize ρ ^ (k / g) * b ^ (k % g) = u at *
  generalize b ^ k = v at *
  have := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg hx (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 p) (Rat.inv_pos.2 q))))
  have e : u * (x * (u⁻¹ * v⁻¹)) = x / v := by have := Rat.ne_of_gt p; grind
  have e' : v * (x * (u⁻¹ * v⁻¹)) = x / u := by have := Rat.ne_of_gt q; grind
  rwa [e, e'] at this
attribute [local irreducible] unifNat in
/-- The squares of the low parts at n places sum to more than C. -/
theorem squares_tail {g N o n C p R : Nat} {ρ : Rat} (hg : 0 < g) (hb : 1 ≤ b ∧ b * (2 ^ 20 : Nat) = p ∧ b ^ 64 * (2 ^ 64 : Nat) ≤ R ∧ 0 < ρ ∧ ρ ≤ b ^ g)
    (h : o + n ≤ N) (hm : ((8192 * 1023 + 1 : Nat) : Rat)⁻¹ * ((1023 : Nat) *
      ((((List.range 8192).map fun a => above p (2 ^ 20) R (2 ^ 64) (2 ^ 48) (mag a ^ 2 / g)).sum : Nat) / (2 ^ 48 : Nat)) + b ^ (mag 0 ^ 2 / g)) ≤ m) :
    (draws (unifNat 8380417) 0 N).Pr (fun v => decide
      (C < ((List.range n).map fun j => (Rounding.power2Round (v (o + j) % 8380417 : Nat)).2.natAbs ^ 2).sum)) ≤
      m ^ n / (ρ ^ ((C / g - n) / g) * b ^ ((C / g - n) % g)) := by
  obtain ⟨hb, hp, hR, h0, hρ⟩ := hb
  have b0 : 0 ≤ b := by grind
  replace hm := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (sum_above b0 hp hR (by decide) _ _) Rat.natCast_nonneg)) (inv_nonneg' Rat.natCast_nonneg)) hm
  refine Rat.le_trans ?_ (div_pow_le (Rat.pow_nonneg (Rat.le_trans (Rat.mul_nonneg (inv_nonneg' Rat.natCast_nonneg) (Rat.add_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg (lsum_nonneg fun _ _ => Rat.pow_nonneg b0)) (Rat.pow_nonneg b0))) hm)) (by grind) h0 hρ _)
  have e := window (d := unifNat 8380417) (Problems.PF.unifNat_mass (by decide)) 0 h
    fun l => ind (decide (C < (l.map fun x => mag (x % 8380417 % 8192) ^ 2).sum))
  simp only [tab, List.map_map, Function.comp_def] at e
  simp only [mag_eq, Pr]
  rw [e]
  refine markov (f := fun x => mag (x % 8380417 % 8192) ^ 2 / g) b0 ?_ n (Rat.pow_pos (by grind)) _ fun l hl hp => pow_le_pow_right hb ?_
  · rw [← mean_mod 8192 1023 fun a => b ^ (mag a ^ 2 / g)] at hm
    refine Rat.le_trans (le_of_eq' (E_congr_supp fun x hx => ?_)) hm
    rw [Nat.mod_eq_of_lt (Problems.PF.unifNat_supp hx)]
  · have c := coarse g hg (l.map fun x => mag (x % 8380417 % 8192) ^ 2)
    have p := of_decide_eq_true hp
    rw [List.map_map, List.length_map, hl] at c
    have := Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_lt p) c)
    exact Nat.sub_le_of_le_add this
end MlDsa.Complete
