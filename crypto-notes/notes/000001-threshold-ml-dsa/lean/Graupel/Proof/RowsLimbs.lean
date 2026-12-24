import Graupel.Proof.RowsRing
import Graupel.Proof.RowsSpec
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function

def twice (p x a b : ℕ) : ℕ := (x ^ a % p) ^ b % p
theorem twice_cast {r p : ℕ} (h : r ∣ p) (x a b : ℕ) : (twice p x a b : ZMod r) = (x : ZMod r) ^ (a * b) := by
  have k (y : ℕ) : ((y % p : ℕ) : ZMod r) = y := (ZMod.natCast_eq_natCast_iff ..).2 ((Nat.mod_modEq y p).of_dvd h)
  rw [twice, k, Nat.cast_pow, k, Nat.cast_pow, pow_mul]
theorem chain_roots : ∀ p ∈ chainPrimes, p % 197120 = 1 ∧ 1 < p ∧ p < 197120 ^ 2 ∧ ∃ g ∈ List.range 120,
    twice p (g ^ (p / 197120) % p) 385 512 = 1 ∧ ∀ e ∈ [(385, 256), (77, 512), (55, 512), (35, 512)],
      (twice p (g ^ (p / 197120) % p) e.1 e.2 + (p - 1)).gcd p = 1 := by
  decide +kernel
theorem chain_prime : ∀ p ∈ chainPrimes, p.Prime := fun p hp => by
  obtain ⟨-, one, top, g, -, full, part⟩ := chain_roots p hp
  generalize g ^ (p / 197120) % p = x at full part
  have hr := Nat.minFac_prime one.ne'
  have dv := Nat.minFac_dvd p
  have := Fact.mk hr
  have f : (x : ZMod p.minFac) ^ 197120 = 1 := by rw [← twice_cast dv x 385 512, full, Nat.cast_one]
  have ord : orderOf (x : ZMod p.minFac) = 197120 := orderOf_eq_of_pow_and_pow_div_prime (by norm_num) f fun l hl hd e => by
    obtain ⟨c, hc, he⟩ := (by decide : ∀ l ∈ ({2, 5, 7, 11} : Finset ℕ), ∃ c ∈ [(385, 256), (77, 512), (55, 512), (35, 512)],
      197120 / l = c.1 * c.2) l ((by decide +kernel : Nat.primeFactors 197120 = {2, 5, 7, 11}) ▸ Nat.mem_primeFactors.2 ⟨hl, hd, by norm_num⟩)
    refine hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (part c hc) ((ZMod.natCast_eq_zero_iff ..).1 ?_) dv)
    rw [Nat.cast_add, twice_cast dv, ← he, e, Nat.cast_pred (by omega), (ZMod.natCast_eq_zero_iff ..).2 dv]; ring
  have x0 : (x : ZMod p.minFac) ≠ 0 := fun z => by rw [z, zero_pow (by norm_num)] at f; exact zero_ne_one f
  have big := Nat.le_of_dvd (by have := hr.two_le; omega) (ord ▸ ZMod.orderOf_dvd_card_sub_one x0)
  by_contra np
  have := (Nat.pow_le_pow_left (show 197120 ≤ p.minFac by omega) 2).trans (Nat.minFac_sq_le_self (by omega) np)
  omega
theorem primes_held : Primes :=
  ⟨by decide, by decide +kernel, fun p hp => ⟨chain_prime p hp, (chain_roots p hp).1⟩, by decide +kernel⟩

theorem cut_nat {p n m : ℕ} (h : n ≡ m [MOD p]) : RingSk.reduce p n = RingSk.reduce p m := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, cut_zero_iff]
  simpa using map_dvd (Int.castRingHom RingSk) (Nat.modEq_iff_dvd.1 h)
theorem inverse_spec {n p : ℕ} (hp : p ≠ 0) (h : n.Coprime p) : RingSk.reduce p (n * inverseMod n p) = 1 := by
  have := NeZero.mk hp
  rw [← Nat.cast_mul, ← map_one (RingSk.reduce p), ← Nat.cast_one]
  exact cut_nat ((ZMod.natCast_eq_natCast_iff ..).1 (by simpa [inverseMod] using ZMod.coe_mul_inv_eq_one n h))
theorem prod_dvd_iff (y : RingSk) : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → (((l.prod : ℕ) : RingSk) ∣ y ↔ ∀ p ∈ l, (p : RingSk) ∣ y)
  | [], _, _ => by simp
  | a :: l, nd, pr => by
    have co : a.Coprime l.prod := Nat.coprime_list_prod_right_iff.2 fun p hp =>
      (Nat.coprime_primes (pr a (by simp)) (pr p (by simp [hp]))).2 fun e => (List.nodup_cons.1 nd).1 (e ▸ hp)
    rw [List.forall_mem_cons, ← prod_dvd_iff y l (List.nodup_cons.1 nd).2 fun p hp => pr p (by simp [hp]), List.prod_cons,
      Nat.cast_mul]
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩, fun h => co.cast.mul_dvd h.1 h.2⟩
theorem cut_join {l : List ℕ} (nd : l.Nodup) (pr : ∀ p ∈ l, p.Prime) (f : ℕ → RingSk) {p : ℕ} (hp : p ∈ l) :
    RingSk.reduce p (l.map fun p => (l.prod / p * inverseMod (l.prod / p) p : ℕ) * f p).sum = RingSk.reduce p (f p) := by
  have div {a : ℕ} (ha : a ∈ l) : l.prod / a = (l.erase a).prod := by
    rw [← List.prod_erase ha, Nat.mul_div_cancel_left _ (pr a ha).pos]
  rw [← List.sum_toFinset _ nd, map_sum, sum_eq_single_of_mem p (List.mem_toFinset.2 hp) fun a ha ne => ?_]
  · rw [map_mul, Nat.cast_mul, inverse_spec (pr p hp).ne_zero, one_mul]
    rw [div hp]
    exact Nat.coprime_list_prod_left_iff.2 fun a ha => have := nd.mem_erase_iff.1 ha
      (Nat.coprime_primes (pr a this.2) (pr p hp)).2 this.1
  · rw [cut_zero_iff, div (List.mem_toFinset.1 ha)]
    exact (Nat.cast_dvd_cast ((List.dvd_prod ((List.mem_erase_of_ne ne.symm).2 hp)).mul_right _)).mul_right _

theorem tp_bar : tp * five tpBar = -769 := by
  rw [tp, ← five_times5, show zeta5Mul Graupel.tp tpBar = fun _ => 769 by decide +kernel, five_eq]
  push_cast; linear_combination 769 * phi5
theorem five_fourth (t : Zeta5) : five (fourthPower t) = five t ^ 4 := by rw [fourthPower, five_times5, five_times5]; ring
theorem tp_four : tp ^ 4 * five (fourthPower tpBar) = P4 := by
  rw [five_fourth, ← mul_pow, tp_bar]; norm_num
end Graupel.Proof.Rows
