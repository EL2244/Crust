-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgPlace`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog
open Classical Finset
variable {G : Setup} {t : Task G}

theorem div_mod_of {m a r : ℕ} (h : r < m) : (m * a + r) / m = a ∧ (m * a + r) % m = r := by
  have hm : 0 < m := by omega
  exact ⟨by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h, Nat.add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem unit_lt {c u i : ℕ} (hu : u < 44) (hi : i < c) : c * u + i < 44 * c := by nlinarith
theorem aOf_block (hc : 0 < polysPerUnit t) {b e u p : ℕ} (hb : 4 * b < t.attempts) (hd : 4 ∣ t.attempts) (he : e < 22) (hu : u < 44) (hp : p < 256) :
    aOf t (247808 * b + 11264 * e + 256 * u + p) = 44 * polysPerUnit t * (22 * b + e) + (polysPerUnit t * u + p % polysPerUnit t) ∧
      sOf t (247808 * b + 11264 * e + 256 * u + p) = p / polysPerUnit t := by
  obtain ⟨q, hq⟩ := hd
  have lt : 247808 * b + 11264 * e + 256 * u + p < 61952 * t.attempts := by omega
  have h := div_mod_of (a := b) (unit_lt hu (Nat.mod_lt p hc))
  rw [aOf, sOf, if_pos lt, if_pos lt, show (247808 * b + 11264 * e + 256 * u + p) % 247808 / 11264 = e by omega,
    show (247808 * b + 11264 * e + 256 * u + p) / 247808 = b by omega,
    show (247808 * b + 11264 * e + 256 * u + p) % 11264 / 256 = u by omega,
    show (247808 * b + 11264 * e + 256 * u + p) % 256 = p by omega, inBlock,
    show polysPerUnit t * (44 * b + u) + p % polysPerUnit t = 44 * polysPerUnit t * b + (polysPerUnit t * u + p % polysPerUnit t) by ring, h.1, h.2]
  exact ⟨rfl, rfl⟩
theorem aOf_bit {τ j : ℕ} (hj : j < 764) : aOf t (61952 * t.attempts + 764 * τ + j) = 22 * polysPerVector t + 764 * (τ / t.slots) + j ∧
    sOf t (61952 * t.attempts + 764 * τ + j) = τ % t.slots := by
  have ge : ¬ 61952 * t.attempts + 764 * τ + j < 61952 * t.attempts := by omega
  rw [aOf, sOf, if_neg ge, if_neg ge, show (61952 * t.attempts + 764 * τ + j - 61952 * t.attempts) / 764 = τ by omega,
    show (61952 * t.attempts + 764 * τ + j - 61952 * t.attempts) % 764 = j by omega]
  exact ⟨rfl, rfl⟩
def nOf (t : Task G) (e s : ℕ) : ℕ := let U := 44 * polysPerUnit t
  if e < 22 * polysPerVector t then 247808 * (e / U / 22) + 11264 * (e / U % 22) + 256 * (e % U / polysPerUnit t) + (polysPerUnit t * s + e % U % polysPerUnit t)
  else 61952 * t.attempts + 764 * (t.slots * ((e - 22 * polysPerVector t) / 764) + s) + (e - 22 * polysPerVector t) % 764
theorem mod_unit (c e : ℕ) : e % (44 * c) % c = e % c := Nat.mod_mod_of_dvd e (Dvd.intro_left 44 rfl)

theorem placed : Placed := by
  intro G t ok hz N
  obtain ⟨h256, -, -, -, hKT, -, -⟩ := hz.units
  have hk : 2 ≤ t.slots := hz.sizes.2.1
  have hc : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun e => by rw [e] at h256; omega
  obtain ⟨q, hK⟩ : 4 ∣ t.attempts := by
    obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ok.packed
    exact ok.task.2.2.2.2.2.1
  have hN : N = 62716 * t.attempts := rfl
  clear_value N
  have hB : 22 * polysPerVector t = 44 * polysPerUnit t * (22 * q) := by rw [polysPerVector, hK]; ring
  have forth (n) (hn : n < N) : (aOf t n < roots t ∧ sOf t n < t.slots ∧ ¬ Spare t (aOf t n) (sOf t n)) ∧ nOf t (aOf t n) (sOf t n) = n := by
    by_cases lo : n < 61952 * t.attempts
    · obtain ⟨b, e, u, p, hb, he, hu, hp, rfl⟩ : ∃ b e u p, b < q ∧ e < 22 ∧ u < 44 ∧ p < 256 ∧
          n = 247808 * b + 11264 * e + 256 * u + p :=
        ⟨n / 247808, n % 247808 / 11264, n % 11264 / 256, n % 256, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨ea, es⟩ := aOf_block hc (b := b) (by omega) ⟨q, hK⟩ he hu hp
      have hr := unit_lt hu (Nat.mod_lt p hc)
      have h1 := div_mod_of (a := 22 * b + e) hr
      have h2 := div_mod_of (a := u) (Nat.mod_lt p hc)
      have lt : aOf t (247808 * b + 11264 * e + 256 * u + p) < 22 * polysPerVector t := by
        rw [ea, hB]
        calc _ < 44 * polysPerUnit t * (22 * b + e) + 44 * polysPerUnit t := by omega
          _ = 44 * polysPerUnit t * (22 * b + e + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      have back := Nat.div_add_mod p (polysPerUnit t)
      refine ⟨⟨by unfold roots; omega, ?_, ?_⟩, ?_⟩
      · rw [es]; exact Nat.div_lt_of_lt_mul (by omega)
      · rw [Spare, if_pos lt, ← mod_unit, ea, es, h1.2, h2.2]; omega
      · simp only [nOf]
        rw [if_pos lt, ea, es, h1.1, h1.2, h2.1, h2.2]; omega
    · obtain ⟨τ, j, hτ, hj, rfl⟩ : ∃ τ j, τ < t.attempts ∧ j < 764 ∧ n = 61952 * t.attempts + 764 * τ + j :=
        ⟨(n - 61952 * t.attempts) / 764, (n - 61952 * t.attempts) % 764, by omega, by omega, by omega⟩
      obtain ⟨ea, es⟩ := aOf_bit (t := t) (τ := τ) hj
      have hg : τ / t.slots < attemptGroups t := Nat.div_lt_of_lt_mul (by omega)
      have ge : ¬ 22 * polysPerVector t + 764 * (τ / t.slots) + j < 22 * polysPerVector t := by omega
      have d1 : (22 * polysPerVector t + 764 * (τ / t.slots) + j - 22 * polysPerVector t) / 764 = τ / t.slots := by omega
      have d2 : (22 * polysPerVector t + 764 * (τ / t.slots) + j - 22 * polysPerVector t) % 764 = j := by omega
      have back := Nat.div_add_mod τ t.slots
      rw [ea, es]
      refine ⟨⟨by unfold roots; omega, Nat.mod_lt _ (by omega), ?_⟩, ?_⟩
      · rw [Spare, if_neg ge, d1]; omega
      · simp only [nOf]
        rw [if_neg ge, d1, d2, back]
  refine ⟨fun n hn => (forth n hn).1, fun n hn n' hn' ea es => ?_, fun e he s hs hsp => ⟨nOf t e s, ?_⟩⟩
  · rw [← (forth n hn).2, ← (forth n' hn').2, ea, es]
  by_cases lo : e < 22 * polysPerVector t
  · rw [Spare, if_pos lo, ← mod_unit] at hsp
    have hU : 0 < 44 * polysPerUnit t := by omega
    have hb : e / (44 * polysPerUnit t) < 22 * q := Nat.div_lt_of_lt_mul (by omega)
    have hu : e % (44 * polysPerUnit t) / polysPerUnit t < 44 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt e hU; omega)
    have h2 := div_mod_of (a := s) (Nat.mod_lt (e % (44 * polysPerUnit t)) hc)
    obtain ⟨ea, es⟩ := aOf_block hc (b := e / (44 * polysPerUnit t) / 22) (e := e / (44 * polysPerUnit t) % 22) (p := polysPerUnit t * s + e % (44 * polysPerUnit t) % polysPerUnit t)
      (by omega) ⟨q, hK⟩ (by omega) hu (by omega)
    simp only [nOf, if_pos lo]
    refine ⟨by omega, ?_, es.trans h2.1⟩
    rw [ea, h2.2, Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod]
  · rw [Spare, if_neg lo] at hsp
    have h2 := div_mod_of (a := (e - 22 * polysPerVector t) / 764) hs
    obtain ⟨ea, es⟩ := aOf_bit (t := t) (τ := t.slots * ((e - 22 * polysPerVector t) / 764) + s) (Nat.mod_lt (e - 22 * polysPerVector t) (by norm_num : 0 < 764))
    simp only [nOf, if_neg lo]
    refine ⟨by omega, ?_, es.trans h2.2⟩
    rw [ea, h2.1]; omega
end MoulinMajority.Adaptive.Packed.Prog
