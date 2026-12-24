import LargeTables.Proof.Rings.Galois
import LargeTables.Statement.Engine.Honest

/-! # Lemma 1: four lanes in eight bits -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical Module SeedEngine Lanes

namespace Lanes
variable {n m : ℕ}
/-- The solutions modulo each power of 2. -/
def family : ℕ → Unk := exists_family.choose
/-- The image of lane i. -/
def image (n : ℕ) (i : Fin 4) : GR n := el n (lanes (pw 0) (family n).1 i)
def inn (n : ℕ) : (Fin 4 → ZMod (2 ^ (n + 1))) →ₗ[ZMod (2 ^ (n + 1))] GR n := Fintype.linearCombination _ (image n)
def out (n : ℕ) : GR n →ₗ[ZMod (2 ^ (n + 1))] Fin 4 → ZMod (2 ^ (n + 1)) :=
  LinearMap.pi fun l => ∑ k, ((family n).2 l k : ZMod (2 ^ (n + 1))) • (basis n).coord k
theorem out_apply (y : GR n) (l : Fin 4) : out n y l = ∑ k, ((family n).2 l k : ZMod (2 ^ (n + 1))) * (basis n).repr y k := by
  simp [out, LinearMap.sum_apply]
theorem out_image (i j l : Fin 4) : out n (image n i * image n j) l = if i = j ∧ j = l then 1 else 0 := by
  wlog h : i ≤ j generalizing i j
  · rw [mul_comm, this j i (le_of_not_ge h)]
    exact if_congr ⟨fun a => ⟨a.1.symm, a.1.trans a.2⟩, fun a => ⟨a.1.symm, a.1.trans a.2⟩⟩ rfl rfl
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (n + 1))).2 (by exact_mod_cast exists_family.choose_spec.1 n i j l h)
  rw [image, image, ← el_mulv, out_apply]
  simp only [repr_el]
  simp only [eqn, dot] at e
  push_cast at e
  exact sub_eq_zero.1 e
theorem out_mul (x y : Fin 4 → ZMod (2 ^ (n + 1))) : out n (inn n x * inn n y) = x * y := by
  funext l
  simp only [inn, Fintype.linearCombination_apply, sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, out_image,
    smul_eq_mul, Pi.mul_apply]
  rw [sum_eq_single l (fun i _ ne => sum_eq_zero fun j _ => by rw [if_neg fun a => ne (a.1.trans a.2), mul_zero]) (by simp),
    sum_eq_single l (fun j _ ne => by rw [if_neg fun a => ne a.2, mul_zero]) (by simp)]
  simp
theorem inn_one : inn n 1 = 1 := by
  simp only [inn, Fintype.linearCombination_apply, Pi.one_apply, one_smul, image]
  rw [← el_sum, sum_lanes, el_one]
theorem top_pairs (t u : Fin 8) : (basis n).coord 7 (basis n t * el n (dualv u)) = if t = u then 1 else 0 := by
  have : basis n t * el n (dualv u) = el n (∑ s : Fin 8, dualv u s • pw (t + s)) := by
    rw [el_sum, basis_apply, el, mul_sum]
    exact sum_congr rfl fun s _ => by rw [el_smul, el_pw (by omega), pow_add (z n)]; ring
  rw [this, Basis.coord_apply, repr_el, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [dual_pairs]; split_ifs <;> simp
def dual (n : ℕ) : Basis (Fin 8) (ZMod (2 ^ (n + 1))) (GR n) := (exists_dual (basis n) _ _ top_pairs).choose
theorem dual_apply (u : Fin 8) : dual n u = el n (dualv u) := (exists_dual (basis n) _ _ top_pairs).choose_spec u

theorem red_image (h : m ≤ n) (i : Fin 4) : red h (image n i) = image m i := by
  obtain ⟨t, ht⟩ := exists_family.choose_spec.2 m n h
  have : lanes (pw 0) (family n).1 i = lanes (pw 0) (family m).1 i + (2 : ℤ) ^ (m + 1) • lanes 0 t.1 i := by
    rw [← lanes_smul, ← lanes_add, add_zero, family, ht]; rfl
  rw [image, red_el, image]
  exact el_congr fun k => by rw [this]; simp
theorem red_inn (h : m ≤ n) (x : Fin 4 → ZMod (2 ^ (n + 1))) : red h (inn n x) = inn m fun b => (x b).val := by
  simp only [inn, Fintype.linearCombination_apply, map_sum, red_smul, red_image, cut_eq]
theorem out_red (h : m ≤ n) (y : GR n) (b : Fin 4) : out m (red h y) b = (out n y b).val := by
  obtain ⟨t, ht⟩ := exists_family.choose_spec.2 m n h
  rw [← cut_eq h, out_apply, out_apply, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [repr_red, map_mul, map_intCast]
  congr 1
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
  rw [family, ht]; simp
end Lanes

variable {M κ : ℕ} (h : M + κ ≤ 256)
/-- GR(2^(n + 1), 8) with four lanes. Slot s and holder j stand at the elements with the digits of s and κ + j, and tr is the top coordinate. -/
@[reducible] def galois (n : ℕ) : Ring (Fin M) (Fin κ) where
  N := 2 ^ (n + 1)
  P := GR n
  pts := ⟨fun j => el n (digits (κ + j)), fun j l ne => isUnit_digits (by omega) (by omega) (by simpa [Fin.ext_iff] using ne)⟩
  slots := ⟨fun s => el n (digits s), fun s j => isUnit_digits (by omega) (by omega) (by omega),
    fun s t ne => isUnit_digits (by omega) (by omega) (by simpa [Fin.ext_iff] using ne)⟩
  w := 8
  basis := basis n
  dual := dual n
  tr := (basis n).coord 7
  pairs t u := by rw [dual_apply]; exact top_pairs t u
  Lane := Fin 4
  inn := inn n
  out := out n
  out_mul := out_mul
  inn_one := inn_one
theorem exists_galoisCheck (n : ℕ) : ∃ c : Check (galois h n), residues c.Λ = 2 ^ 256 ∧ c.p = 2 ∧ c.d = 32 ∧ c.ℓ = 256 := by
  letI := isField.toField
  have card : Nat.card (GR 0) = 256 := by rw [Nat.card_eq_fintype_card, card_GR]; norm_num
  have : CharP (GR 0) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using two_pow (n := 0))
  obtain ⟨c, a, b⟩ := exists_check (galois h n) (K := GR 0) 2 (red (Nat.zero_le n)) (red_onto _) red_ker ⟨n + 1, by simpa using two_pow⟩ 32
    (by rw [card]; norm_num)
  exact ⟨c, by rw [a, card]; norm_num, b⟩
/-- The same with a check ring GR(2^(n + 1), 256). -/
@[reducible] def galoisKind (n : ℕ) : Kind (Fin M) (Fin κ) := (exists_galoisCheck h n).choose.kind
theorem galoisKind_spec (n : ℕ) : residues (galoisKind h n).Λ = 2 ^ 256 ∧ (galoisKind h n).p = 2 ∧ (galoisKind h n).d = 32 ∧ (galoisKind h n).ℓ = 256 :=
  (exists_galoisCheck h n).choose_spec
/-- The reduction to bits. -/
def galoisDown (n : ℕ) : Ring.Down (galois h n) (galois h 0) where
  n := n + 1
  size := ⟨rfl, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
  red := red (Nat.zero_le n)
  point _ := red_el _ _
  slot _ := red_el _ _
  lane := .refl _
  out := out_red _
  inn := red_inn _
/-- The reduction modulo a lower power. -/
def galoisMap {m n : ℕ} (l : m ≤ n) : Ring.Map (galois h n) (galois h m) where
  map := (red l).toAddMonoidHom
  point j y := (map_mul (red l) _ y).trans (congrArg (· * _) (red_el l _))
  slot s y := (map_mul (red l) _ y).trans (congrArg (· * _) (red_el l _))

theorem fourLanes : FourLanes := fun _ _ h =>
  ⟨galoisKind h, fun n => ⟨rfl, rfl, Fintype.card_fin 4, (galoisKind_spec h n).1, ⟨galoisDown h n⟩⟩,
    fun _ _ l => ⟨galoisMap h l, .refl _, map_one (red l), map_mul (red l), out_red l, red_inn l⟩⟩

end LargeTables.Proof
