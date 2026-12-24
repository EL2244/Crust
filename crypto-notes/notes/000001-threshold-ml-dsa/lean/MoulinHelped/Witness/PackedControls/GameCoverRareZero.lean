import MoulinHelped.Witness.PackedControls.GameCoverRarePoint
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Packed.Ablation.Walk (own₀C)
open scoped ENNReal

def s0' : Party Gc := ⟨0, by decide⟩
def s1' : Party Gc := ⟨1, by decide⟩

theorem told_low {g : ℕ} (h : g % 5 < 3) (i : Party Gc) : bad ∉ toldParties tc false i g := by
  rw [told_mod]
  generalize g % 5 = m at h
  revert i
  interval_cases m <;> (unfold toldParties openParties; rw [seats_tc]; decide)
theorem told_high {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) : toldParties tc false s0' g = [bad] := by
  rw [told_mod]
  rcases h with h | h <;> rw [h] <;> (unfold toldParties openParties; rw [seats_tc]; decide)

def D0 (g : ℕ) : Finset (Party Gc) := (dealtTo tc false).toFinset.erase s0' \ (toldParties tc false s0' g).toFinset

theorem s1_D0 {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) : s1' ∈ D0 g := by
  rw [D0, told_high h, seats_tc]
  simp only [mem_sdiff, mem_erase, List.mem_toFinset, List.mem_finRange, List.mem_singleton, and_true]
  decide
theorem bad_D0 {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) : bad ∉ D0 g := by
  rw [D0, told_high h]
  simp

theorem natCast_inj_small {a b : ℕ} (ha : a ≤ 128) (hb : b ≤ 128) (h : (a : Fp) = (b : Fp)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (by norm_num [Moulin.P]; omega), Nat.mod_eq_of_lt (by norm_num [Moulin.P]; omega)] at h

theorem weight_ne {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) : (MoulinMajority.weight Gc.point (D0 g) s1' (Gc.point bad)).1 ≠ 0 := by
  unfold MoulinMajority.weight
  rw [Prod.fst_prod]
  refine prod_ne_zero_iff.2 fun b hb => ?_
  have hm := (@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) b s1' (D0 g)).1 hb
  have hb1 : b ≠ s1' := hm.1
  have hbD : b ∈ D0 g := hm.2
  have hbb : b ≠ bad := fun e => bad_D0 h (e ▸ hbD)
  simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_natCast, Prod.fst_inv]
  refine mul_ne_zero (sub_ne_zero.2 fun e => hbb ?_) (inv_ne_zero (sub_ne_zero.2 fun e => hb1 ?_))
  · exact (Fin.ext (by have := natCast_inj_small (point_le bad) (point_le b) e; simpa [Gc] using this)).symm
  · exact (Fin.ext (by have := natCast_inj_small (point_le s1') (point_le b) e; simpa [Gc] using this)).symm

def Dz (g : ℕ) (y : Fp) : Table Gc := fun i j =>
  if i = s0' ∧ j = s1' then fun u n => if u = .point false ∧ n.val = g then ((y, 0) : Twin) else 0 else 0

theorem nth_add (f f' : Fin (2 ^ 21) → Twin) (g : ℕ) : nth (f + f') g = nth f g + nth f' g := by
  unfold nth; split_ifs <;> simp

theorem s0_not_C : s0' ∉ Gc.corrupt := by decide

theorem entry_fst {o o' : PartyState Gc} (i : Party Gc) (h : ∀ l, (o.streams l).1 = (o'.streams l).1) (b : Bool) (j : Party Gc) :
    entry tc i o b j = entry tc i o' b j := by
  unfold entry poly; simp only [h]

theorem keys_shift_ne (T : Table Gc) (δ' : Party Gc → ℕ → Pair) (g : ℕ) (y : Fp) {i : Party Gc} (hi : i ≠ s0') (l : Party Gc) :
    ((own₀C (T + Dz g y) Kc δ' i).streams l).1 = ((own₀C T Kc δ' i).streams l).1 := by
  simp only [own₀C]
  split_ifs
  · rfl
  · simp [Dz, hi]

theorem poly_shift (T : Table Gc) (δ' : Party Gc → ℕ → Pair) {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) (hg : g < 2 ^ 21) (y : Fp)
    (x : ℕ) : (poly tc s0' (own₀C (T + Dz g y) Kc δ' s0') false x g).1 =
      (poly tc s0' (own₀C T Kc δ' s0') false x g).1 + (MoulinMajority.weight Gc.point (D0 g) s1' x).1 * y := by
  have hD : ∀ l ∈ D0 g, nth (((own₀C (T + Dz g y) Kc δ' s0').streams l).1 (.point false)) g =
      nth (((own₀C T Kc δ' s0').streams l).1 (.point false)) g + (if l = s1' then ((y, 0) : Twin) else 0) := by
    intro l hl
    have hlb : l ∉ Gc.corrupt := fun hc => bad_D0 h (by rw [Finset.mem_singleton.1 hc] at hl; exact hl)
    simp only [own₀C, if_neg (not_or.2 ⟨hlb, s0_not_C⟩), Pi.add_apply, nth_add]
    congr 1
    by_cases hl1 : l = s1'
    · subst hl1; simp [Dz, nth]; intro h'; omega
    · simp [Dz, hl1, nth]
  unfold poly
  show (through Gc.point (D0 g) (fun l => nth (((own₀C (T + Dz g y) Kc δ' s0').streams l).1 (.point false)) g) x).1 =
    (through Gc.point (D0 g) (fun l => nth (((own₀C T Kc δ' s0').streams l).1 (.point false)) g) x).1 +
      (MoulinMajority.weight Gc.point (D0 g) s1' x).1 * y
  have e : ∀ l ∈ D0 g, MoulinMajority.weight Gc.point (D0 g) l x • nth (((own₀C (T + Dz g y) Kc δ' s0').streams l).1 (.point false)) g =
      MoulinMajority.weight Gc.point (D0 g) l x • nth (((own₀C T Kc δ' s0').streams l).1 (.point false)) g +
        (if l = s1' then MoulinMajority.weight Gc.point (D0 g) l x • ((y, 0) : Twin) else 0) := fun l hl => by
    rw [hD l hl, smul_add, smul_ite, smul_zero]
  simp only [through]
  rw [sum_congr rfl e, sum_add_distrib, Prod.fst_add, sum_ite_eq', if_pos (s1_D0 h), smul_eq_mul, Prod.fst_mul] <;> rfl
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
