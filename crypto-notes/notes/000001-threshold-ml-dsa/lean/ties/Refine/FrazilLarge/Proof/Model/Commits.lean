import Refine.FrazilLarge.Proof.Model.Weights
import Common.Tools.RingRot
/-! # Keepers, shares and the terms in μ -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical Finset
open frazil_large.profile (Profile)
open large_engine.base (Ring)
open Common (Vec)
open _root_.LargeTables (gain lead index Long)
open _root_.LargeTables.Wire (Rings Mine keepers share weighted cellOf)
open Common (rot)

theorem cast_low {N : ℕ} (h : N = 2 ^ 17) (x : ℤ) : (((x : ZMod N).val : ℕ) : ZMod (2 ^ 17)) = (low .Small 17 x : ℕ) := by
  subst h
  rw [ZMod.natCast_zmod_val, low, ZMod.natCast_mod, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp [LargeEngine.size])),
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [LargeEngine.size]
  omega

/-- X^s on a vector, read on places. -/
theorem turned_rot {n : ℕ} (w : Vec n Fq) {f : ℕ → Fq} (hf : ∀ i : Fin (n * 256), f i = w i) {s : ℕ} (hs : s < 256) (i : Fin (n * 256)) :
    turned f s i = rot (s : ZMod 512) w i := by
  have v : (s : ZMod 512).val = s := ZMod.val_natCast_of_lt (by omega)
  have e : (Common.Negacyclic.shiftE (s : ZMod 512) n i).val = if s ≤ i.val % 256 then i.val - s else i.val + 256 - s := by
    simp only [Common.Negacyclic.shiftE_apply, finProdFinEquiv_apply_val, Fin.coe_divNat, Fin.val_sub, Fin.coe_modNat, v]
    split <;> omega
  have g : Common.Negacyclic.flip (s : ZMod 512) n i = decide ¬ s ≤ i.val % 256 := by
    simp only [Common.Negacyclic.flip, Fin.le_def, Fin.val_sub, Fin.coe_modNat, v, decide_eq_false (show ¬ 256 ≤ s by omega), Bool.false_xor]
    exact decide_eq_decide.2 (by omega)
  rw [Common.Negacyclic.rot_apply, ← hf, e, g, turned]
  by_cases c : s ≤ i.val % 256 <;> simp [c]

section
variable {π : LargeTables.Profile} {p : Profile} {R : Rings π} {ρ : Reading R} (hp : Listed p) (h : Reads ρ p) (O : Finset π.Party) (j : π.Party)
include hp h
theorem weighted_at (v : ℕ → Fq) (i : Fin (5 * 256)) : weighted (R := R) O j (spread (turnsOf p) v) i =
    coord .Q (weightOver .Q p.terms (listed O) j (i % turnsOf p)) 0 * v (i / turnsOf p) := by
  have k := h.sizes.2.2.2.2.2.2
  have pos := hp.seated.turns_le.1
  have le := Nat.mod_le i.val (turnsOf p)
  have lt : i.val % turnsOf p < R.κz := (Nat.mod_lt _ pos).trans_eq k.symm
  have e : i.val - i.val % turnsOf p = turnsOf p * (i.val / turnsOf p) := by have := Nat.div_add_mod i.val (turnsOf p); omega
  rw [weighted, sum_eq_single_of_mem ⟨_, lt⟩ (by simp [k]) fun b hb ne => absurd (Fin.ext (by simpa [k] using hb)) ne,
    sum_eq_single_of_mem ⟨i.val - i.val % turnsOf p, by omega⟩ (by simp; omega)
      fun b hb ne => absurd (Fin.ext (by have := (mem_filter.1 hb).2; dsimp only at this ⊢; omega)) ne,
    weight_Q hp h, h.numbers.2.2.1, spread]
  dsimp only
  rw [if_pos ⟨_, e⟩, e, Nat.mul_div_cancel_left _ pos]
/-- The weighted points are the sum of the turns of the points, each times the weight at its slot. -/
theorem weighted_eq (v : ℕ → Fq) : weighted (R := R) O j (spread (turnsOf p) v) = ∑ s ∈ range (turnsOf p),
    (coord .Q (weightOver .Q p.terms (listed O) j s) 0 : Fq) • rot (s : ZMod 512) (spread (turnsOf p) v) := by
  funext i
  have c := hp.seated.turns_cases
  have one (s) (hs : s < turnsOf p) : rot (s : ZMod 512) (spread (turnsOf p) v) i = if s = i % turnsOf p then v (i / turnsOf p) else 0 := by
    rw [← turned_rot (spread (turnsOf p) v) (f := fun k => if turnsOf p ∣ k then v (k / turnsOf p) else 0) (s := s) (fun _ => rfl) (by omega), turned]
    generalize turnsOf p = κ at *
    by_cases e : s = i % κ
    · have : s ≤ i % 256 ∧ κ ∣ i - s ∧ (i - s) / κ = i / κ := by rcases c with rfl | rfl | rfl | rfl | rfl <;> omega
      rw [if_pos this.1, if_pos this.2.1, if_pos e, this.2.2]
    · rw [if_neg e]
      split
      · exact if_neg (by rcases c with rfl | rfl | rfl | rfl | rfl <;> omega)
      · rw [if_neg (by rcases c with rfl | rfl | rfl | rfl | rfl <;> omega), neg_zero]
  rw [weighted_at hp h, Finset.sum_apply, sum_eq_single_of_mem (i % turnsOf p) (mem_range.2 (Nat.mod_lt _ (by omega)))
    fun s hs ne => by rw [Pi.smul_apply, one s (mem_range.1 hs), if_neg ne, smul_zero],
    Pi.smul_apply, one _ (Nat.mod_lt _ (by omega)), if_pos rfl, smul_eq_mul]
end

theorem commits : Commits := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro p π R ρ hp h O j _
  refine ⟨fun l => h.sizes.2.1 ▸ keepers_iff O l, fun k s b x => ?_, fun g x a => ⟨fun i => ?_, fun i => ?_⟩⟩
  · rw [share, weight_short hp h, ← map_natCast ρ.short, ← map_mul, ← map_mul, h.values.2.2.2.2.1, cast_low h.values.1, centre]
  · rw [weighted_at hp h, maskAt, if_pos rfl]
  · rw [weighted_eq hp h, Common.app_sum, maskAt, if_neg one_ne_zero, Finset.sum_apply]
    refine sum_congr rfl fun s hs => ?_
    have := hp.seated.turns_le
    rw [Common.app_smul, Common.app_rot, Pi.smul_apply, smul_eq_mul, turned_rot _ (fun i => ?_) (by have := mem_range.1 hs; omega)]
    rw [image, List.getD_eq_getElem _ _ (i.2.trans_eq List.length_ofFn.symm), List.getElem_ofFn]
    refine congrFun (congrArg _ (funext fun k => ?_)) _
    simp only [spread, Nat.dvd_iff_mod_eq_zero]

end Refine.FrazilLarge.Model
