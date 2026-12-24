import MoulinTables.Witness.Steps
import MoulinCores.Proof.Table.Magnitudes

/-! # Small profiles, and a kit that always passes -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal byMass restAtZero nearest)

/-- All `n + 1` holders prepare and stand on each panel, and one of them signs. No party is corrupt. -/
abbrev few (n : ℕ) : Profile where
  N := n + 1
  f := 0
  T := 1
  T₁ := n + 1
  T₂ := n + 1
  seeds := 0
  preparers := univ
  wide _ _ := univ
  narrow _ _ := univ
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
/-- All bounds on a profile hold but the one on two signer sets, which alone reads `T`. -/
def OkButOverlap (p : Profile) : Prop := ∃ T, Profile.Ok { p with T }
theorem few_ok {n : ℕ} (hn : n ≤ 255) : Profile.Ok { few n with T := n + 1 } := by
  have s₁ : Row.three.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : Row.three.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  have one : (1 : ℝ) ≤ (n + 1 - 0 : ℕ) := by simp
  exact ⟨by simp, ⟨by simp; omega, by norm_num, by simp, by simp⟩, fun _ => ⟨fun _ => by simp, fun _ => by simp⟩,
    ⟨by norm_num, by norm_num, by dsimp only; nlinarith, by dsimp only; nlinarith⟩, fun _ _ => Fin.castLE_injective (by norm_num)⟩
theorem one_ok : (few 0).Ok := few_ok (by norm_num)
/-- Party 0 holds the whole nonce. -/
def points (n : ℕ) : Split (few n) := ⟨fun j _ => if j = 0 then 1 else 0, 0, fun j _ => if j = 0 then 1 else 0, 0, 0, 0⟩
theorem points_sums (n a : ℕ) : (points n).Sums ∅ a := ⟨fun _ => by simp [points], fun _ => by simp [points]⟩

theorem top_mass : Row.three.highMasses (Fin.last _) ≠ 0 := by
  have l : Row.three.circle ≤ 2 := by norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have e : (1 / 9 : ℝ) ≤ Real.exp (-(Row.three.circle / Row.three.cells)) ^ 123 := by
    rw [← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_le_exp.2 (show (-2 : ℝ) ≤ _ by simp only [Row.cells]; push_cast; linarith))
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (by have := Real.exp_pos 1; nlinarith)
  rw [Row.highMasses, restAtZero, if_neg (by decide), if_pos (Fin.val_last _), nearest, Ne, Nat.floor_eq_zero, not_lt]
  simp only [Fin.val_last, show Row.three.top = 123 from rfl, Row.cells] at e ⊢
  push_cast at e ⊢; linarith
theorem top_coin : ∃ E ∈ Row.three.coin.support, E.2 = 123 := by
  obtain ⟨lo, hlo⟩ := (Row.three.above 1 Row.three.digits).support_nonempty
  have s : ∑ j, Row.three.highMasses j ≠ 0 := fun h => top_mass (sum_eq_zero_iff.1 h _ (mem_univ _))
  refine ⟨((0 : Fin 2).val + lo, (Fin.last Row.three.top).val), ?_, rfl⟩
  simp only [Row.coin, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, lo, hlo, Fin.last _, ?_, rfl⟩
  rw [PMF.mem_support_iff, MoulinCores.byMass_apply _ s]
  exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 top_mass, ENNReal.natCast_ne_top _⟩
/-- A kit whose `E_hi` has its last value passes at each index. -/
theorem top_passes {m : ℕ} {κ : Kit m} (h : κ.coin.2 = 123) (j : ℤ) : κ.Passes .three j := by
  simp only [Kit.Passes, h, Row.cells, Row.k₀]; push_cast; omega
theorem sure_kit {p : Profile} (key : Key) (κ : Name) (known) (V : Vault p) : ∃ r ∈ (Vault.answer key (.kit κ known) V).support,
    r.2.nonces = V.nonces ∧ ∃ K, r.2.kits = update V.kits κ K ∧ K.coin.2 = 123 := by
  obtain ⟨E, hE, e⟩ := top_coin
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  exact ⟨_, ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, 0, PMF.mem_support_uniformOfFintype _, rfl⟩,
    rfl, _, rfl, e⟩
theorem shown_sure {p : Profile} {key : Key} {V : Vault p} {x : Position} (h : (V.kits x.kit).coin.2 = 123) (c : Chal) :
    shown key V c x = some ((V.nonces x.attempt).mask + modq (scale c key.2.1)) := if_pos (top_passes h _)
/-- Two releases on one attempt show the difference of the shifts. -/
theorem two_shown {p : Profile} {key : Key} {V : Vault p} {c c' : Chal} {a κ κ' : Name} {z z'} (h : shown key V c ⟨a, 0, κ⟩ = some z)
    (h' : shown key V c' ⟨a, 0, κ'⟩ = some z') : z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1) := by
  unfold shown at h h'
  split_ifs at h h'
  rw [← Option.some.inj h, ← Option.some.inj h', add_sub_add_left_eq_sub]

end MoulinTables.Witness
