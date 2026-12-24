import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Common.Tools.GaussMass
/-! # Witnesses and controls for the key on small groups -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Witness
open Common Common.Gauss Finset

/-- Equation (1) for sets of `t'` signers under the weights `W`. -/
def Holds (ρ : Row) (t' : ℕ) (W : ℕ → ℕ → ℤ) : Prop := ∀ t ∈ Icc (t' - ρ.T + 1) ρ.m,
  t * ∑ z ∈ Icc 1 ρ.m, ∑ j ∈ Icc 1 z, ρ.fold z * W z j * (t - 1).choose (j - 1) * (ρ.m - t).choose (z - j) = ρ.whole
theorem holds_iff (ρ : Row) (t' : ℕ) : Holds ρ t' (ρ.weight t') ↔ ρ.Balanced t' := Iff.rfl
/-- With `γ₂₂` moved by `2⁻²⁴` and all other weights kept, (1) fails on each line. -/
theorem movedWeight : ∀ L ∈ lines, ¬ Holds L.toRow L.T' fun z j => L.weight L.T' z j + if z = 2 ∧ j = 2 then (L.D * L.folds : ℤ) else 0 := by
  unfold Holds; decide +kernel
/-- The weights for all `N` signers meet (1) at their size and miss it on sets of `T`. -/
theorem otherSize : ∀ ρ ∈ keys, ρ.Balanced ρ.N ∧ ρ.Balanced ρ.T ∧ ¬ Holds ρ ρ.T (ρ.weight ρ.N) := by
  unfold Holds Row.Balanced; decide +kernel
/-- The variances that code/calc/variants/_group_keys.py holds for 7 of 10 exceed the budget at the width 0.45, so they are no class there. -/
theorem oldVariances : ∀ x ∈ [((2 : ℚ), [(18.5 : ℚ), 18.5, 52.32, 8.719]), (3, [19.76, 16.2, 18.11, 19.45])],
    let ρ : Row := { lines[0].toRow with α := x.1, groups := x.2 }; 1 < ρ.spent 0.45 4 ∧ ¬ ρ.Class := fun x hx => by
  have := (by decide +kernel : ∀ x ∈ [((2 : ℚ), [(18.5 : ℚ), 18.5, 52.32, 8.719]), (3, [19.76, 16.2, 18.11, 19.45])],
    let ρ : Row := { lines[0].toRow with α := x.1, groups := x.2 }; 1 < ρ.spent 0.45 4 ∧ ρ.width.2 = 0.45) x hx
  exact ⟨this.1, fun c => this.1.not_ge (c.widths _ (this.2 ▸ by simp)).2.2⟩
/-- The Lagrange weight modulo `q`, centred. -/
def wrongWeight {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℤ := (∏ j ∈ S.erase i, ((j.val + 1 : ℕ) : Fq) * (((j.val + 1 : ℕ) : Fq) - (i.val + 1 : ℕ))⁻¹).valMinAbs
/-- **One modulus.** On a set of 7 of 10 the weights modulo `q` sum to one modulo `q` and not modulo `p'`. So shares of the constant polynomial under these weights do not sum to the key. -/
theorem otherModulus : let S : Finset (Fin 10) := {0, 1, 2, 4, 6, 7, 9}
    (∑ i ∈ S, wrongWeight S i : ℤ) % q = 1 ∧ (∑ i ∈ S, wrongWeight S i : ℤ) % 1048573 ≠ 1 := by decide +kernel
/-- At a mass of 0.570 the two cases in the proof of Lemma H2 of proofs/glaze-groups.md lie under `2⁻¹¹³⁶` and `2⁻²³⁷⁵`. At a mass of 0.6 the root of the first misses `2⁻⁵¹¹`. -/
theorem counts : (Nat.choose 256 32 * 0.570 ^ 1568 : ℚ) < 2⁻¹ ^ 1136 ∧ ((2 ^ 14 / q) ^ 264 : ℚ) < 2⁻¹ ^ 2375 ∧ ((2⁻¹ ^ 511) ^ 2 : ℚ) < Nat.choose 256 32 * 0.6 ^ 1568 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- All copies, noises and coefficients occur. -/
theorem dealt {ρ : Row} (c : ρ.Class) (n : Copy ρ → Pair) (ψ : Party ρ → Pair) (f : Fin (ρ.T - 1) → Response) :
    Dealt ⟨n, ψ, fun i => modp (Deal.mk n ψ 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • f e⟩ := by
  have pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x) : gauss₂ √a √b x ≠ 0 := by
    rw [gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (Real.sqrt_pos.2 ha).ne' ..).ne') (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (Real.sqrt_pos.2 hb).ne' ..).ne')
  have all {ι : Type} [Fintype ι] (p : ι → PMF Pair) (h : ∀ i x, p i x ≠ 0) (v) : v ∈ (indep p).support :=
    (PMF.mem_support_map_iff ..).2 ⟨v ∘ (Fintype.equivFin ι).symm, by rw [PMF.mem_support_iff, each_eq]; exact prod_ne_zero_iff.2 fun _ _ => h _ _, by ext1; simp⟩
  have m : (0 : ℝ) < ρ.m := Nat.cast_pos.2 (Nat.succ_pos _)
  have pos (x : Copy ρ) (w) (hw : w ∈ [ρ.width.1, ρ.width.2]) : (0 : ℝ) < ρ.steps #x.set w :=
    Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) ((c.widths w hw).2.1 _ (mem_Icc.2 ⟨x.2.1.card_pos, x.2.2.1⟩)))
  refine (PMF.mem_support_bind_iff ..).2 ⟨n, all _ (fun x => pair (pos x _ (by simp)) (pos x _ (by simp))) _, (PMF.mem_support_bind_iff ..).2
    ⟨ψ, all _ (fun _ => pair (by positivity) (by positivity)) _, (PMF.mem_support_bind_iff ..).2 ⟨f, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  rw [PMF.mem_support_iff, unif_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
/-- A deal with a hidden part of `m` in each coefficient occurs, on each key and for each `U`. -/
theorem hiddenOccurs : ∀ ρ ∈ keys, ∀ U : PieceSet ρ, ∃ d, Dealt d ∧ d.hidden U = (fun _ => (ρ.m : ℤ), fun _ => (ρ.m : ℤ)) ∧ d.hidden U ≠ 0 := fun ρ row U => by
  have c := keys_class row
  have m : 0 < ρ.m := Nat.succ_pos _
  have part (p i) : (Deal.mk 0 (fun _ => (fun _ => 32 * ρ.m, fun _ => 32 * ρ.m)) p : Deal ρ).part i = (fun _ => 1, fun _ => 1) := by
    have : (32 * ρ.m + 16 * ρ.m : ℤ) / (32 * ρ.m) = 1 := Int.ediv_eq_iff_of_pos (by positivity) |>.2 (by omega)
    simp [Deal.part, divided, this]
  have e (p) : (Deal.mk 0 (fun _ => (fun _ => 32 * ρ.m, fun _ => 32 * ρ.m)) p : Deal ρ).hidden U = (fun _ => (ρ.m : ℤ), fun _ => (ρ.m : ℤ)) := by
    rw [Deal.hidden, sum_congr rfl fun i _ => part p i, sum_const, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, card_outside ⟨c.sizes.1, c.sizes.2.1⟩]
    ext <;> simp
  exact ⟨_, dealt c 0 _ 0, e _, fun z => by simpa [m.ne'] using congrFun (congrArg Prod.fst ((e _).symm.trans z)) 0⟩

end Glaze.Game.Joined.Groups.Witness
