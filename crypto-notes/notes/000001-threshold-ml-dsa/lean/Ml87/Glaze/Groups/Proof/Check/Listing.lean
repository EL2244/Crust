import Ml87.Glaze.Groups.Proof.Check.Model
import Ml87.Glaze.Groups.Proof.Check.Zero
import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `Ml87.Glaze.Joined.Proof.Check.Listing` for keys on small groups.
/-! # The table, and the dealer of a list -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical 
open Finset hiding image
variable {ρ : Row}

theorem columns_spec {r : ℕ} {x} (h : columns ρ r = some x) : x ∈ mates ρ ∧ x.1.number = r :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem on_table : ∀ ρ ∈ keys, ∀ x ∈ mates ρ, (⟨ρ.sized x.1, x.2⟩ : Line) ∈ lines := by decide +kernel
/-- Under a list that passes, each number names a line of the table. -/
theorem lineAt_mem (h : ρ ∈ keys) {L : Listing ρ} (c : L.Checks) (r : ℕ) : lineAt ρ r ∈ lines := by
  unfold lineAt
  cases e : columns ρ r with
  | some x => exact on_table ρ h _ (columns_spec e).1
  | none =>
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ c.2.1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c.2.2.1 s hs).1
    cases f : (mates ρ).head? with
    | none => exact absurd (columns_spec hx).1 (by simp [List.head?_eq_none_iff.1 f])
    | some y => exact on_table ρ h y (List.mem_of_head? f)
/-- All copies, noises and coefficients occur. -/
theorem dealt (c : ρ.Class) (n : Copy ρ → Pair) (ψ : Party ρ → Pair) (f : Fin (ρ.T - 1) → Response) :
    (⟨n, ψ, fun i => modp (Deal.mk n ψ 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • f e⟩ : Deal ρ) ∈ (deal ρ).support := by
  have pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Pair) : gauss₂ √a √b x ≠ 0 := by
    rw [Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 ha).ne' ..).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 hb).ne' ..).ne')
  have st (x : Copy ρ) (w) (hw : w ∈ [ρ.width.1, ρ.width.2]) : (0 : ℝ) < ρ.steps #x.set w :=
    Nat.cast_pos.2 ((Nat.zero_lt_succ 3).trans ((c.widths w hw).2.1 _ (mem_Icc.2 ⟨x.2.1.card_pos, x.2.2.1⟩)))
  have m : 0 < ρ.m := Nat.succ_pos _
  refine (PMF.mem_support_bind_iff ..).2 ⟨n, ?_, (PMF.mem_support_bind_iff ..).2 ⟨ψ, ?_, (PMF.mem_support_bind_iff ..).2 ⟨f, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun x _ => pos (st x _ (by simp)) (st x _ (by simp)) _
  · rw [PMF.mem_support_iff, indep_apply]; refine prod_ne_zero_iff.2 fun i _ => pos ?_ ?_ _ <;> positivity
  · exact PMF.mem_support_uniformOfFintype _
/-- A part is zero where copy and noise cancel. -/
theorem secret_zero {d : Deal ρ} (h : ∀ i, d.copy (.own i) + d.noise i = 0) : d.secret = 0 := sum_eq_zero fun i _ => by
  have m : (0 : ℤ) < ρ.m := Nat.cast_pos.2 (Nat.succ_pos _)
  have z : (0 + 16 * ρ.m : ℤ) / (32 * ρ.m) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [Deal.part, h]; exact Prod.ext (funext fun _ => z) (funext fun _ => z)
theorem chance_pos {P : Deal ρ → Prop} {d} (hd : d ∈ (deal ρ).support) (h : P d) : 0 < ((deal ρ).toOuterMeasure {d | P d}).toReal :=
  ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e) hd h)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))
theorem half_zero (c : ρ.Class) : (0 + 2 ^ 28 * ρ.folds : ℤ) / (2 ^ 29 * ρ.folds) = 0 := by
  have := Groups.folds_pos c
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
theorem line_eq (L : Listing ρ) (more heavy r) : (L.setting more heavy).line r = lineAt ρ r := rfl
theorem sound_of (h : ρ ∈ keys) {L : Listing ρ} (c : L.Checks) {more heavy R}
    (e : ((deal ρ).toOuterMeasure {d | (L.setting more heavy).Δ.pass d}).toReal * R = 1) : (L.setting more heavy).Sound R := by
  refine ⟨fun d p S r s l i m => ?_, e⟩
  obtain ⟨κ, k⟩ := Option.isSome_iff_exists.1 (p.1 S r s l i m)
  have := checkSound _ (lineAt_mem h c r) _ κ k
  rwa [show (L.setting more heavy).Δ.shape r ((L.setting more heavy).Δ.rest d S i) = κ from congrArg (·.getD 0) k]
theorem listSound : ListSound := by
  intro ρ h L c more heavy
  have k := Groups.keys_class h
  have z : (⟨0, 0, 0⟩ : Deal ρ) ∈ (deal ρ).support := by
    have := dealt k 0 0 0
    rwa [secret_zero (by simp), show (fun i : Party ρ => modp (0 : Pair).1 + ∑ e : Fin (ρ.T - 1), xAt i ^ (e.val + 1) • (0 : Fin (ρ.T - 1) → Response) e) = 0 from
      funext fun i => funext fun k => by simp [modp]] at this
  refine ⟨⟨h, lineAt_mem h c⟩, fun r m => ?_, fun R => sound_of h c, fun y => ⟨_, sound_of h c (mul_inv_cancel₀ (chance_pos z ⟨?_, y⟩).ne')⟩⟩
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (c.2.2.1 r m).1
    rw [line_eq, lineAt, e]; exact (columns_spec e).2
  · intro S r _ _ i _
    rw [Groups.rest_held, show Deal.rest ⟨0, 0, 0⟩ S i = 0 by
      rw [Deal.rest, sum_eq_zero fun _ _ => by exact smul_zero _]; exact Prod.ext (funext fun _ => half_zero k) (funext fun _ => half_zero k)]
    exact (checkDecides _ (lineAt_mem h c r)).1
theorem tableFits : TableFits := by
  have a : ∀ L ∈ lines, ∃ ρ ∈ keys, lineAt ρ L.number = L ∧ (columns ρ L.number).isSome := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun L h => ?_⟩
  obtain ⟨ρ, m, e, s⟩ := a L h
  exact ⟨ρ, m, e, ⟨[L.number], []⟩, ⟨by simp, by simp, by simpa using s, .nil, fun _ m => nomatch m⟩, by simp⟩

end Glaze.Game.Joined.Check
