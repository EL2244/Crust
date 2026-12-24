import Rime.Witness.Gaussian.Zero
import Rime.Witness.Live.Check
import Rime.Witness.Live.Fine
open Common
noncomputable section
namespace Rime.Live
open Classical Finset Function
def _root_.Rime.PieceDist.v₁ : PieceDist → ℕ | .gauss a _ => a | .uniform => 0
def _root_.Rime.PieceDist.v₂ : PieceDist → ℕ | .gauss _ b => b | .uniform => 0
abbrev _root_.Rime.Row.vp1 (ρ : Row) := ρ.dist.v₁
abbrev _root_.Rime.Row.vp2 (ρ : Row) := ρ.dist.v₂
abbrev _root_.Rime.Line.vp1 (ℓ : Line) := ℓ.dist.v₁
abbrev _root_.Rime.Line.vp2 (ℓ : Line) := ℓ.dist.v₂
def widths : List ((ℕ × ℕ) × ℕ × ℕ) := [((13998, 256), 552, 256), ((14689, 256), 557, 256),
  ((32 * 213400000, 1), 213400000, 1), ((32 * 210000000, 1), 210000000, 1), ((32 * 240400000, 1), 240400000, 1),
  ((32 * 190800000, 1), 190800000, 1), ((2 ^ 32 - 16, 1), 2 ^ 28, 1)] ++ stockRows.map (fun ρ => ((32 * ρ.V, 1), ρ.V, 1)) ++ gaussWidths
theorem samp_zero : ∀ v ∈ widths, ∃ X, gaussianSample v.1 v.2 X = some 0 := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 nonce_zero⟩, gauss_zero⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨zero₁, zero₂, zero₃, zero₄, zero₅, zero₆, zero₇⟩
theorem keyCheck_zero (nb nom lam : ℕ) (off : ℤ) (h : off + lam + 1176 ≤ 0) : keyCheck nb nom lam off 0 = true :=
  check_zero nb nom lam off h
def fine : Out := fineOut
theorem fine_admissible : admissible (sampleInBall fine) = true := by
  have e : ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times fineBall (conj fineBall) m ^ 2 ≤ 2048 := by
    rw [sum_filter, Fin.sum_univ_def, times_eq, fine_energy]; norm_num
  simp only [fine, fine_ball, admissible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨fine_small, fine_weight⟩, e⟩
theorem fine_ne : take 48 fine ≠ List.replicate 48 0 := by unfold fine; decide +kernel
theorem least_some {α : Type} (f : α → ℤ) (a : α) (l : List α) : ∃ j, least (a :: l) f = some j := by
  unfold least
  rw [List.foldl_cons]
  generalize (none : Option α).elim a _ = b
  induction l generalizing b with
  | nil => exact ⟨b, rfl⟩
  | cons c l ih => exact ih _
theorem choose_fine (hidden : ℕ) (t : Vec 6 Fq) (C : Cells) : ∃ j, choose hidden t C (fun _ => sampleInBall fine) = some j := by
  unfold choose
  simp only [fine_admissible, List.filter_true, List.finRange_succ]
  exact least_some _ _ _
def places : List Place := (lines.take 2).flatMap (·.places)
theorem scale_zero {n : ℕ} (c : Challenge) : scale c (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
theorem energy_zero (c : Challenge) : energy c 0 = 0 := by simp [energy, scale_zero]
theorem cross_zero (c : Challenge) : cross c 0 0 = 0 := by simp [cross, dot]
def floorAt (P : Place) (U R : ℕ) : Verdict :=
  let T := powers (2 ^ 32 * P.Z) 80 160
  let fl : ℤ := 2 ^ 32 * P.Phi
  let a := expOf T (2 ^ 32 * P.lnMZ)
  let a' := expOf T (2 ^ 32 * (P.lnMZ + P.Qb) + 1)
  let gap := if fl ≤ a then a - min fl a' else max (a' - fl) 0
  if U < P.Phi then (if (P.Phi * (R + 1) : ℤ) ≤ 2 ^ 32 * a' then .accept else .mark)
  else if (2 ^ 64 - P.Phi) * (R + 1 : ℤ) ≤ 2 ^ 32 * gap then .accept else .excuse
theorem floor_at (P : Place) (c : Challenge) (U R : ℕ) : floorRule P c 0 0 0 U R = floorAt P U R := by
  simp only [floorRule, floorOn, floorAt, energy_zero, cross_zero, mul_zero, zero_add, sub_zero, Int.zero_ediv, add_zero]
theorem floor_zero : ∀ P ∈ places, ∀ c, floorRule P c 0 0 0 0 0 = .accept ∧
    floorRule P c 0 0 0 (2 ^ 64 - 1) (2 ^ 64 - 1) = .excuse := by
  have : ∀ P ∈ places, floorAt P 0 0 = .accept ∧ floorAt P (2 ^ 64 - 1) (2 ^ 64 - 1) = .excuse := by decide +kernel
  intro P h c; simp only [floor_at]; exact this P h
theorem accept_zero : ∀ ρ ∈ liveRows, ∀ c, accept ρ.Z ρ.L ρ.lnMZ c 0 0 0 = true := by
  have : ∀ ρ ∈ liveRows, ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0 :=
    anyK (by decide +kernel) fun _ _ h => h
  intro ρ h c
  have z : le (0 : B 8) = 0 := by simp [le]
  simp only [accept, energy_zero, cross_zero, mul_zero, zero_add, Int.toNat_natCast, Pi.zero_apply, z, Bool.or_eq_true,
    decide_eq_true_eq]
  exact .inr (this ρ h)
def low : Vec 6 ℤ := fun _ => -4096
theorem low_eq : centred (-decodeHigh (encodeHigh 0)) = low := by
  funext i
  show (-(((Fin.ofNat 1024 ((0 : Fq).val / 2 ^ 13)).val * 2 ^ 13 + 2 ^ 12 : ℕ) : Fq)).valMinAbs = -4096
  decide +kernel
theorem short_zero (P : Place) : short P 0 low = true := by
  simp only [short, size, low, Bool.and_eq_true, decide_eq_true_eq, Finset.sup_le_iff]
  exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => by simp⟩
theorem scale_low (c : Challenge) (i : Fin (6 * 256)) : scale c low i = -4096 * times c (fun _ => 1) i.modNat := by
  simp only [scale, ringMul, low, times, mul_sum, Int.cast_id]
  exact sum_congr rfl fun e _ => by ring
theorem sum_one : ∀ P ∈ places, sumTest P [(sampleInBall fine, 0, low)] = true := by
  have e : ∑ i, scale (conj (sampleInBall fine)) low i ^ 2 = 6 * (4096 ^ 2 * 12424) := by
    have f := fine_flat
    rw [← times_eq, ← Fin.sum_univ_def, ← fine_ball] at f
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [scale_low, mul_pow, ← mul_sum]
    have m (a : Fin 6) (b : Fin 256) : (finProdFinEquiv (a, b)).modNat = b := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
    simp only [m, fine, f]; simp
  have : ∀ P ∈ places, (6 * (4096 ^ 2 * 12424) : ℤ) ≤ (90317 * 1 * (P.V + 5592406) : ℕ) := by decide +kernel
  intro P h
  simp only [sumTest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, scale_zero, e, List.length_cons,
    List.length_nil, zero_add, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simp, this P h⟩
end Rime.Live
