import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.NoiseTailFar
import Graupel.Proof.NoiseTailRows
import Graupel.Proof.RangeUnion
import Graupel.Proof.TwoUpFit
import Graupel.Proof.UpElseExact
import Graupel.Proof.WeightsNum
open Common.Hop Graupel.Proof.Rows Graupel.Proof.Sign Graupel.Reshare Graupel.Reshare.Range
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_mono chance_or chance_exists_le)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Up (Keys)
open Graupel.Proof.Two.Up (start)
open Graupel.Proof.Two.Up.Held (error)
open Graupel.Proof.Two.Actual (engine)
open Graupel.Proof.Up.Sums.Wit (of_draw of_each)
open scoped ENNReal

section
variable {E : Two.Sign.Engine}
def errorOf (κ : Up.Keys E) : E.main.R := κ.table.main + κ.table.a * E.main.into κ.x - E.pay κ.x κ.k.s κ.k.γ
def Drawn (κ : Up.Keys E) : Prop := κ.k.s ∈ testedKey.support ∧ κ.k.γ ∈ (roundedGamma (E.centre κ.k.s)).support
theorem drawn_of {κ : Up.Keys E} {g} (h : κ ∈ (fixed g (start E)).support) : Drawn κ := by
  obtain ⟨rho, -, h⟩ := of_draw h; obtain ⟨seed, -, h⟩ := of_draw h
  obtain ⟨k, hk, h⟩ := of_draw (g := g) h; obtain ⟨x, -, h⟩ := of_draw h; obtain ⟨x', -, h⟩ := of_draw h
  obtain ⟨b, -, h⟩ := of_draw h; obtain ⟨b', -, h⟩ := of_draw h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk; obtain ⟨γ, hγ, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
  obtain ⟨D, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  exact ⟨hs, hγ⟩
theorem avg_start (g) (F : E.main.Sec → ℝ≥0∞) (F' : E.sub.Sec → ℝ≥0∞) (G : E.main.R → ℝ≥0∞) (G' : E.sub.R → ℝ≥0∞) :
    avg (fixed g (start E)) (fun κ => F κ.x + F' κ.x' + G (errorOf κ) + G' (error κ κ.table)) =
      avg E.main.secret F + avg E.sub.secret F' + avg E.main.noise G + avg E.sub.noise G' := by
  have draw {α β : Type} (p : PMF α) (f : α → Prog Sign.Top (Top.Ans E) β) (φ) :
      avg (fixed g (sample p >>= f)) φ = avg p fun a => avg (fixed g (f a)) φ := Hyb.avg_bind' ..
  have ask {β : Type} (z) (f : _ → Prog Sign.Top (Top.Ans E) β) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  have noise (T : Rows) (G : T.R → ℝ≥0∞) (a x m) :
      avg (T.body a x m) (fun b => G (b + a * T.into x - m)) = avg T.noise G := by
    rw [Rows.body, Hyb.avg_map]
    exact congrArg _ (funext fun e => congrArg G (by ring))
  simp only [start, draw, ask, fixed_pure, avg_pure, error, errorOf, Hops.Core.avg_add, avg_const, noise E.main G,
    noise E.sub G']
theorem keys_le {B : Up.Keys E → Prop} {F F' G G'}
    (h : ∀ κ, Drawn κ → B κ → F κ.x ∨ F' κ.x' ∨ G (errorOf κ) ∨ G' (error κ κ.table)) : Range.chance (Two.Actual.keys E) B ≤
      Range.chance E.main.secret F + Range.chance E.sub.secret F' + Range.chance E.main.noise G + Range.chance E.sub.noise G' := by
  have : ∀ z : Sign.Top, Countable (z.Ans E) := by rintro ((z | _ | _ | _) | _ | _ | _) <;> infer_instance
  have e : Range.chance (Two.Actual.keys E) B = lazy (Top.dist _) ((fun κ => decide (B κ)) <$> start _) (fun _ => none) true := by
    rw [lazy_map, Range.chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
  have := lazy_le (Top.dist E) ((fun κ => decide (B κ)) <$> start _) (pure false) (pure false) 1
    (Range.chance E.main.secret F + Range.chance E.sub.secret F' + Range.chance E.main.noise G + Range.chance E.sub.noise G') fun g => by
      rw [← avg_true, fixed_map, avg_map]
      simp only [Range.chance_eq]
      refine le_add_left (le_trans (avg_le_avg fun κ m => ?_) (avg_start g _ _ _ _).le)
      by_cases b : B κ
      · refine le_trans (b := 1) (by simp [b, indB]) ?_
        rcases h κ (drawn_of m) b with k | k | k | k <;> simp [k, ind, le_add_right]
      · simp [b, indB]
  simp only [lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, zero_add, mul_zero] at this
  rwa [e]
end

theorem chance_at {α : Type} {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (P : α → Prop) :
    Range.chance (each n p) (fun v => P (v i)) = Range.chance (p i) P := by
  rw [Range.chance_eq, Range.chance_eq, mean_each_update _ i]
  simp only [update_self, mean_const]
theorem loud (l : List Row) : Range.chance (rowErrors l) (¬ Quiet l ·) ≤ l.length * .ofReal (2 ^ (-1000 : ℝ)) := by
  rw [rowErrors, Weights.chance_map]
  refine le_trans (chance_mono _ fun e m h => ?_) ((chance_exists_le _ (fun i (e : Fin l.length → Parts) => 42200 < Rows.size (e i))
    _ fun i => (chance_at (fun i : Fin l.length => l[i].error) i (42200 < Rows.size ·)).trans_le ?_).trans_eq
      (by rw [Fintype.card_fin]))
  · by_contra c
    refine h fun i => ⟨e i, not_lt.1 fun k => c ⟨i, k⟩, fun ⟨b, k⟩ => ?_, rfl⟩
    have := of_each m i
    rw [Row.error, k] at this
    exact (PMF.mem_support_pure_iff ..).1 this
  · unfold Row.error
    split
    · rw [Range.chance_eq, mean_pure', ind, if_neg (by simp [Rows.size])]; exact zero_le
    · exact far.1
theorem secret_le (peak : Peak) (heavy : Heavy) (line : Line) :
    Range.chance (skSecrets 284.3) (fun x => ¬ Inside (RingSk.element x.1) ∨ ∃ b, prf < Rows.size (x.2 b)) ≤
      .ofReal (2 ^ (-133 : ℝ)) + (.ofReal (2 ^ (-133 : ℝ)) + .ofReal (2 ^ (-133 : ℝ))) + 3 * .ofReal (2 ^ (-1000 : ℝ)) := by
  refine (chance_or ..).trans (add_le_add ?_ ?_)
  · have : Range.chance (skSecrets 284.3) (fun x => ¬ Inside (RingSk.element x.1)) = Range.chance (partsOf sparseTernary) fun v => ¬ Inside (RingSk.element v) := by
      simp only [Range.chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
    refine this.trans_le (le_trans (chance_mono _ fun v _ h => ?_) ((chance_or ..).trans
      (add_le_add peak ((chance_or ..).trans (add_le_add line heavy)))))
    simpa only [Inside, not_and_or, not_forall, not_le] using h
  · have : Range.chance (skSecrets 284.3) (fun x => ∃ b, prf < Rows.size (x.2 b)) =
        Range.chance (each 3 fun _ => partsOf (gauss 284.3)) fun w => ∃ b, prf < Rows.size (w b) := by
      simp only [Range.chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
    exact this.trans_le ((chance_exists_le _ _ _ fun b => (chance_at _ b (prf < Rows.size ·)).trans_le far.2).trans_eq (by simp))
theorem total : 4 * 2 ^ (-133 : ℝ) + 51 * 2 ^ (-1000 : ℝ) ≤ (2 ^ (-130.91 : ℝ) : ℝ) := by
  have a := Range.nat_le_rpow 4350 1209 100 (e := 12.09) (by norm_num) (by norm_num) (by decide +kernel)
  have b : (2 : ℝ) ^ (-1000 : ℝ) ≤ 2 ^ (-143 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [show (-130.91 : ℝ) = 12.09 + -143 by norm_num, show (-133 : ℝ) = (10 : ℕ) + -143 by norm_num, Real.rpow_add two_pos,
    Real.rpow_add two_pos, Real.rpow_natCast]
  have c : (0 : ℝ) < 2 ^ (-143 : ℝ) := by positivity
  push_cast at a
  generalize (2 : ℝ) ^ (-143 : ℝ) = x at *
  generalize (2 : ℝ) ^ (-1000 : ℝ) = y at *
  generalize (2 : ℝ) ^ (12.09 : ℝ) = z at *
  nlinarith

theorem draws_le (peak : Peak) (heavy : Heavy) (second : Second) (line : Line) :
    Range.chance (skSecrets 284.3) (fun x => ¬ Inside (RingSk.element x.1) ∨ ∃ b, prf < Rows.size (x.2 b)) +
      Range.chance (coefficientsOf ternary) (fun y => ∃ σ : Emb, s2max < ‖σ (RingSk.ofOk (RingOk.element y))‖) +
      Range.chance (rowErrors rowsUnderSk) (¬ Quiet rowsUnderSk ·) +
      Range.chance rowsOk.noise (fun e => ¬ Quiet rowsUnderOk e.1) ≤ .ofReal (2 ^ (-130.91 : ℝ)) := by
  have side : Range.chance rowsOk.noise (fun e => ¬ Quiet rowsUnderOk e.1) =
      Range.chance (rowErrors rowsUnderOk) (¬ Quiet rowsUnderOk ·) := by
    simp only [Range.chance_eq, mean_bind', mean_pure', mean_const]
  refine (add_le_add (add_le_add (add_le_add (secret_le peak heavy line) second) (loud rowsUnderSk))
    (side.trans_le (loud _))).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal total))
  rw [Two.Rows.counts_held.1.1, Two.Rows.counts_held.2.2.2.1, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  push_cast; ring
theorem rare_of (peak : Peak) (heavy : Heavy) (second : Second) (line : Line) : Rare := fun K Z dS => by
  refine (keys_le (E := engine Z dS) fun κ drawn bad => ?_).trans (draws_le peak heavy second line)
  by_contra c
  simp only [not_or, not_not, not_exists, not_lt] at c
  exact bad ⟨(short _ drawn.1).2 _ drawn.2, fun d G => phased K Z dS κ d G c.1.1 c.2.1 c.1.2 (short _ drawn.1).1 c.2.2.1 c.2.2.2⟩
end Graupel.Proof.Noise.Tail
