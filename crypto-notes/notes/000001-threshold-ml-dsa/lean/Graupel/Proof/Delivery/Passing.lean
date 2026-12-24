import Graupel.Proof.Delivery.TieJoin
import Graupel.Proof.Delivery.TieLaws
import Graupel.Proof.Figures.PickBase
open Graupel.Proof.Figures
/-! # Graupel: from a test on the streams to the evaluator's own test -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control
open Common (avg avg_bind)
open Common.Hop (avg_const avg_map avg_le_avg)
open scoped ENNReal

/-- An evaluator whose blocks are the streams, and whose test is P. -/
def tester (E : Evaluator) (P : Streams → Prop) : Evaluator where
  Block := Streams
  eval _ α := α
  passes := P
  ctNonce _ _ := 0
  ctValue _ _ _ _ := 0
  ctReject _ _ _ _ := 0
  scaled := E.scaled
  scaled_near := E.scaled_near
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {t : Task} {a : Attempt} {P : Streams → Prop} {p η : ℝ}
theorem Passing.streamed (h : Passing E P p η) : Streamed (tester E P) p := ⟨h.rate_nonneg, fun _ _ _ => Iff.rfl, fun _ => h.often⟩
/-- The hop from the run with random functions to the generator's real game. -/
def TiedOn : Prop := Honestly fun E F T N C t I msg => ∀ ε P p η a, N ≤ 128 → a ∈ I → 0 ≤ ε → E.Correct ε → Passing E P p η →
  genReal (tester E P) t a - (t.extra.val + 1 : ℕ) * η - ε - 1 / 2 ^ 35 ≤ rfPlain F T N C t I msg a

namespace Tie
/-- Some block of the batch meets the test and is refused. -/
def Refused (E : Evaluator) (P : Streams → Prop) (t : Task) (table : Table) (α : Fin 8 → Streams) : Prop :=
  ∃ k : Fin 8, k.val ≤ t.extra.val ∧ P (α k) ∧ ¬ E.passes (E.eval table (α k))
theorem clear_tester (table K s Γ A) : clear (tester E P) t a anyTable K s Γ A ≤ clear E t a table K s Γ A +
    _root_.Common.avg (unif (Fin 8 → Streams)) fun α => if Refused E P t table α then 1 else 0 := by
  unfold clear
  rw [← avg_add]
  refine avg_le_avg fun α _ => ?_
  by_cases r : Refused E P t table α
  · rw [if_pos r]
    exact le_trans (avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => by split_ifs <;> simp) le_add_self
  · refine le_trans ?_ le_self_add
    iterate 4 refine avg_le_avg fun _ _ => ?_
    split_ifs with g g'
    · rfl
    · exact absurd ⟨fun k le => not_not.1 fun no => r ⟨k, le, g.1 k le, no⟩, g.2⟩ g'
    · exact zero_le
    · rfl
theorem refused_le (h : Passing E P p η) : _root_.Common.avg keyGenDist (fun κ => _root_.Common.avg (unif (Fin 8 → Streams)) fun α =>
    if Refused E P t κ.table α then 1 else 0) ≤ (t.extra.val + 1 : ℕ) * .ofReal η := by
  let bad (κ : Keys) (α : Streams) : ℝ≥0∞ := if P α ∧ ¬ E.passes (E.eval κ.table α) then 1 else 0
  have one : _root_.Common.avg keyGenDist (fun κ => _root_.Common.avg (unif Streams) (bad κ)) ≤ .ofReal η := by
    refine le_of_eq_of_le ?_ ((@avg_event _ (keyGenDist.bind fun κ => (unif Streams).map (κ, ·))
      (fun x => P x.2 ∧ ¬ E.passes (E.eval x.1.table x.2)) fun _ => inferInstance).trans_le h.seldom)
    rw [avg_bind]
    exact tsum_congr fun κ => congrArg _ (avg_map (unif Streams) (κ, ·) fun x : Keys × Streams => bad x.1 x.2).symm
  let K : Finset (Fin 8) := {k | k.val ≤ t.extra.val}
  have count : #K = t.extra.val + 1 := (show ∀ e : Fin 8, #{k : Fin 8 | k.val ≤ e.val} = e.val + 1 by decide) t.extra
  calc _ ≤ _root_.Common.avg keyGenDist fun κ => _root_.Common.avg (unif (Fin 8 → Streams)) fun α => ∑ k ∈ K, bad κ (α k) := by
        refine avg_le_avg fun κ _ => avg_le_avg fun α _ => ?_
        split_ifs with r
        · obtain ⟨k, le, no⟩ := r
          exact le_of_eq_of_le (if_pos no).symm (single_le_sum (f := fun k => bad κ (α k)) (fun _ _ => zero_le)
            (mem_filter.2 ⟨mem_univ k, le⟩))
        · exact zero_le
    _ = ∑ _k ∈ K, _root_.Common.avg keyGenDist fun κ => _root_.Common.avg (unif Streams) (bad κ) := by
        refine Eq.trans (congrArg _ (funext fun κ => (avg_sum _ K fun k (α : Fin 8 → Streams) => bad κ (α k)).trans
          (sum_congr rfl fun k _ => avg_coord k (bad κ)))) (avg_sum keyGenDist K fun _ κ => _root_.Common.avg (unif Streams) (bad κ))
    _ ≤ _ := by rw [sum_const, count, nsmul_eq_mul]; exact mul_le_mul_right one _
/-- For one key on which the evaluator is right, the real shares do as well as those in the clear, less their distance. -/
theorem one_table (close : Close) (pos : 0 < T) (many : T ≤ #t.signers) (most : N ≤ 128)
    (inside : ∀ j ∈ t.signers, j.val < N) (has : t.Has a) (κ : Keys) (right : E.Right κ) (apart : Apart κ.table.A) :
    clear E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A ≤
      _root_.Common.avg (unif (Fin (T - 1) → RQ)) (fun co => _root_.Common.avg (unif (Fin 8 → Streams)) fun α =>
        _root_.Common.avg (unif (Party → Use.Coins .wideNoise)) fun u => _root_.Common.avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
        _root_.Common.avg (unif (Party → Party → Vec 6 Fq)) fun v => _root_.Common.avg challengeDraw fun pick =>
          if E.Right κ ∧ Apart κ.table.A ∧ Good E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A α (realShares F T N κ co t.signers
            (E.eval κ.table (α ⟨a.val / 7, by omega⟩)) a.position u u') (padSum t.signers v) pick then 1 else 0) + 1 / 2 ^ 36 := by
  refine (avg_const (unif (Fin (T - 1) → RQ)) _).ge.trans (avg_le_add fun co _ => avg_le_add fun α _ => ?_)
  by_cases passes : ∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval κ.table (α k))
  swap
  · exact le_trans (avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => (if_neg fun g => passes g.1).le) zero_le
  let ψ (Y : Vec 5 Fq × Vec 6 Fq) (w : Rounded) : ℝ≥0∞ := _root_.Common.avg challengeDraw fun pick => if ∃ jc ∈ pick,
    (let r := rejectionTest (generate (seedOf κ.sk) (α ⟨a.val / 7, by omega⟩)) a.position jc.2 κ.s κ.Γ; r.2 (rangeOf r.1)) ∧
      (responseAt κ.table.A κ.s Y w jc.1 jc.2).Fits then 1 else 0
  have key := close E F T N κ co t.signers (α ⟨a.val / 7, by omega⟩) a.position
    (fun Y => _root_.Common.avg (unif (Party → Vec 6 Fq)) fun P => ψ Y (wOne t.signers κ.table.A Y P)) pos many most inside right
    (passes _ (by have : a.val < 7 * (t.extra.val + 1) := has; dsimp only; omega))
    fun Y => avg_le _ fun _ => avg_le _ fun _ => by split_ifs <;> simp
  refine le_of_eq_of_le ?_ (key.trans_eq (congrArg (· + _) ?_))
  · refine congrArg _ (funext fun u => congrArg _ (funext fun u' => Eq.trans ?_ (clear_law _ _ (ψ _))))
    refine congrArg _ (funext fun P => congrArg _ (funext fun pick => if_congr ?_ rfl rfl))
    exact ⟨fun g => g.2, fun g => ⟨passes, g⟩⟩
  · refine congrArg _ (funext fun u => congrArg _ (funext fun u' => Eq.trans (pads_law _ _ (card_pos.1 (by omega)) (ψ _)).symm ?_))
    refine congrArg _ (funext fun v => congrArg (_root_.Common.avg challengeDraw) (funext fun pick => if_congr ?_ rfl rfl))
    exact ⟨fun g => ⟨right, apart, passes, g⟩, fun g => g.2.2.2⟩
theorem table_le_drawn (spread : Spread) (close : Close) {ε : ℝ} (correct : E.Correct ε)
    (pos : 0 < T) (many : T ≤ #t.signers) (most : N ≤ 128) (inside : ∀ j ∈ t.signers, j.val < N) (has : t.Has a) :
    _root_.Common.avg keyGenDist (fun κ => clear E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A) ≤
      drawn F T N t a + 1 / 2 ^ 36 + .ofReal ε + 1 / 2 ^ 370 := by
  have far : _root_.Common.avg keyGenDist (fun κ => if ¬ Apart κ.table.A then 1 else 0) ≤ 1 / 2 ^ 370 := by
    rw [avg_keys fun A _ _ _ => if ¬ Apart A then 1 else 0]
    simp only [avg_const]
    exact (avg_event _ fun A => ¬ Apart A).trans_le spread
  have wrong : _root_.Common.avg keyGenDist (fun κ => if ¬ E.Right κ then 1 else 0) ≤ .ofReal ε := (avg_event ..).trans_le correct
  refine le_trans ?_ (add_le_add (add_le_add_right wrong _) far)
  rw [drawn, ← avg_const keyGenDist (1 / 2 ^ 36), ← avg_add, ← avg_add, ← avg_add]
  refine avg_le_avg fun κ _ => ?_
  by_cases right : E.Right κ
  swap; · rw [if_pos right]; exact (clear_le_one ..).trans (le_add_right le_add_self)
  by_cases apart : Apart κ.table.A
  swap; · rw [if_pos apart]; exact (clear_le_one ..).trans le_add_self
  exact (one_table close pos many most inside has κ right apart).trans (le_add_right le_self_add)
theorem joinedOn (runs : Runs) (fresh : Fresh) (spread : Spread) (close : Close) : TiedOn :=
  fun E F T N C t I msg few many good any has ε P p η a most mem pos correct passing => by
  have one : _root_.Common.avg (unif Mat) (fun A => _root_.Common.avg testedKey fun s => _root_.Common.avg (roundedGamma (gammaCentre s)) fun Γ =>
      _root_.Common.avg (unif GeneratorSeed) fun K => clear (tester E P) t a anyTable K s Γ A) ≤
      _root_.Common.avg keyGenDist (fun κ => clear (tester E P) t a anyTable (seedOf κ.sk) κ.s κ.Γ κ.table.A) + .ofReal (2 ^ (-1480 : ℝ)) := by
    rw [avg_keys fun A s Γ sk => clear (tester E P) t a anyTable (seedOf sk) s Γ A]
    exact avg_le_add fun _ _ => avg_le_add fun _ _ => avg_le_add fun _ _ => seed_near fun _ => clear_le_one ..
  have own : _root_.Common.avg keyGenDist (fun κ => clear (tester E P) t a anyTable (seedOf κ.sk) κ.s κ.Γ κ.table.A) ≤
      _root_.Common.avg keyGenDist (fun κ => clear E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A) + (t.extra.val + 1 : ℕ) * .ofReal η :=
    ((avg_le_avg fun κ _ => clear_tester κ.table ..).trans_eq (avg_add ..)).trans (add_le_add_right (refused_le passing) _)
  have two := table_le_drawn (F := F) spread close correct (by omega) many most (fun j m => (good j m).1) (has a mem)
  have all := one.trans (add_le_add_left (own.trans (add_le_add_left (two.trans (add_le_add_left (add_le_add_left
    (add_le_add_left (fresh E F T N t msg a) _) _) _)) _)) _)
  have last := runs E F T N C t I msg few many good any has a most mem
  generalize hx : lazy laws (shortRun F T N t msg a) (fun _ => none) true = x at all last
  have fin : x ≠ ⊤ := hx ▸ PMF.apply_ne_top _ _
  have real := ENNReal.toReal_mono (by finiteness) all
  rw [← genReal_eq, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_ofReal pos,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal passing.refusal_nonneg, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at real
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at real
  have tiny : (2 : ℝ) ^ (-1480 : ℝ) ≤ 1 / 2 ^ 38 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-1480 : ℝ) ≤ -((38 : ℕ) : ℝ) by norm_num)).trans_eq (by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  have less : (1 : ℝ) / 2 ^ 370 ≤ 1 / 2 ^ 39 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  generalize (1 : ℝ) / 2 ^ 370 = y at real less
  linarith
end Tie
end Graupel.Luck
