import MoulinMajority.Sealed.Identify.Proof.RefuseFrom
import MoulinMajority.Sealed.Identify.Proof.MissAll
/-! # The bound on refusals over ideal channels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Refuse
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Live (middleGame oldPoints badKey)
open MoulinMajority.Sealed.Identify.Miss hiding Vis toVis fromVis allFail at_table taggedFail
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {g : Oracles} {tag : ℕ → Dig → Dig → Prop} {m : Bytes} {n k j : ℕ}

theorem at_table (hG : G.Ok) (jk : j ≤ k) (last : α → GameState G → X Bool) (A : Adversary G α)
    (h : ∀ a z, fixed g (last a z) true ≠ 0 → ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, AllRefuse g z (Miss.under tag J) m j) :
    fixed g ((gameOn last).play A) true ≤ ENNReal.ofReal (samplerFactor G) *
      ((k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (middleGame A (allFail (Miss.under tag I) m j)) true + fixed g (middleGame A (fun _ => badKey Bad)) true) +
      fixed g ((game inconsistent).play fun u => (fun _ => ()) <$> A u) true + ((G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ))) := by
  let P (y : α × Rec G) (s : State G) : Prop := ¬ s.BrokenAt g ∧ ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, Vis g y.2 s (Miss.under tag J) m j
  let F (a : α) (z : St (later G g)) : ℝ≥0∞ := if z.2.2 = false ∧ ¬ z.2.1.BrokenAt g then fixed g (last a (Correct.drop z)) true else 0
  have one := val_split (step Task.plan (strict G g)) (fun a z => fixed g (last a (Correct.drop z)) true) (fun a z => if z.2.2 = false then fixed g (last a (Correct.drop z)) true else 0)
    (fun _ z => if z.2.2 then 1 else 0) (fun a z => by
      cases e : z.2.2
      · simp
      · simpa using PMF.coe_le_one _ _) (A ()) (.empty, GameState.init.2, false)
  have two := val_split (step Task.plan (strict G g)) (fun a z => if z.2.2 = false then fixed g (last a (Correct.drop z)) true else 0) F
    (fun a z => fixed g (inconsistent a (Correct.drop z).2) true) (fun a z => by
      simp only [F, fixed_broken, Correct.drop]
      by_cases e : z.2.2 = false <;> by_cases b : z.2.1.BrokenAt g <;> simp [e, b]
      exact (PMF.coe_le_one _ _)) (A ()) (.empty, GameState.init.2, false)
  have three := (records G α _ (strict G g) (MoulinMajority.Reached g) F (fun y z => paid g (fun y s => pure (decide (P y s))) y z.2) (A ()) _ Correct.strict_plain
    reached_steady Relation.ReflTransGen.refl).1 fun a L z hz tr => by
      simp only [F]
      split_ifs with e
      swap; · exact zero_le
      by_cases u : fixed g (last a (Correct.drop z)) true = 0
      · rw [u]; exact zero_le
      obtain ⟨I, hI, all⟩ := h a _ u
      have : P (a, L) z.2.1 := ⟨e.2, I, hI, fun J hJ => toVis hG hz e.1 tr (all J hJ)⟩
      simp only [paid, e.1, Bool.false_eq_true, if_false, fixed_pure, decide_eq_true this, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
  have four := (strict_left (g := g) hG (fun y s => pure (decide (P y s))) (recorded (A ()) {}) (GameState.init.2, false)).trans (left_mid hG P _)
  have five := (records G α _ (midMode g) Live.Reached (fun a z => (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (allFail (Miss.under tag I) m j a z) true + fixed g (badKey Bad z) true)
    (fun y z => if z.2.2 = false ∧ ¬ z.2.1.Split ∧ P y z.2.1 then 1 else 0) (A ()) (GameState.init.2, false) link_mid_plain
    Live.reached_steadyM Relation.ReflTransGen.refl).2 fun a L z hz tr => by
      obtain ⟨w, s, l⟩ := z
      split_ifs with e
      swap; · exact zero_le
      obtain ⟨rfl, split, whole, I, hI, v⟩ := e
      by_cases fit : ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Bad (g (.a x.2.rho)) k
      · refine le_add_left (le_of_eq ?_)
        obtain ⟨x, hx, rest⟩ := fit
        unfold badKey
        rw [fixed_bind, Live.fixed_reports, PMF.pure_bind, fixed_pure, PMF.pure_apply,
          if_pos (decide_eq_true ⟨rfl, split, _, List.mem_map_of_mem hx, rest⟩).symm]
      refine le_add_right (one_le_share jk hI fun J hJ => ?_)
      obtain ⟨count, each⟩ := fromVis hG hz (presents G g _ hG hz rfl) tr whole fit (v J hJ)
      show fixed g (allFail (Miss.under tag J) m j a (w, s, false)) true = 1
      rw [allFail, if_pos ⟨rfl, count⟩, Live.fixed_listFail g _ _ each, PMF.pure_apply, if_pos rfl]
  have six : val (step Task.plan (midMode g)) (fun a z => (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (allFail (Miss.under tag I) m j a z) true + fixed g (badKey Bad z) true) (A ())
      (.empty, GameState.init.2, false) = (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (middleGame A (allFail (Miss.under tag I) m j)) true + fixed g (middleGame A (fun _ => badKey Bad)) true := by
    simp only [← val_mid, Hop.val, avg, mul_add, ENNReal.tsum_add, mul_left_comm _ (k.choose j : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_left]
    simp only [Finset.mul_sum _ _ (DFunLike.coe _ _)]
    exact congrArg (fun x => _ * x + _) (Summable.tsum_finsetSum fun _ _ => ENNReal.summable)
  have lost := Correct.lost_le (g := g) hG (fun _ => (fun _ => ()) <$> A ())
  have key : val (step Task.plan (strict G g)) (fun a z => fixed g (inconsistent a (Correct.drop z).2) true) ((fun _ => ()) <$> A ()) (.empty, GameState.init.2, false) =
      fixed g ((game inconsistent).play fun u => (fun _ => ()) <$> A u) true :=
    (Correct.play_strict (fun a z => inconsistent a z.2) fun u => (fun _ => ()) <$> A u).symm
  refine (Correct.play_strict last A).trans_le (one.trans ((add_le_add lost (two.trans (add_le_add key.le (three.trans (four.trans
    (add_le_add le_rfl (mul_le_mul_right (five.trans six.le) _))))))).trans_eq ?_))
  ring
theorem bad_rare : mean (unif Mat) (fun A => mean keyLaw fun k => ind (Bad A k)) ≤ .ofReal Chain.eMatrix :=
  le_trans (mean_mono _ fun A _ => mean_le _ fun _ _ => ind_mono fun u => (⟨_, u⟩ : ∃ cls, ¬ Chain.Good cls A)) ((Live.mean_chance _ _).trans_le Test.matrices)
theorem refuseBelow : RefuseBelow := by
  intro G α last A tag m n k j N r hG jk moves opens h
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have a := lazy_le_many Ora.law _ _ _ _ _ _ _ _ fun g => at_table (g := g) hG jk last A (h g)
  have kc : lazy Ora.law ((game inconsistent).play fun u => (fun _ => ()) <$> A u) (fun _ => none) true ≤ .ofReal (checkError G + G.maxKeys / 2 ^ 146) :=
    (ofReal_chance _ _).symm.trans_le (ENNReal.ofReal_le_ofReal (keyConsistent G _ hG))
  have e : (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) ≤ .ofReal (checkError G) :=
    (ENNReal.ofReal_toReal (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])).symm.trans_le (ENNReal.ofReal_le_ofReal (terms_le G.maxRuns))
  have hx : 0 ≤ 0.6178 + ((N : ℝ) + 1) / 2 ^ 368 := by positivity
  have sum : ∑ I ∈ powersetCard j (range n), lazy Ora.law (middleGame A (allFail (Miss.under tag I) m j)) (fun _ => none) true ≤
      .ofReal (n.choose j * (0.6178 + (N + 1) / 2 ^ 368) ^ j) := by
    refine (sum_le_card_nsmul _ _ _ fun I _ => taggedFail hG A _ j N moves).trans ?_
    rw [card_powersetCard, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx,
      ENNReal.ofReal_add (by norm_num) (by positivity)]
    gcongr
    exact Live.stale_le _
  have c : lazy Ora.law (middleGame A fun _ => badKey Bad) (fun _ => none) true ≤ .ofReal (r * (1 / 2 ^ 198 + N / 2 ^ 241)) := by
    refine (Live.records_opens hG bad_rare A moves (r := r) ?_).trans ?_
    · exact (show Live.opensKey = startsKey from funext fun x => by cases x <;> rfl) ▸ opens
    have mat : Chain.eMatrix ≤ 1 / 2 ^ 198 := by
      have : (1 : ℝ) / 2 ^ 4400 ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (add_le_add le_rfl this).trans (le_of_eq ?_)
      norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_natCast (1024 * _), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    push_cast
    exact le_of_eq (by ring)
  have h1 : 0 ≤ (n.choose j : ℝ) * (0.6178 + (N + 1) / 2 ^ 368) ^ j / k.choose j := by positivity
  have h3 : 0 ≤ (r : ℝ) * (1 / 2 ^ 198 + N / 2 ^ 241) := by positivity
  have h4 : 0 ≤ checkError G + G.maxKeys / 2 ^ 146 := by positivity
  have h5 := mul_nonneg r0 (add_nonneg h1 h3)
  have all : refuseBound G n k j N r = samplerFactor G * (n.choose j * (0.6178 + (N + 1) / 2 ^ 368) ^ j / k.choose j + r * (1 / 2 ^ 198 + N / 2 ^ 241)) +
      (checkError G + G.maxKeys / 2 ^ 146) + checkError G := by unfold refuseBound blameError; ring
  rw [all, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h5 h4) f0), ofReal_chance, ENNReal.ofReal_add (add_nonneg h5 h4) f0, ENNReal.ofReal_add h5 h4,
    ENNReal.ofReal_mul r0, ENNReal.ofReal_add h1 h3]
  exact a.trans (add_le_add (add_le_add (mul_le_mul_right (add_le_add (share_le jk sum) c) _) kc) e)
end MoulinMajority.Sealed.Identify.Refuse
