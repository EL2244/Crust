import MoulinMajority.Sealed.Identify.Proof.MissPlan
import MoulinMajority.Live.Proof.Link.AfterCommit
/-! # From the steps to the bound on misses over ideal channels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof MeasureTheory
open MoulinMajority.Live (middleGame middleHost oldPoints Unfit Atypical Typical badKey)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {g : Oracles}

theorem lazy_le_many {Z ι : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' p'' : Prog Z V Bool) (s : Finset ι) (q : ι → Prog Z V Bool)
    (c w d : ℝ≥0∞) (h : ∀ g, fixed g p true ≤ c * (w * ∑ i ∈ s, fixed g (q i) true + fixed g p' true) + fixed g p'' true + d) :
    lazy ν p (fun _ => none) true ≤ c * (w * ∑ i ∈ s, lazy ν (q i) (fun _ => none) true + lazy ν p' (fun _ => none) true) + lazy ν p'' (fun _ => none) true + d := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_fixed p'' indB),
    lintegral_const_mul _ (((Finset.measurable_fun_sum _ fun i _ => measurable_fixed (q i) indB).const_mul w).fun_add (measurable_fixed p' indB)),
    lintegral_add_right _ (measurable_fixed p' indB), lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => measurable_fixed (q i) indB), lintegral_finsetSum _ fun i _ => measurable_fixed (q i) indB, lintegral_const, measure_univ, mul_one]
theorem strict_left (hG : G.Ok) (last : α → State G → X Bool) (p : Prog (Move G) Move.Reply α) (s) :
    worth Task.plan (strict G g) (paid g last) p s ≤ worth Task.plan (leftMode g) (paid g last) p s := by
  have e : strict G g = mode' Task.plan (later G g) true (·.redraw Task.plan) 0 := by
    unfold strict mode'
    congr 1
    funext w a κ
    simp only [Nat.not_lt_zero, and_false, exists_false, if_false]
  have up (k : ℕ) : worth Task.plan (mode' Task.plan (later G g) true (·.redraw Task.plan) 0) (paid g last) p s ≤
      worth Task.plan (mode' Task.plan (later G g) true (·.redraw Task.plan) k) (paid g last) p s := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraws G α _ _ _ p s hG (planned G hG) (later_ok g last) k)
  rw [e]
  exact (up _).trans (worth_redraw_le programs keeps hG (planned G hG) _ _ _ p s)
theorem left_mid (hG : G.Ok) (P : α → State G → Prop) [∀ a s, Decidable (P a s)] (p : Prog (Move G) Move.Reply α) :
    worth Task.plan (leftMode g) (paid g fun a s => pure (decide (P a s))) p (GameState.init.2, false) ≤ (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + ENNReal.ofReal (samplerFactor G) *
      worth Task.plan (midMode g) (fun a s => if s.2 = false ∧ ¬ s.1.Split ∧ P a s.1 then 1 else 0) p (GameState.init.2, false) := by
  let pay (a : α) (s : State G × Bool) : ℝ≥0∞ := if s.2 = false ∧ ¬ s.1.Split ∧ P a s.1 then 1 else 0
  have cut := val_split (step Task.plan (leftMode g)) (fun a z => paid g (fun a s => pure (decide (P a s))) a z.2) (fun a z => pay a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) p (.empty, (GameState.init.2, false))
  · refine cut.trans (add_le_add (handsSplit_holds G g (fun _ => (fun _ => ()) <$> p) hG) ?_)
    show worth Task.plan (leftMode g) pay p (GameState.init.2, false) ≤ _
    refine (wides_of keeps planned G α g _ p _ hG).trans ((mul_le_mul_right (Round.sums_of keeps planned passed G α g _ p _ hG) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
  · simp only [paid, payOn, pay, fixed_pure, PMF.pure_apply]
    by_cases h : z.2.2 = true <;> by_cases h' : z.2.1.Split <;> by_cases e : P o z.2.1 <;> simp [h, h', e]
theorem val_mid (A : Adversary G α) (last : α → World G × State G × Bool → X Bool) : val (step Task.plan (midMode g)) (fun a z => fixed g (last a z) true) (A ())
    (.empty, GameState.init.2, false) = fixed g (middleGame A last) true := by
  rw [middleGame, fixed_run g middleHost last (A ()) (World.empty, GameState.init.2, false)]
  congr 1
  funext x z
  exact (Live.fixed_midHost g x z).symm
variable {tag : ℕ → Dig → Dig → Prop} {m : Bytes} {n k j : ℕ}
/-- If each subset of j among k elements pays 1, the sum over all subsets of j is at least their number. -/
theorem one_le_share (jk : j ≤ k) {I} (hI : I ∈ powersetCard k (range n)) {f : Finset ℕ → ℝ≥0∞} (h : ∀ J ∈ powersetCard j I, f J = 1) :
    1 ≤ (k.choose j : ℝ≥0∞)⁻¹ * ∑ J ∈ powersetCard j (range n), f J := by
  have le : (k.choose j : ℝ≥0∞) ≤ ∑ J ∈ powersetCard j (range n), f J := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (powersetCard_mono (mem_powersetCard.1 hI).1))
    rw [sum_congr rfl h, sum_const, card_powersetCard, (mem_powersetCard.1 hI).2, nsmul_one]
  exact (ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos jk).ne') (ENNReal.natCast_ne_top _)).symm.trans_le (mul_le_mul_right le _)
theorem share_le (jk : j ≤ k) {x : ℝ≥0∞} {y : ℝ} (h : x ≤ .ofReal y) : (k.choose j : ℝ≥0∞)⁻¹ * x ≤ .ofReal (y / k.choose j) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.choose_pos jk), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right h _
abbrev under (tag : ℕ → Dig → Dig → Prop) (I : Finset ℕ) (rid s : Dig) : Prop := ∃ i ∈ I, tag i rid s
theorem at_table (rec : Records) (vis : ToVis) (pr : Presents) (fv : FromVis) (hG : G.Ok) (jk : j ≤ k) (last : α → GameState G → X Bool) (A : Adversary G α) (δ : ℝ≥0∞)
    (h : ∀ a z, fixed g (last a z) true ≠ 0 → ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, AllMiss g z (under tag J) m j) :
    fixed g ((gameOn last).play A) true ≤ ENNReal.ofReal (samplerFactor G) *
      ((k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (middleGame A (allFail (under tag I) δ m j)) true + fixed g (middleGame A (Live.astray δ)) true) +
      fixed g ((game inconsistent).play fun u => (fun _ => ()) <$> A u) true + ((G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ))) := by
  let P (y : α × Rec G) (s : State G) : Prop := ¬ s.BrokenAt g ∧ ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, Vis g y.2 s (under tag J) m j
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
  have three := (rec G α _ (strict G g) (MoulinMajority.Reached g) F (fun y z => paid g (fun y s => pure (decide (P y s))) y z.2) (A ()) _ Correct.strict_plain
    reached_steady Relation.ReflTransGen.refl).1 fun a L z hz tr => by
      simp only [F]
      split_ifs with e
      swap; · exact zero_le
      by_cases u : fixed g (last a (Correct.drop z)) true = 0
      · rw [u]; exact zero_le
      obtain ⟨I, hI, all⟩ := h a _ u
      have : P (a, L) z.2.1 := ⟨e.2, I, hI, fun J hJ => vis G g z L _ m j hG hz e.1 tr (all J hJ)⟩
      simp only [paid, e.1, Bool.false_eq_true, if_false, fixed_pure, decide_eq_true this, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
  have four := (strict_left (g := g) hG (fun y s => pure (decide (P y s))) (recorded (A ()) {}) (GameState.init.2, false)).trans (left_mid hG P _)
  have five := (rec G α _ (midMode g) Live.Reached (fun a z => (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (allFail (under tag I) δ m j a z) true + fixed g (Live.astray δ a z) true)
    (fun y z => if z.2.2 = false ∧ ¬ z.2.1.Split ∧ P y z.2.1 then 1 else 0) (A ()) (GameState.init.2, false) link_mid_plain
    Live.reached_steadyM Relation.ReflTransGen.refl).2 fun a L z hz tr => by
      obtain ⟨w, s, l⟩ := z
      split_ifs with e
      swap; · exact zero_le
      obtain ⟨rfl, split, whole, I, hI, v⟩ := e
      by_cases typ : Atypical (fun _ => Typical) w
      · refine le_add_left (le_of_eq ?_)
        unfold Live.astray
        rw [if_pos typ, fixed_pure, PMF.pure_apply, if_pos rfl]
      by_cases fit : ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Unfit δ (g (.a x.2.rho)) k
      · refine le_add_left (le_of_eq ?_)
        obtain ⟨x, hx, rest⟩ := fit
        unfold Live.astray
        rw [if_neg typ]
        unfold badKey
        rw [fixed_bind, Live.fixed_reports, PMF.pure_bind, fixed_pure, PMF.pure_apply,
          if_pos (decide_eq_true ⟨rfl, split, _, List.mem_map_of_mem hx, rest⟩).symm]
      refine le_add_right (one_le_share jk hI fun J hJ => ?_)
      obtain ⟨count, each⟩ := fv G g w s L _ m j δ hG hz (pr G g _ hG hz rfl) tr whole typ fit (v J hJ)
      show fixed g (allFail (under tag J) δ m j a (w, s, false)) true = 1
      rw [allFail, if_pos ⟨rfl, count⟩, Live.fixed_listFail g _ _ each, PMF.pure_apply, if_pos rfl]
  have six : val (step Task.plan (midMode g)) (fun a z => (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (allFail (under tag I) δ m j a z) true + fixed g (Live.astray δ a z) true) (A ())
      (.empty, GameState.init.2, false) = (k.choose j : ℝ≥0∞)⁻¹ * ∑ I ∈ powersetCard j (range n), fixed g (middleGame A (allFail (under tag I) δ m j)) true + fixed g (middleGame A (Live.astray δ)) true := by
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
theorem missBelow_of (rec : Records) (vis : ToVis) (tf : TaggedFail) (pr : Presents) (fv : FromVis) : MissBelow := by
  intro G α last A tag m n k j N R r ρ ε hG jk hρ hε fit moves starts opens h
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have a := lazy_le_many Ora.law _ _ _ _ _ _ _ _ fun g => at_table (g := g) rec vis pr fv hG jk last A (.ofReal ρ) (h g)
  have d := lazy_le Ora.law _ _ _ 1 0 (Live.astray_split (δ := .ofReal ρ) A)
  rw [one_mul, add_zero] at d
  have kc : lazy Ora.law ((game inconsistent).play fun u => (fun _ => ()) <$> A u) (fun _ => none) true ≤ .ofReal (checkError G + G.maxKeys / 2 ^ 146) :=
    (ofReal_chance _ _).symm.trans_le (ENNReal.ofReal_le_ofReal (keyConsistent G _ hG))
  have e : (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) ≤ .ofReal (checkError G) :=
    (ENNReal.ofReal_toReal (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])).symm.trans_le (ENNReal.ofReal_le_ofReal (terms_le G.maxRuns))
  have hx : 0 ≤ ρ + ((N : ℝ) + 1) / 2 ^ 368 := by positivity
  have sum : ∑ I ∈ powersetCard j (range n), lazy Ora.law (middleGame A (allFail (under tag I) (.ofReal ρ) m j)) (fun _ => none) true ≤
      .ofReal (n.choose j * (ρ + (N + 1) / 2 ^ 368) ^ j) := by
    refine (sum_le_card_nsmul _ _ _ fun I _ => tf G α A _ _ m j N hG (ENNReal.ofReal_pos.2 hρ).ne' moves).trans ?_
    rw [card_powersetCard, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx,
      ENNReal.ofReal_add hρ.le (by positivity)]
    gcongr
    exact Live.stale_le _
  have b : lazy Ora.law (middleGame A fun _ z => pure (decide (Atypical (fun _ => Typical) z.1))) (fun _ => none) true ≤ .ofReal (R / 2 ^ 82) := by
    refine (Live.rest_starts hG (δ := .ofReal (1 / 2 ^ 88)) (fun t ht => Live.restTailTask G t hG ht.1 _ (Live.card_others hG ht).le) A (r := R) ?_).trans ?_
    · convert starts using 2 with x; cases x <;> rfl
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have c : lazy Ora.law (middleGame A fun _ => badKey (Unfit (.ofReal ρ))) (fun _ => none) true ≤ .ofReal (r * (ε + 1 / 2 ^ 198 + N / 2 ^ 241)) := by
    refine (Live.records_opens hG (Live.unfit_rare fit) A moves (r := r) ?_).trans ?_
    · exact (show Live.opensKey = startsKey from funext fun x => by cases x <;> rfl) ▸ opens
    have mat : Chain.eMatrix ≤ 1 / 2 ^ 198 := by
      have : (1 : ℝ) / 2 ^ 4400 ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (add_le_add le_rfl this).trans (le_of_eq ?_)
      norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hε (by positivity), add_comm (ENNReal.ofReal ε), ← ENNReal.ofReal_natCast (1024 * _), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    push_cast
    exact le_of_eq (by ring)
  have h1 : 0 ≤ (n.choose j : ℝ) * (ρ + (N + 1) / 2 ^ 368) ^ j / k.choose j := by positivity
  have h2 : 0 ≤ (R : ℝ) / 2 ^ 82 := by positivity
  have h3 : 0 ≤ (r : ℝ) * (ε + 1 / 2 ^ 198 + N / 2 ^ 241) := by positivity
  have h4 : 0 ≤ checkError G + G.maxKeys / 2 ^ 146 := by positivity
  have h5 := mul_nonneg r0 (add_nonneg (add_nonneg h1 h2) h3)
  have all : missBound G n k j N R r ρ ε = samplerFactor G * (n.choose j * (ρ + (N + 1) / 2 ^ 368) ^ j / k.choose j + R / 2 ^ 82 + r * (ε + 1 / 2 ^ 198 + N / 2 ^ 241)) +
      (checkError G + G.maxKeys / 2 ^ 146) + checkError G := by unfold missBound blameError; ring
  rw [all, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h5 h4) f0), ofReal_chance, ENNReal.ofReal_add (add_nonneg h5 h4) f0, ENNReal.ofReal_add h5 h4,
    ENNReal.ofReal_mul r0, ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2, add_assoc (ENNReal.ofReal (n.choose j * _ / _))]
  exact a.trans (add_le_add (add_le_add (mul_le_mul_right (add_le_add (share_le jk sum) (d.trans (add_le_add b c))) _) kc) e)
end MoulinMajority.Sealed.Identify.Miss
