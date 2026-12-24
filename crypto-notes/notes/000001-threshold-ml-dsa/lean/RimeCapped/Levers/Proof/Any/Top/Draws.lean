import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Levers.Proof.Any.Top.Exact
import RimeCapped.Levers.Proof.Top.Draws
import RimeCapped.Proof.Any.Top.Draws
/-! # Any signer set: the guards on the matrix, the table and the rests, and the step to exact draws -/
noncomputable section
namespace RimeCapped.Levers.Any.Outer
open Classical Finset Function Real Common Levers.Row Levers.Outer
open RimeCapped.Outer hiding few_bad
open RimeCapped.Any.Outer (renyi_indep one_le_moment)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {D : Draws G}

theorem card_holders (hG : Fit G κ ℓ) : #G.C.1ᶜ = holders G := by
  obtain ⟨h1, h2, -⟩ := hG.sizes
  rw [card_compl, Fintype.card_fin, G.C.2, holders]; omega
/-- The groups of holders are nonempty sets of holders. -/
theorem card_inner (hG : Fit G κ ℓ) : #(inner G) + 1 ≤ 2 ^ holders G := by
  have : #(inner G) ≤ #(G.C.1ᶜ.powerset.erase ∅) := card_le_card_of_injOn (·.1) (fun X hX => by
    have h := (hG.sizes.2.2 _ X.2).1
    refine mem_coe.2 (mem_erase.2 ⟨fun e => by simp [show X.1 = ∅ from e] at h, mem_powerset.2 fun i hi => mem_compl.2 fun hc => ?_⟩)
    exact disjoint_left.1 (mem_filter.1 (mem_coe.1 hX)).2 hc hi) Subtype.val_injective.injOn
  rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_holders hG] at this
  have := Nat.one_le_two_pow (n := holders G)
  omega
/-- The hidden piece and the noises of groups of holders become exact. -/
theorem key_renyi (hG : Fit G κ ℓ) (hD : D.Near κ) :
    renyi (2 ^ 14) D.key D.mixed ≤ .ofReal (exp ((2 ^ 14 - 1) * κ.piece)) ^ 2 ^ holders G := by
  have h1 : (1 : ℝ) < 2 ^ 14 := by norm_num
  set k := ENNReal.ofReal (exp ((2 ^ 14 - 1) * κ.piece))
  have hp : ∏ U : PieceSet G, renyi (2 ^ 14) (sure D.piece) (if U = G.C then exactPiece G else sure D.piece) ≤ k := by
    refine (prod_le_prod' (g := fun U => if U = G.C then k else 1) fun U _ => ?_).trans_eq (by simp)
    split_ifs
    exacts [hD.piece.1.2, (renyi_self h1 _).le]
  have hn : ∏ X : Group G, renyi (2 ^ 14) (sure (D.noise #X.1)) (if Disjoint G.C.1 X.1 then exactNoise G #X.1 else sure (D.noise #X.1)) ≤
      k ^ #(inner G) := by
    refine (prod_le_prod' (g := fun X => if Disjoint G.C.1 X.1 then k else 1) fun X _ => ?_).trans_eq (by simp [prod_ite, inner])
    split_ifs
    exacts [(hD.piece.2 _ X.2).2, (renyi_self h1 _).le]
  refine (renyi_bind_le_mul h1 _ _ fun x _ => (renyi_bind_left h1 ..).trans ((renyi_indep h1 ..).trans hn)).trans ?_
  refine (mul_le_mul_left ((renyi_indep h1 ..).trans hp) _).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (one_le_moment hD.piece.1.1) (card_inner hG)

variable (κ ℓ D) (K : PMF (Key G)) (Λ : Laws G.ρ) (w : Win) (B : Core.Caller G)
/-- The chance of the core on a given matrix and table, on keys with good rests. -/
def onTable (a : Rho × Mat) (T : Bytes → Option Out) : ℝ≥0∞ :=
  mean K fun k => mean D.checks fun s => ind (GoodRests κ ℓ k) * law (Core.run Λ w a k (B (a, k.shown, s))) T True
theorem chance_eq : Core.chance D w B = (mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => mean D.key fun k =>
    mean D.checks fun s => ind (k.Passes s) * law (Core.run D.laws w a k (B (a, k.shown, s))) (preload g) True).toReal := by
  unfold Core.chance Pr
  rw [law_draw_true]
  refine congrArg _ (congrArg _ (funext fun a => (law_preload _).trans (congrArg _ (funext fun g => ?_))))
  simp only [law_draw_true, law_and]
/-- The chance with exact draws, on good matrices, even tables and good rests. -/
def guarded : ℝ≥0∞ := mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g =>
  ind (Good G.ρ κ a.2 ∧ Even G.ρ g) * onTable κ ℓ D D.mixed D.exact w B a (preload g)
variable {κ ℓ D}

theorem onTable_exact (hG : Fit G κ ℓ) (hD : D.Near κ) {a : Rho × Mat} (ha : Good G.ρ κ a.2) (T) :
    onTable κ ℓ D D.key D.laws w B a T ≤
      .ofReal (exp (drawLoss κ G)) * onTable κ ℓ D D.mixed D.exact w B a T ^ (1 - 1 / 2 ^ 14 : ℝ) := by
  have h1 : (1 : ℝ) < 2 ^ 14 := by norm_num
  let L (K : PMF (Key G)) (Λ : Laws G.ρ) : PMF Prop := K.bind fun k => D.checks.bind fun s =>
    (lawWith (ro fun _ => unif Out) (Core.run Λ w a k (B (a, k.shown, s))) T).map fun r => GoodRests κ ℓ k ∧ r.1
  have e (K) (Λ : Laws G.ρ) : onTable κ ℓ D K Λ w B a T = mean (L K Λ) ind := by
    simp only [onTable, L, mean_bind, mean_map, law_true, ind_and, mean_mul]
  obtain ⟨y, hy⟩ := (D.laws.nonce a.2).support_nonempty
  obtain ⟨I⟩ := places_nonempty hG.row.1.sizes.2.2.1
  have p0 := hD.piece.1.1; have n0 := (hD.nonce _ ha).1; have f0 := (hD.finer _ ha y hy I).1
  have rank : renyi (2 ^ 14) D.laws.rank D.exact.rank ≤ .ofReal (exp ((2 ^ 14 - 1) * (1 / 2 ^ 500))) :=
    ((residue_le (((PNat.coe_le_coe ..).2 hG.row.1.pick.1).trans hG.row.1.pick.2.1)).renyi_le h1).trans_eq
      (by rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm])
  have hR : renyi (2 ^ 14) (L D.key D.laws) (L D.mixed D.exact) ≤ .ofReal (exp ((2 ^ 14 - 1) * drawLoss κ G)) := by
    refine (renyi_bind_le_mul h1 _ _ fun k _ => renyi_bind_right h1 _ fun s _ => (renyi_map h1 ..).trans
      (run_renyi k h1 (one_le_moment n0) (one_le_moment f0) (one_le_moment (by positivity)) (hD.nonce _ ha).2
        (fun y hy I => (hD.finer _ ha y hy I).2) rank rfl w _ T)).trans ?_
    refine (mul_le_mul_left (key_renyi hG hD) _).trans (le_of_eq ?_)
    rw [card_holders hG, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, drawLoss]
    congr 2; push_cast; ring
  rw [e, e, one_div]
  refine (mean_le_renyi h1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) ind_le_one).trans (mul_le_mul_left ?_ _)
  refine (ENNReal.rpow_le_rpow hR (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  have : 0 ≤ drawLoss κ G := by unfold drawLoss; positivity
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))

/-- Games 4 and 6 of proofs/rime-capped-any.md. -/
theorem chance_le_guarded (hK : RestCheck) (hG : Fit G κ ℓ) (hD : D.Near κ) :
    (mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => mean D.key fun k => mean D.checks fun s =>
      ind (k.Passes s) * law (Core.run D.laws w a k (B (a, k.shown, s))) (preload g) True) ≤
    .ofReal κ.δ + .ofReal (1 / 2 ^ 249) + .ofReal (goodTerm κ G) +
      .ofReal (exp (drawLoss κ G)) * guarded κ ℓ D w B ^ (1 - 1 / 2 ^ 14 : ℝ) := by
  have h0 : (0 : ℝ) < 1 - 1 / 2 ^ 14 := by norm_num
  have h1 : (1 - 1 / 2 ^ 14 : ℝ) ≤ 1 := by norm_num
  have one (a g) : (mean D.key fun k => mean D.checks fun s =>
      ind (k.Passes s) * law (Core.run D.laws w a k (B (a, k.shown, s))) (preload g) True) ≤ 1 :=
    mean_le_one _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (law_le_one ..)
  calc _ ≤ mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => ind (¬ Good G.ρ κ a.2) + ind (¬ Even G.ρ g) +
        .ofReal (goodTerm κ G) + .ofReal (exp (drawLoss κ G)) *
          (ind (Good G.ρ κ a.2 ∧ Even G.ρ g) * onTable κ ℓ D D.mixed D.exact w B a (preload g)) ^ (1 - 1 / 2 ^ 14 : ℝ) := by
        refine mean_mono _ fun a _ => mean_mono _ fun g _ => ?_
        by_cases ha : Good G.ρ κ a.2
        swap; · rw [ind_pos ha]; exact (one a g).trans (le_self_add.trans (le_self_add.trans le_self_add))
        by_cases hg : Even G.ρ g
        swap; · rw [ind_pos hg]; exact (one a g).trans (le_add_self.trans (le_self_add.trans le_self_add))
        rw [ind_pos (And.intro ha hg), one_mul, add_assoc]
        refine le_trans (le_trans ?_ (add_le_add (hK G κ ℓ hG D hD) (onTable_exact w B hG hD ha _))) le_add_self
        rw [onTable, ← mean_add]
        refine mean_mono _ fun k _ => ?_
        rw [← mean_add]
        refine mean_mono _ fun s _ => ?_
        by_cases hs : k.Passes s
        swap; · rw [ind_neg hs, zero_mul]; exact zero_le
        by_cases hk : GoodRests κ ℓ k
        · rw [ind_pos hs, ind_pos hk]; exact le_add_self
        · rw [ind_pos (And.intro hs hk)]; exact (mul_le_one' (ind_le_one _) (law_le_one ..)).trans le_self_add
    _ ≤ _ := by
        simp only [mean_add, mean_mul, mean_const]
        exact add_le_add (add_le_add (add_le_add (few_bad hG.row.1) (few_uneven hG.row.1.pick.2.2.2.2)) le_rfl) (mul_le_mul_right
          (mean_le_rpow _ h0 h1 fun a _ => mean_le_rpow _ h0 h1 fun g _ => le_rfl) _)
end RimeCapped.Levers.Any.Outer
