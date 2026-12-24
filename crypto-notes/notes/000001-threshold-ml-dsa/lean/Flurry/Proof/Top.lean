import Flurry.Proof.Plan
import Common.OracleGames.Proof.RulePass
import Common.Prog
import Common.Basic
import Common.Tools.Mean
import Common.MLDSA
import Common.Oracle
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Statement.Base
import Common.OracleGames.Proof.Chains
import Common.Dist
import Common.OracleGames.Statement.Rules
/-! # The bound with ideal set-up, from the steps of the plan

`front` goes from the game to the guards, `chain` goes on to the simulator with real keys, and `tail` guesses the key. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}
namespace Top

theorem chance_le_one' {p : Prog (Bytes ⊕ Own G) (Plain G) Prop} : chance p ≤ 1 := PMF.coe_le_one _ _
theorem chance_ne_top' {p : Prog (Bytes ⊕ Own G) (Plain G) Prop} : chance p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top chance_le_one'
theorem toReal_le {a b : ℝ≥0∞} (h : a ≤ b) (hb : b ≠ ⊤) : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb h
variable (𝒜 : Attacker G) {qS qD v : ℕ} {b : Losses}

/-- From the real game to the guards, for any event. -/
theorem front (hX : Split) (hO : Collides) (hH : Pairs) (hR : Rebases) (hT : Tags) (hG : Guards) (E : Event G)
    (hs : Sends 𝒜 qS qD v) (hb : Resists (Frame.mark Call.isHash) (framedBy 𝒜) (mine G qS) G.N qD v b) {rest x : ℝ}
    (r0 : 0 ≤ rest) (x0 : 0 ≤ x) (h : Near (safe (based · True) E 𝒜).toReal rest x 0) :
    odds 𝒜 E ≤ guarded G qS qD b rest x := by
  have g1 := toReal_le (hG G E 𝒜) chance_ne_top'
  have g2 := hT G (newly E) 𝒜 qS qD v hs
  have g3 := toReal_le (hR G (newly E) 𝒜) chance_ne_top'
  have x1 := hX G E 𝒜 qS qD v hs
  have x2 := hO G 𝒜 qS qD v _ hs hb.1
  have n0 := hH G (newly E) 𝒜 qS qD v b.pairX b.pairE hs hb.2.1
  unfold guarded
  have tq : (0 : ℝ) ≤ G.N * qS / 2 ^ 256 := by positivity
  generalize (G.N * qS / 2 ^ 256 : ℝ) = u at *
  generalize (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256 : ℝ) = w at *
  have n1 : Near (mid hiddenKeys (newly E) 𝒜).toReal (safe (based · True) E 𝒜).toReal 0 u := chains.1 _ _ _ (by linarith)
  have n2 := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg tq) b.pairE.coe_nonneg le_rfl n0 n1
  have n3 := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg r0 le_rfl) (add_nonneg b.pairE.coe_nonneg tq) x0 n2 h
  have sq := chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg n3
  rw [show rest + (b.pairE + u + 0) = rest + u + b.pairE by ring, ← add_assoc,
    show ∀ y : ℝ, y + (b.pairX + 0) + x = y + x + b.pairX from fun y => by ring] at sq
  linarith

/-- The cost of deferral, by either route. -/
theorem defer (hN : Pool.Deferral) (hS : Pool.Smoothed) (hW : Pool.Wide) (E : Event G) {eS : ℝ} (fit : G.Fit eS) :
    0 ≤ deferred E 𝒜 v ∧ Pool.chance (rowOf G) 0 (toPool E 𝒜) ≤
      Real.exp (v / 2 ^ 97) * (Pool.chance (rowOf G) v (toPool E 𝒜) + deferred E 𝒜 v) := by
  unfold deferred
  split_ifs with w
  · rw [div_eq_mul_one_div (v : ℝ) (2 ^ 220)]
    refine ⟨by positivity, hS (Slot G) (rowOf G) _ _ _ (by positivity) hW (by norm_num) (by norm_num) (fun i => ?_) _ v⟩
    obtain ⟨a, b⟩ := w i.2
    exact ⟨⟨by linarith, by nlinarith⟩, by linarith, by nlinarith⟩
  · exact ⟨sum_nonneg fun _ _ => abs_nonneg _, hN (Slot G) (rowOf G) (fun i => (fit.row i.2).2.2) (toPool E 𝒜) v⟩

/-- From the game to the simulator with real keys, for any event. -/
theorem chain (hX : Split) (hO : Collides) (hH : Pairs) (hR : Rebases) (hT : Tags) (hG : Guards) (hD : Dealing)
    (hM : Masking) (hS : Veils) (hU : Unread) (hW : Redraws) (hF : Factors) (hL : Laws) (hA : Stores) (hE : Sets)
    (hP : Pools) (hN : Pool.Deferral) (hT' : Pool.Smoothed) (hV : Pool.Wide) (E : Event G) {eS : ℝ} (fit : G.Fit eS) (hs : Sends 𝒜 qS qD v)
    (hb : Resists (Frame.mark Call.isHash) (framedBy 𝒜) (mine G qS) G.N qD v b) {after : ℝ}
    (ha : (alone trueKey (won E) 𝒜).toReal ≤ after) :
    odds 𝒜 E ≤ terms eS E 𝒜 qS qD v b after := by
  obtain ⟨-, -, hbS, hbF, hbE⟩ := id hb
  have few := fit.few.1
  have e0 := fit.small.1
  have pk := fit.small.2
  have h0 : 0 ≤ after := ENNReal.toReal_nonneg.trans ha
  obtain ⟨p1, -, p6⟩ := hP G E 𝒜 qS qD v few pk hs
  obtain ⟨W0, df⟩ := defer 𝒜 (v := v) hN hT' hV E fit
  have p2 := hE G eS fit E 𝒜 qS qD v _ hs hbE
  have p3 := toReal_le (hA G eS fit E 𝒜) chance_ne_top'
  have l := toReal_le (hL G eS fit E 𝒜 qS qD v hs)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) chance_ne_top')
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at l
  have n0 := hF G E 𝒜 qS qD v _ _ hs hbF
  have r1 := toReal_le (hW G E 𝒜 few pk) chance_ne_top'
  have r2 := hU G E 𝒜 qS qD v few pk hs
  have n3 := hS G E 𝒜 qS qD v b.seedX b.seedE few pk b.seedX.coe_nonneg b.seedE.coe_nonneg hs hbS
  have g1 := toReal_le ((hD G E 𝒜 fit.few pk).trans (hM G E 𝒜 few pk)) chance_ne_top'
  have mq : (0 : ℝ) ≤ mine G qS * qS / 2 ^ 384 := by positivity
  have qd : (0 : ℝ) ≤ qD ^ 2 / 2 ^ 385 := by positivity
  have c0 := (Real.exp_pos (v / 2 ^ 97)).le
  have k0 : 0 ≤ (1 + eS) ^ (G.U + v) := pow_nonneg (by linarith) _
  unfold terms
  generalize deferred E 𝒜 v = W at *
  generalize (mine G qS * qS / 2 ^ 384 : ℝ) = u at *
  generalize (qD ^ 2 / 2 ^ 385 : ℝ) = w at *
  generalize Real.exp (v / 2 ^ 97) = c at *
  generalize (1 + eS) ^ (G.U + v) = k at *
  have p0 : Pool.chance (rowOf G) 0 (toPool E 𝒜) ≤ c * (W + after) :=
    df.trans (mul_le_mul_of_nonneg_left (by linarith) c0)
  have p5 : (safe (sampled · true) E 𝒜).toReal ≤ k * (b.point + c * (W + after)) :=
    l.trans (mul_le_mul_of_nonneg_left (by linarith) k0)
  have L0 : 0 ≤ k * (b.point + c * (W + after)) := ENNReal.toReal_nonneg.trans p5
  generalize k * (b.point + c * (W + after)) = L at *
  have n1 := chains.2.2.1 _ _ _ _ _ _ _ (add_le_add p5 le_rfl) le_rfl n0
  have n2 : Near (safe (opened · False) E 𝒜).toReal (safe (sampled · false) E 𝒜).toReal 0 u :=
    chains.1 _ _ _ (by linarith)
  have n4 := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg mq)
    (add_nonneg qd b.seedE.coe_nonneg) le_rfl n3 n2
  have n5 := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg L0 b.factorE.coe_nonneg)
    (add_nonneg (add_nonneg qd b.seedE.coe_nonneg) mq) b.factorX.coe_nonneg n4 n1
  refine front 𝒜 hX hO hH hR hT hG E hs hb
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg qd mq) b.seedE.coe_nonneg) b.factorE.coe_nonneg) L0) (add_nonneg b.seedX.coe_nonneg b.factorX.coe_nonneg) ?_
  rw [add_zero] at n5
  exact (Real.sqrt_le_sqrt g1).trans (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl n5)

/-- The guess of the key, the leak machine and the planted target. -/
theorem tail (hG : Guesses) (hL : Leaks) (hB : Bridge) (hP : Plants) (E : Event G) (hE : ∀ f ok m, E f ok m → m.Backs f.r)
    {eS a1 a2 : ℝ} (fit : G.Fit eS) (keeps : G.Keeps a1 a2) (hs : Sends 𝒜 qS qD v) {last : ℕ → ℝ}
    (hl : ∀ τ, (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) (wonAt E τ) 𝒜).toReal ≤ last τ + G.U ^ 2 / 2 ^ 1000) :
    (alone trueKey (won E) 𝒜).toReal ≤ keyTerms a1 a2 E 𝒜 v last := by
  refine (toReal_le (hG G E 𝒜 fit.few.1 fit.small.2 hE) (ENNReal.sum_ne_top.2 fun _ _ => chance_ne_top')).trans ?_
  rw [ENNReal.toReal_sum (f := fun τ => alone trueKey (wonAt E τ) 𝒜) fun _ _ => chance_ne_top']
  refine sum_le_sum fun τ _ => ?_
  obtain ⟨l1, l2, l3⟩ := hL G eS a1 a2 fit keeps E 𝒜 qS qD v τ hs
  have b := hB _ keeps.1 _ v l2
  rw [hP G E 𝒜 τ] at l3
  refine l1.trans (b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (l3.trans (hl τ))
    (Real.exp_pos _).le)) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le))

/-- The rules give the losses. -/
theorem resists {φ : Type} {r : Rules} {𝒜 : Player G φ} (h : Obeys r 𝒜) (m n qD v : ℕ) :
    Resists (Frame.mark Call.isHash) (framedBy 𝒜) m n qD v (.of r m n qD v) := by
  have le (x : ℝ) : x ≤ x.toNNReal := Real.le_coe_toNNReal x
  exact ⟨((h.1 1 m).1 _ (by positivity)).2.2.1.mono le_rfl le_rfl le_rfl (le _),
    ((h.1 1 m).1 _ (by positivity)).1.mono le_rfl le_rfl le_rfl (le _) (le _),
    ((h.1 1 m).1 _ (by positivity)).1.mono le_rfl le_rfl le_rfl (le _) (le _),
    ((h.1 1 m).2 _ (by positivity)).mono le_rfl le_rfl le_rfl le_rfl (le _),
    (h.2 2 m v _ (by positivity)).mono le_rfl le_rfl le_rfl le_rfl (le _)⟩

/-- All steps of the plan. -/
structure Steps : Prop where
  (split : Split) (collides : Collides) (pairs : Pairs) (rebases : Rebases) (tags : Tags) (guards : Guards)
  (dealing : Dealing) (masking : Masking) (veils : Veils) (unread : Unread) (redraws : Redraws) (factors : Factors)
  (laws : Laws) (stores : Stores) (sets : Sets) (pools : Pools) (deferral : Pool.Deferral)
  (smoothed : Pool.Smoothed) (wide : Pool.Wide) (guesses : Guesses)
  (leaks : Leaks) (bridge : Bridge) (plants : Plants)
/-- The whole chain for an event that names a vouched key, given a bound on the last game. -/
theorem Steps.all (s : Steps) (E : Event G) (hE : ∀ f ok m, E f ok m → m.Backs f.r) {eS a1 a2 : ℝ} (fit : G.Fit eS)
    (keeps : G.Keeps a1 a2) (hs : Sends 𝒜 qS qD v)
    (hb : Resists (Frame.mark Call.isHash) (framedBy 𝒜) (mine G qS) G.N qD v b) {last : ℕ → ℝ}
    (hl : ∀ τ, (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) (wonAt E τ) 𝒜).toReal ≤ last τ + G.U ^ 2 / 2 ^ 1000) :
    odds 𝒜 E ≤ terms eS E 𝒜 qS qD v b (keyTerms a1 a2 E 𝒜 v last) :=
  chain 𝒜 s.split s.collides s.pairs s.rebases s.tags s.guards s.dealing s.masking s.veils s.unread s.redraws s.factors
    s.laws s.stores s.sets s.pools s.deferral s.smoothed s.wide E fit hs hb
    (tail 𝒜 s.guesses s.leaks s.bridge s.plants E hE fit keeps hs hl)
theorem idealBound_of (s : Steps) (hN : Ends) : IdealBound := fun G _ _ _ fit keeps 𝒜 _ _ _ _ hs hr =>
  s.all 𝒜 Forged (fun _ _ _ h => h.2.1) fit keeps hs (resists hr ..) fun τ => hN G 𝒜 τ fit.few.1 fit.small.2 fit.spread
end Top
end Flurry
