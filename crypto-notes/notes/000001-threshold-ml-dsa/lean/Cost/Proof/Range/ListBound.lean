import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.Top
import RangeKeys.Main
/-! # The bound with digests, at the solvers that the programs play -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open RangeKeys.Lists (liftFew sent toRank InSession Names askedFull le_liftFew near_few)
open RangeKeys.Hashed (toStart toFixed drawn Pads)
open RangeKeys.Hashed.Lazy (mean_lift NotNegative)
open scoped BigOperators
variable {G : Setting} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w n m u : ℕ}

theorem few_chance (hG : G.Fit E w) (hX : X.Fit) {A : Full.Adversary G X} {v : Rules} (hA : Full.Asks A n m) (hN : ∀ i, Names askedFull (A i) u)
    (hv : v.Bounds Full.Move.isHash A) {y : ℝ} (hy : ∑ j ∈ range u, ShortLived.chance G.signer (toRank E (Full.toBase E A) j) ≤ y) :
    Full.chance A InSession ≤ liftFew v 0 0 ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (Full.toBase E A))) +
      liftFew v (G.extra w n m) (v.collide 2 (G.extra w n m) (1 / 2 ^ 512) + v.factor 1 (G.extra w n m) (2 ^ 512)) y) := by
  have hB := Full.toBase_asks E hA
  have a := RangeKeys.Lists.session_split (Full.toBase E A) hB.2
  have b := core_near_few reshares seals RangeKeys.reads guards guesses RangeKeys.counts G E w hG _ n m _ hB (Full.toBase_bounds (E := E) hA hv)
  have r := (RangeKeys.Lists.ranks G E w hG _ u (RangeKeys.Lists.names_toBase E hN)).trans hy
  have real := le_liftFew (v := v.under (max · 1) 0) (x := y) (y := (v.under (max · 1) 0).collide 2 (G.extra w n m) (1 / 2 ^ 512) + (v.under (max · 1) 0).factor 1 (G.extra w n m) (2 ^ 512))
    ENNReal.toReal_nonneg (b.trans (add_le_add (Real.sqrt_le_sqrt (by rw [← add_assoc]; gcongr)) le_rfl))
  refine le_liftFew ENNReal.toReal_nonneg ((near_few (Ev := InSession) hG hX hA hv.1).trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  simp only [RangeKeys.Lists.twiceLift, liftFew, Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl] at a real ⊢
  exact add_le_add (a.trans (add_le_add le_rfl real)) le_rfl
section
variable {S : ShortLived.Signer} {T : Type} {l : PMF T} {A : ShortLived.Adversary S} {A' : T → ShortLived.Adversary S} (h : ∀ a, (A a).Same (sample l >>= fun t => A' t a))
include h
theorem key_draw (W : ShortLived.Widths) (a b) : (Short.keyProg W A a b).Same (sample l >>= fun t => Short.keyProg W (A' t) a b) := by
  refine .trans (.right _ fun x => .trans (.right _ fun y => ?_) (Prog.Same.sample_comm l _ _).symm) (Prog.Same.sample_comm l _ _).symm
  exact (((h a).serve _ _).left _).trans (.of_eq rfl)
theorem sis_draw (f) (a b) : (Short.sisOn f A a b).Same (sample l >>= fun t => Short.sisOn f (A' t) a b) := by
  refine .trans (.right _ fun x => .trans (.right _ fun y => ?_) (Prog.Same.sample_comm l _ _).symm) (Prog.Same.sample_comm l _ _).symm
  exact (((h a).serve _ _).left _).trans (.of_eq rfl)
end
theorem bounded_at {B : Book G} (c : Cut G) (hB : B.Fit E w) (hX : X.Fit) {W : ShortLived.Widths} {μ : ℝ} (fit : G.signer.Fit W (1 / 2 ^ 77) μ)
    (rg : Short.Ranges W G.signer.B G.signer.cap) (hL : G.L ≤ 4640) (A : Hashed.Adversary B X) (v : Rules) (hA : Hashed.Asks A n m) (hv : v.Bounds Hashed.Move.isHash A)
    (hp : NotNegative v) : let G' := RangeKeys.Lists.bare (RangeKeys.Lists.bare G)
    let v' := (v.under (max · 1) (B.added w n)).under id ((Hashed.pool B fun _ => ∅).added 0 (n + 2)); let k := G'.extra 0 (sent G (n + 2)) m
    Hashed.chance A ≤ Hashed.forged A + Hashed.price c v n + liftFew v' 0 0 ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (Hashed.Lazy.start c E A))) +
      liftFew v' k (v'.collide 2 k (1 / 2 ^ 512) + v'.factor 1 k (2 ^ 512)) (∑ j ∈ range B.most, (v'.set 2 (4 * G.L + 8 * m + 4 + k) G.L (G.L * μ) + 1.004 *
        (World.rom.mlwe65 (Short.keyProg W (toRank (G := G') E (Hashed.Lazy.start c E A) j)) +
          World.rom.stmsis65 (Short.sisOn (Short.hintLaw W) (toRank (G := G') E (Hashed.Lazy.start c E A) j)) + 1 / 2 ^ 199)))) := by
  intro G' v' k
  obtain ⟨a, b⟩ := RangeKeys.Main.hashedReduces G B X c E w hB A n m v hA hv
  let y (F : Pads c) : ℝ := ∑ j ∈ range B.most, (v'.set 2 (4 * G.L + 8 * m + 4 + k) G.L (G.L * μ) + 1.004 *
    (World.rom.mlwe65 (Short.keyProg W (toRank (G := G') E (toStart c F E A) j)) + World.rom.stmsis65 (Short.sisOn (Short.hintLaw W) (toRank (G := G') E (toStart c F E A) j)) + 1 / 2 ^ 199))
  have one (F) : 0 ≤ y F ∧ Full.chance (toFixed c F E A) InSession ≤ liftFew v' 0 0 ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E A))) +
      liftFew v' k (v'.collide 2 k (1 / 2 ^ 512) + v'.factor 1 k (2 ^ 512)) (y F)) := by
    obtain ⟨f, as, u⟩ := b F
    obtain ⟨p, r⟩ := RangeKeys.Lists.counts (RangeKeys.Lists.bare G) _ (bareDealing X) E 0 f _ _ m _ as u
    have hG := RangeKeys.Lists.bare_fit f.base
    have s : ∑ j ∈ range B.most, ShortLived.chance G'.signer (toRank (G := G') E (toStart c F E A) j) ≤ y F := sum_le_sum fun j _ => by
      have rc := RangeKeys.Lists.rankCounts G' E 0 hG _ _ m _ (Full.toBase_asks (G := G') E p) (Full.toBase_bounds (G := G') (E := E) p r) j
      refine (Short.bound Short.hintsNear Short.keyNear fit rg _ m _ rc.2 rc.1 (Nilas.factor_le hL)).trans (le_of_eq (congrArg (· + _) ?_))
      simp only [Rules.under, v', one_mul, mul_zero, add_zero]; rfl
    exact ⟨(sum_nonneg fun _ _ => ENNReal.toReal_nonneg).trans s, few_chance (G := G') hG hX p (RangeKeys.Lists.opens (RangeKeys.Lists.bare G) _ _ E _) r s⟩
  refine a.trans (add_le_add le_rfl ((expect_le_expect fun F _ => (one F).2).trans ?_))
  have hp' : NotNegative v' := fun _ _ => hp _ _
  have same (j : ℕ) (i) : (toRank (G := G') E (Hashed.Lazy.start c E A) j i).Same (sample (unif (Pads c)) >>= fun F => toRank (G := G') E (toStart c F E A) j i) :=
    (Prog.Same.of_eq (congrFun (RangeKeys.Lists.toRank_eq (G := G') E _ j) i)).trans ((RangeKeys.Hashed.Lazy.run_draw (RangeKeys.Lists.rankLayer (G := G') E j) _
      (RangeKeys.Hashed.Lazy.start_same c hB A) i).trans (.of_eq (congrArg (Prog.draw _) (funext fun F => (congrFun (RangeKeys.Lists.toRank_eq (G := G') E _ j) i).symm))))
  have e : 𝔼 F, y F = ∑ j ∈ range B.most, (v'.set 2 (4 * G.L + 8 * m + 4 + k) G.L (G.L * μ) + 1.004 *
      (World.rom.mlwe65 (Short.keyProg W (toRank (G := G') E (Hashed.Lazy.start c E A) j)) +
        World.rom.stmsis65 (Short.sisOn (Short.hintLaw W) (toRank (G := G') E (Hashed.Lazy.start c E A) j)) + 1 / 2 ^ 199)) := by
    simp only [y, expect_sum_comm, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← Hashed.mlwe_drawn, ← Hashed.stmsis_drawn]
    exact sum_congr rfl fun j _ => congrArg (_ + 1.004 * ·) (congrArg (· + _) (congrArg₂ (· + ·)
      (RangeKeys.Hashed.Lazy.mlwe_congr _ fun a b => (key_draw (same j) W a b).symm) (RangeKeys.Hashed.Lazy.stmsis_congr fun a b => (sis_draw (same j) _ a b).symm)))
  rw [← e]
  clear_value v' y
  refine (mean_lift v' 0 0 _ (fun F => ?_) (hp' _ _).1).trans (RangeKeys.Hashed.Lazy.lift_mono v' 0 0 ?_ (hp' _ _).1)
  · refine add_nonneg (add_nonneg (add_nonneg ?_ (sq_nonneg _)) le_rfl) (hp' _ _).2.1
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  rw [expect_add_distrib, Hashed.msisTerm_eq, RangeKeys.Hashed.Lazy.msis_eq c hB hA]
  exact add_le_add le_rfl (mean_lift v' _ _ _ (fun F => add_nonneg (add_nonneg (one F).1 (add_nonneg (hp' _ _).2.2.1 (hp' _ _).2.2.2)) (hp' _ _).2.1) (hp' _ _).1)
theorem sized (P : Pool) [h : Sound P] : Hashed.Plain.Sized P.toForm.G (2 * P.L + 4) :=
  ⟨⟨h.out.1.2.1, h.out.1.2.2.1⟩, fun _ _ => trivial, fun k m => (Prog.Calls.sign (k := 1) (fun x => Prog.Calls.call_one x) 55 P.L k.1 k.2 m).mono (by omega),
    fun _ m σ => (Prog.Calls.accepts (k := 1) (fun x => Prog.Calls.call_one x) 55 _ m σ).mono (by omega)⟩
theorem bounded (P : Pool) [h : Sound P] : Bounded P := fun A n m v hA hv hp =>
  bounded_at P.cut (Hashed.Plain.fit (sized P) ..) (Sampler.fits P.G P.r ⟨h.out.1.1, rfl, rfl, rfl, rfl, rfl, h.out.1.2.2.2.2.1⟩ P.k)
    (ShortLived.rowsFit P.r h.out.1.1 P.n).1 (one_ranges (F := P.form)) (small (F := P.form)).2.2.2.2.1 A v hA hv hp
end Cost.Range.Lists
