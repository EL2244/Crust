import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Tangles
import MoulinHelped.Proof.LinkJoin
import Common.Hops.Proof.ToolsHold
import Adaptive.Tables.Main
/-! # The step for ML-KEM from its parts -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair WireFair SafeFair)
open MoulinHelped.Linking.Join (near_trans near_of_le)
open Common.Hop (tools)
variable {G : Setup} {α : Type}

theorem card_coins : (Fintype.card MoulinMajority.Coins : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem places_nonneg (k : Kit G) : 0 ≤ places k := by unfold places; positivity
theorem equalKeys_nonneg (k : Kit G) : 0 ≤ equalKeys k := by
  unfold equalKeys places
  rw [← Nat.cast_mul]
  generalize #k.pairs * k.r = m
  rcases m with _ | m
  · simp
  · push_cast; rw [add_sub_cancel_right]; positivity
theorem upper_run (k : Kit G) (last : α → Stand G → Box.X Bool) (A : ByteAdversary G α) :
    (upper k last).run A = (safe k false).run ((above k last).run A) := tools.composes ..
theorem near_mono {a b x e a' b' x' e' : ℝ} (h : Near a b x e) (ha : a' ≤ a) (hb : b + e ≤ b' + e') (hx : x ≤ x') : Near a' b' x' e' :=
  ((Real.sqrt_le_sqrt ha).trans h).trans (add_le_add (Real.sqrt_le_sqrt hb) hx)
theorem ringedQ_of (lifted : Lifted) (boxed : Boxed) (real : RealBox) (unusedNear : Unused) (tangles : Tangles) (looseRing : LooseRing)
    (early : Early) (wireFair : WireFair) (safeFair : SafeFair) : RingedQ := by
  intro G k α last A w c s q d h M ⟨ok, caps, spread, holds, small⟩
  obtain ⟨meets, tabled, theirs, law⟩ := lifted G k α last A q d h M ok caps
  obtain ⟨pmeets, e1, e2⟩ := boxed G k α _ _ (side (upper k last)) q d _ meets
  obtain ⟨tw, cl, fl, few⟩ := tangles G k c s spread
  obtain ⟨⟨s0, B0, B0'⟩, w1, w2, w3, w4, w5⟩ := holds
  have len := ok.2.2.2
  have fair : ∀ pk, RingFair [] ((upper k last).run A.shadow pk) := by
    rw [upper_run]; exact (safeFair G k _).1 len (wireFair G k α last _ ok)
  have both := _root_.Adaptive.Tables.cellsNamed.2.2 _ _ _ _ (box k) _ _ _ q d _ pmeets tabled (pairCells k) 2 w.s w.J w.B w.B' (· = true) s0 few w1 w2 w3 w4 w5
  simp only [card_spot, card_coins, Nat.cast_one, mul_one, Nat.cast_ofNat] at both
  have b1 := (both small).1
  rw [e1, e2, law, fl] at b1
  have u := unusedNear G k c s α _ _ _ q d _ spread meets tabled
  rw [law (tableBox k true)] at u
  have r := real G k _ len fair
  have l := looseRing G k _ len fair
  have e := early G k c s _ _ spread fair len theirs
  obtain ⟨c0, s0'⟩ := spread.nonneg
  have m0 := places_nonneg k
  have t0 : 0 ≤ unused k c q (h + calls M) := sq_nonneg _
  intro B n
  have z1 := Hop.chance_nonneg (tableBox k true) B
  have z2 := Hop.chance_nonneg (ring k true) B
  have κ0 := equalKeys_nonneg k
  have r0 : 0 ≤ w.rate k q d n := div_nonneg (by positivity) (sub_nonneg.2 small.le)
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have tw0 : 0 ≤ (box k).twins := ENNReal.toReal_nonneg
  have j := near_trans (e := w.B + equalKeys k + n * w.rate k q d n + places k * k.K.fail + (box k).twins) b1 u
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg B0 κ0) (mul_nonneg (Nat.cast_nonneg _) r0)) (mul_nonneg m0 f0)) tw0) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (add_nonneg z1 t0)
  refine near_mono j r ?_ le_rfl
  have n0 : (calls M : ℝ) ≤ n := by simp only [n]; push_cast; linarith [(h.cast_nonneg : (0 : ℝ) ≤ h)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n0 m0) c0
  unfold Walk.rest
  simp only [B, n] at *
  nlinarith
end MoulinHelped.Adaptive.OnBytes.Superposed
