import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Signer.U.TopJoin
import Moulin.Proof.Signer.U.TopNum
import MoulinUnaided.Proof.Signer.G.TopNum
import MoulinUnaided.Proof.Whole.Flat.SureNum
import MoulinUnaided.Whole.Strong
open Shared.GamesMoulin Moulin.Proof MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open Common.Gains (quantum)
open _root_.Common (Gains)
open MoulinUnaided.Whole.Parts.Wide (small_terms)
open MoulinUnaided.Whole.Setting (own_le)
open Moulin.Proof.Chain
open MoulinUnaided.Whole.StrongWin.Flat (onPlea)
set_option exponentiation.threshold 6000
variable {n d h M : ℕ} {c : ℕ → ℕ → ℝ → ℝ} {G : Box.Setup} {k : Kit G}
attribute [local irreducible] Layer.run Game.chance
theorem signing_le (hn : n + d + h ≤ 2 ^ 258) (hM : M ≤ 2 ^ 76)
    (hw : own k M ≤ 2 ^ 90) (hh : G.Rh ≤ 2 ^ 22) (hb : G.B ≤ 2 ^ 64)
    (ho : G.N ≤ 2 ^ 64) {B : Firm.Caller} {Y : ℝ} (hY : ∀ r < G.R, Firm.solved G.caps r B ≤ Y) :
    let y := Firm.bound G.caps law21 4096 ((inner (mixed n d h c) M k).under id (131 * 1024 * (360 * M + 2270)))
      (131 * 32 * (360 * M + 2270)) B
    0 ≤ y ∧ y ≤ Firm.Wide.forging G Y := by
  have hb' : G.caps.blocks ≤ 2 ^ 67 := show 8 * G.B ≤ 2 ^ 67 by omega
  have ho' : G.caps.opens ≤ 2 ^ 64 := ho
  have hh' : G.caps.resharings ≤ 2 ^ 22 := hh
  refine ⟨sum_nonneg fun _ _ => add_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (psibar_nonneg _) _)
    (rpow_nonneg (Firm.core_nonneg' ..) _)), ?_⟩
  refine (sum_le_card_nsmul _ _ _ fun r hr => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
  have y := hY r (mem_range.1 hr)
  simp only [Firm.solved] at y
  generalize (Firm.toCore G.caps).run ((Firm.toOne G.caps r).run B) = D at y ⊢
  have a : 0 ≤ mlwe ((Firm.toKey G.caps).run D) := abs_nonneg _
  have b : 0 ≤ Shared.Gauss.selfTarget ((Firm.toSis G.caps).run D) := ENNReal.toReal_nonneg
  have e : 0 ≤ Strong.msis ((Firm.toShort G.caps).run D) := ENNReal.toReal_nonneg
  have l := Firm.looped_small _ ho'
  have l0 := pow_nonneg Firm.looped_pos.le G.caps.opens
  have m : 500 / 131 * (mlwe ((Firm.toKey G.caps).run D) + Firm.looped ^ G.caps.opens *
      (Shared.Gauss.selfTarget ((Firm.toSis G.caps).run D) + 1 / 2 ^ 256)) + Strong.msis ((Firm.toShort G.caps).run D) ≤
      Y + 1 / 2 ^ 254 := by
    have := mul_le_mul_of_nonneg_right l (add_nonneg b (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 256))
    have t : 500 / 131 * ((1 + 1 / 2 ^ 24) * (1 / 2 ^ 256)) ≤ (1 / 2 ^ 254 : ℝ) := by norm_num
    generalize (1 / 2 ^ 256 : ℝ) = u at *; generalize (1 / 2 ^ 254 : ℝ) = u' at *
    nlinarith
  have c := Firm.core_abs hb' ho' (n := 2 * n) (d := d) (h := 2 * h)
    (k := 34 * G.caps.opens + 68 * (131 * 32 * (360 * M + 2270)) + 278 + 1 * (131 * 1024 * (360 * M + 2270)) + 1 * (24 * M + 150) + 4096 * (12 * M + 74) +
      12288 * (2 * M + 12) + 2 * own k M) (by omega)
    (add_nonneg (mul_nonneg (by norm_num) (add_nonneg a (mul_nonneg l0 (add_nonneg b (by norm_num))))) e) m
  have up : 1.04 * (Y + 1 / 2 ^ 254 + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) ≤ 1.04 * (Y + 1 / 2 ^ 253) ^ (511 / 512 : ℝ) := by
    have Y0 : 0 ≤ Y := (add_nonneg (mul_nonneg (by norm_num) (add_nonneg a b)) e).trans y
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))
      (by norm_num)) (by norm_num)
  refine add_le_add eTable_le (mul_le_mul (moves_le hh') ?_ (rpow_nonneg (Firm.core_nonneg' ..) _) (by norm_num))
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
  refine rpow_le_rpow (Firm.core_nonneg' ..) (le_of_eq_of_le ?_ (c.trans (add_le_add up le_rfl))) (by norm_num)
  simp only [Firm.coreBound, inner, split, middle, front, Gains.under, quantum, id, mul_zero, add_zero, one_mul, max_self]
  push_cast; ring_nf
theorem again_eq : ((inner (mixed n d h c) M k).under id (2 * (360 * M + 2270))).collide 1 (1024 * (93600 * M + 590464)) (1 / 2 ^ 512) =
    c 2 (1024 * (93600 * M + 590464) + 2 * (360 * M + 2270) + (24 * M + 150) + 4096 * (12 * M + 74) + 12288 * (2 * M + 12) + 2 * own k M) (1 / 2 ^ 512) := by
  simp only [inner, split, middle, front, Gains.under, id, mul_zero, add_zero, one_mul, max_self]
theorem figure_of (bound : Bound) : Figure := fun G l k idle ok hk hi ⟨hR, hh, hb, ho, hc, hnb, hu, hk'⟩ => by
  obtain ⟨c0, c1⟩ := Solvers.Wide.checks_le hR hh hb ho
  obtain ⟨i0, i1, w0, w1⟩ := small_terms hc hR hh hb hnb
  have bd := bound G l k idle ok hk hi (ho.trans (by norm_num)) 4096 (by norm_num) (by norm_num)
  have each {b} (A : Player l k (StrongWin.verdict b)) {Y : Fin 128 → ℝ} {n d h M} (hn : n + d + h ≤ 2 ^ 258)
      (hM : M ≤ 2 ^ 76) (hY : ∀ x ∈ Lines.lines l, ∀ r < G.R, Firm.solved G.caps r (caller idle A x) ≤ Y x) (c) (x) (hx : x ∈ Lines.lines l) :
      let y := forging idle A (mixed n d h c) M 4096 x
      0 ≤ y ∧ y ≤ checks G + 2 * hides G + Firm.Wide.forging G (Y x) ∧ 0 ≤ Firm.Wide.forging G (Y x) := by
    obtain ⟨s0, s1⟩ := signing_le (c := c) hn hM (own_le (k := k) hu hk' hM) hh hb ho (hY x hx)
    unfold forging
    exact ⟨by linarith, by linarith, s0.trans s1⟩
  refine ⟨fun F e Y ⟨n, d, h, M, caps, sends, hM, hn, r⟩ hY ι L m g => ?_,
    fun F e Y ⟨n, d, h, M, caps, sends, hM, hn, r⟩ hY ι L m g => ?_⟩ <;> have w := own_le (k := k) hu hk' hM
  · exact within_le hn hM hnb w hc w0 w1 (z := checks G + 2 * hides G) (by linarith) (each F.shadow hn hM hY (quantum n d h).collide)
      (bd.1.2.2 F n d h M caps sends) ι L m g
  obtain ⟨f, v, e'⟩ := ranged_gains Hop.tools caps (r e rfl)
  have u := bd.2.1 F.shadow _ M v sends
  beta_reduce at u
  rw [again, again_eq] at u
  obtain ⟨e0, e1⟩ := e' 2 (1024 * (93600 * M + 590464) + 2 * (360 * M + 2270) + (24 * M + 150) + 4096 * (12 * M + 74) +
    12288 * (2 * M + 12) + 2 * own k M) (.inr rfl) (by omega)
  generalize hc' : f 2 (1024 * (93600 * M + 590464) + 2 * (360 * M + 2270) + (24 * M + 150) + 4096 * (12 * M + 74) +
    12288 * (2 * M + 12) + 2 * own k M) (1 / 2 ^ 512) = a at e0 e1
  have u' : Within idle onPlea F.shadow (quantum n d h) M fun x =>
      forging idle F.shadow (mixed n d h f) M 4096 x + a := by
    rw [← hc']; exact u
  exact within_le hn hM hnb w hc w0 w1 (z := checks G + 2 * hides G + a) (Y := fun x => Firm.Wide.forging G (Y x))
    (by linarith) (fun x hx => have p := each F.shadow hn hM hY f x hx
      ⟨add_nonneg p.1 e0, by linarith [p.2.1], p.2.2⟩) u' ι L m g
end MoulinUnaided.Whole.Real.Listed
