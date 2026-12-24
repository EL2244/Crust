import Common.Hops.Proof.ToolsHold
import MoulinUnaided.Proof.Signer.G.TopNum
import MoulinUnaided.Proof.Whole.Flat.OneNum
open Moulin.Proof MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming)
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (law21 toKey toSis)
open MoulinUnaided.Whole.Parts.Layouts.Wide (floor_le ratio_le tail_le)
open MoulinUnaided.Whole.Parts.Wide (small_terms cover_le)
open MoulinUnaided.Whole.Committees.Solvers.Wide (root_le)
open MoulinUnaided.Whole.Setting (own_le)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000

theorem figure_of (b : Bound) (u : Hidden) (z : Silent) : Figure := fun G l k idle ok hk hi ⟨hR, hh, hb, ho, hc, hnb, hu, hk'⟩ => by
  obtain ⟨c0, c⟩ := Committees.Solvers.Wide.checks_le hR hh hb ho
  obtain ⟨i0, i1, w0, w1⟩ := small_terms hc hR hh hb hnb
  refine ⟨fun F e Y ⟨n, d, h, M, caps, sends, hM, hn, r⟩ hY ι L m g => ?_,
    fun F e Y ⟨n, d, h, M, caps, sends, hM, hn, r⟩ hY ι L m g => ?_, fun F e Y ⟨n, d, h, M, caps, sends, hM, hn, r⟩ hY ι L m g => ?_⟩ <;>
    have w := own_le (k := k) hu hk' hM
  · exact within_le hn hM hnb w hc w0 w1 (z := checks G + 2 * hides G) (Y := fun x => Part.signing G (Y x)) (by linarith)
      (fun x hx => by
        obtain ⟨y, y0, y1, y2⟩ := signing_le hn hh hb ho hM w (hY x hx)
        rw [y2]; exact ⟨by linarith, by linarith, y0.trans y1⟩)
      ((b G l k idle ok hk hi 4096 (by norm_num) (by norm_num)).1.2.2 F n d h M caps sends) ι L m g
  · obtain ⟨f, v, e'⟩ := ranged_gains Hop.tools caps (r e rfl)
    have u := (b G l k idle ok hk hi 4096 (by norm_num) (by norm_num)).2.1 F.shadow _ M v sends
    beta_reduce at u
    rw [twice, collide_eq] at u
    obtain ⟨e0, e1⟩ := e' 2 (1024 * (31200 * M + 196824) + 2 * (120 * M + 756) + (24 * M + 150) +
      4096 * (12 * M + 74) + 12288 * (2 * M + 12) + 2 * own k M) (.inr rfl) (by omega)
    generalize hc' : f 2 (1024 * (31200 * M + 196824) + 2 * (120 * M + 756) + (24 * M + 150) +
      4096 * (12 * M + 74) + 12288 * (2 * M + 12) + 2 * own k M) (1 / 2 ^ 512) = c' at e0 e1
    have u' : Within idle onClaim F.shadow (quantum n d h) M fun x =>
        signing idle onClaim F.shadow (quantum n d h) M 4096 forged x + c' := by
      rw [← hc']; exact u
    exact within_le hn hM hnb w hc w0 w1 (z := checks G + 2 * hides G + c') (Y := fun x => Part.signing G (Y x)) (by linarith)
      (fun x hx => by
        obtain ⟨y, y0, y1, y2⟩ := signing_le hn hh hb ho hM w (hY x hx)
        rw [y2]; exact ⟨by linarith, by linarith, y0.trans y1⟩) u' ι L m g
  · have u := (u G l k idle ok hk hi 4096 (by norm_num) (by norm_num)).2.2 F n d h M caps sends
    have t : (1 : ℝ) / q ^ 1280 ≤ 1 / 2 ^ 200 :=
      Part.share_le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have t0 : (0 : ℝ) ≤ 1 / q ^ 1280 := by positivity
    beta_reduce at u
    generalize (1 : ℝ) / q ^ 1280 = a at *
    exact within_le hn hM hnb w hc w0 w1 (z := checks G + 2 * hides G + a) (Y := fun x => Part.signing G (Y x)) (by linarith)
      (fun x hx => by
        obtain ⟨y, y0, y1, y2⟩ := signing_le (out := Sim.leak) hn hh hb ho hM w fun r hr =>
          ((congrArg (learned idle onLeak F.shadow Sim.leak x r + ·) ((z G l k idle x r).1 F.shadow)).trans (add_zero _)).trans_le (hY x hx r hr)
        rw [y2]; exact ⟨by linarith, by linarith, y0.trans y1⟩) u ι L m g
end MoulinUnaided.Whole.Real
