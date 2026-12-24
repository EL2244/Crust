import Refine.Glaze.Proof.Carried.Top.Win
import Refine.Glaze.Proof.Carried.Top.Mean
import Glaze.Game.Fixed.Main
/-! # From single moves to the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}
theorem carried_of (h : Handles fun _ => True) : Carried := fun _ K A _ hr hs hC =>
  ⟨wins_le h K A hr hs hC, chance_le K A _ (wins_le h K A hr hs hC), fun _ _ => front_counts K A⟩
theorem few_corrupt {U : PieceSet Y.ρ} (sp : Y.G.Specified Y.n) (hU : Y.C ⊆ U.1) : Y.C.card < Y.ρ.T := by
  have := Finset.card_le_card hU
  have t : ∀ ρ ∈ rows, 1 ≤ ρ.T := fun ρ m => by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have t : 1 ≤ Y.ρ.T := t _ sp.row
  rw [U.2] at this
  omega
theorem bounded_adv (fair : Fair) (tabled : Tabled) (fresh : Streams.Fresh) (B : Adversary Y.S (Forgery (types Y.G))) (U : PieceSet Y.ρ) (j)
    (sp : Y.G.Specified Y.n) (hU : Y.C ⊆ U.1) (sharp : Y.shape.Sharp Y.ρ) (tot : Y.n.total ≤ 2 ^ 180)
    (c : ∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (B x) Y.n.q ∧ Common.Law.Calls (!·.isOracle) (B x) Y.n.qM) :
    Bounded B U j (Y.model.adv (.random (Streams.oracles Y.N)) Y.C (Y.model.unapproved 0) B) := by
  obtain ⟨f1, f2⟩ := fresh Y.G (routine Y.ρ Y.shape) Y.N Y.C Y.n Y.Qr B (fair _ _ _ _ _ _ ⟨_, sp.row, rfl⟩).1 c
  have finer : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 44 := by
    have e : (2⁻¹ : ℝ) ^ 44 = 2 ^ (-44 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), inv_pow]; norm_num
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have meets := Fixed.Meets.mono (tabled _ sp.row _ sharp) (by positivity) finer
  have any := (Fixed.Main.sampledPrinted Y.G (routine Y.ρ Y.shape) Y.C).1 meets Y.n Y.Qr U j _ sp hU f2 tot
  have few (h7) := (Fixed.Main.sampledPrinted Y.G (routine Y.ρ Y.shape) Y.C).2 (tabled _ sp.row _ sharp) h7 Y.n Y.Qr U j _ sp hU f2 tot
  have cnt := (Fixed.Main.sampledUnforgeable Y.G (routine Y.ρ Y.shape) (2⁻¹ ^ 44) Y.C Y.n Y.Qr _ sp.row sp.dealer (by positivity)
    (by norm_num) meets f2 U j sp hU).2
  unfold Bounded printed solving₅
  dsimp only at any few cnt ⊢
  exact ⟨by linarith, fun h7 => by linarith [few h7], cnt⟩
theorem secure_of (h : Carried) (fair : Fair) (tabled : Tabled) (fresh : Streams.Fresh) : Secure := by
  intro Y K A U j M sp hU sharp hA hM tot
  obtain ⟨-, le, c⟩ := h Y K A _ sp.row sp.dealer (few_corrupt sp hU)
  have b := bounded_adv fair tabled fresh (toModel K.toFuns A) U j sp hU sharp tot fun x =>
    And.intro (c _ _ hA x).1 (Common.Law.calls_mono (c _ _ hA x).2 hM)
  exact ⟨le.trans b.1, fun h7 => le.trans (b.2.1 h7), b.2.2⟩

end Refine.Glaze.Play
