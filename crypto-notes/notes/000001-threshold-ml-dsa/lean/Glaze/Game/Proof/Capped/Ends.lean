import Glaze.Game.Proof.Capped.Opens
import Glaze.Game.Proof.Premises.Rows
import Glaze.Game.All.Main
/-! # The solver with the cap: distance, advantages, calls and figures -/
noncomputable section
namespace Glaze.Game.Capped
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical Function
open Finset hiding image
open scoped Nat

section
variable {δ : ℝ} {K : Type}
theorem pr_abs {X X' : P Prop} (h : Proof.Within δ X X') : |Pr X - Pr X'| ≤ δ := abs_le.2 ⟨by linarith [h.pr.2], by linarith [h.pr.1]⟩
theorem rom_abs {X X' : P Prop} (h : Proof.Within δ X X') : |World.rom.env.Pr X - World.rom.env.Pr X'| ≤ δ :=
  (abs_apply_sub_le _ _ _).trans (statDist_bind_right _ fun s _ => (statDist_map _ _ _).trans (h _ _ s))
theorem abs_two {a b a' b' : ℝ} (h : |a - a'| ≤ δ) (h' : |b - b'| ≤ δ) : |a - b - (a' - b')| ≤ 2 * δ := by
  rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem mlwe_abs (χ : PMF Pair) {D D' : World.rom.Distinguisher (Common.Vec 6 Fq)} (h : ∀ a t, Proof.Within δ (D a t) (D' a t)) :
    |World.rom.mlwe χ D - World.rom.mlwe χ D'| ≤ 2 * δ :=
  abs_two (rom_abs (.draw _ fun _ => .draw _ fun _ => h _ _)) (rom_abs (.draw _ fun _ => .draw _ fun _ => h _ _))
theorem decides_abs (deal : PMF (K × Pair)) {D D' : K → World.rom.Distinguisher (Common.Vec 6 Fq)}
    (h : ∀ κ a t, Proof.Within δ (D κ a t) (D' κ a t)) : |decides deal D - decides deal D'| ≤ 2 * δ :=
  abs_two (pr_abs (.draw _ fun _ => .draw _ fun _ => h _ _ _)) (pr_abs (.draw _ fun _ => .draw _ fun _ => .draw _ fun _ => h _ _ _))
theorem continuous_abs {V : Type} [Inhabited V] (s) (read : RealPair → PMF V) {D D' : Square × Mat → V → P Prop}
    (h : ∀ a b, Proof.Within δ (D a b) (D' a b)) : |continuousMlwe s read D - continuousMlwe s read D'| ≤ 2 * δ :=
  abs_two (pr_abs (.draw _ fun _ => .draw _ fun _ => .draw _ fun _ => h _ _))
    (pr_abs (.draw _ fun _ => .draw _ fun _ => .draw _ fun _ => h _ _))
variable {B B' : K → Public → P (Bytes × Sig)} (h : ∀ o k, Proof.Within δ (B o k) (B' o k))
include h
theorem accepting_near (o a t) : Proof.Within δ (accepting B o a t) (accepting B' o a t) := (h _ _).before _
theorem stmsis_abs (known : PMF K) : |World.rom.stmsis65 (solving known B) - World.rom.stmsis65 (solving known B')| ≤ δ :=
  rom_abs (.draw _ fun _ => .draw _ fun _ => .before (X := solving known B _ _) (X' := solving known B' _ _)
    (.draw _ fun _ => (h _ _).before _) _)
end
theorem scaled_abs {δ c a b a' b' : ℝ} (c0 : 0 ≤ c) (c1 : 3 * c ≤ 3.001) (h : |a - a'| ≤ 2 * δ) (h' : |b - b'| ≤ δ) :
    |c * (a + b) - c * (a' + b')| ≤ 3.001 * δ := by
  have d := (abs_nonneg _).trans h'
  rw [← mul_sub, abs_mul, abs_of_nonneg c0, add_sub_add_comm]
  calc _ ≤ c * (3 * δ) := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) c0
    _ ≤ _ := by nlinarith
theorem hardness_abs {Γ : Setting} (U : PieceSet Γ.ρ) {δ : ℝ} {B B' : Deal Γ.ρ → Public → P (Bytes × Sig)}
    (h : ∀ o k, Proof.Within δ (B o k) (B' o k)) : |hardness U B - hardness U B'| ≤ 3.001 * δ := by
  unfold hardness
  split_ifs
  · refine Eq.trans_le ?_ (scaled_abs zero_le_one (by norm_num) (mlwe_abs (gauss₂ 7.2 1.475)
      (D := fun a t => do let o ← sample ((shownDeal U).map (·.1)); accepting B o a (t + image a.2 o.secret))
      (D' := fun a t => do let o ← sample ((shownDeal U).map (·.1)); accepting B' o a (t + image a.2 o.secret))
      fun _ _ => .draw _ fun _ => accepting_near h _ _ _) (stmsis_abs h ((shownDeal U).map (·.1))))
    rw [one_mul, one_mul]
  · exact scaled_abs (by norm_num) (by norm_num) (decides_abs _ fun _ _ _ => .draw _ fun _ => accepting_near h _ _ _) (stmsis_abs h _)
theorem hardnessContinuous_abs {ρ : Row} (U : PieceSet ρ) {δ : ℝ} {B B' : Deal ρ → Public → P (Bytes × Sig)} (d : 0 ≤ δ)
    (h : ∀ o k, Proof.Within δ (B o k) (B' o k)) : |hardnessContinuous U B - hardnessContinuous U B'| ≤ 3.001 * δ := by
  simp only [hardnessContinuous, ← mul_assoc]
  refine scaled_abs (by norm_num) (by norm_num) ((abs_abs_sub_abs_le _ _).trans (continuous_abs _ _ fun a b => ?_)) (stmsis_abs h _)
  unfold normalForm
  split_ifs
  · exact .draw _ fun _ => .draw _ fun _ => accepting_near h _ _ _
  · exact (Proof.Within.refl _).mono d

theorem choose_le_loss {n : Numbers} (hZ : 1 ≤ n.Z) (K : ℕ) : n.Qa.choose (K + 1) * (1 - 1 / n.Z) ^ (K + 1) ≤ loss n K := by
  have r := rate_nonneg hZ
  have le : 1 - 1 / n.Z ≤ n.Z - 1 := by
    have : 0 < n.Z := one_pos.trans_le hZ
    rw [sub_le_sub_iff, ← sub_le_iff_le_add', le_div_iff₀ this]; nlinarith [sq_nonneg (n.Z - 1)]
  rw [loss, mul_pow, mul_div_assoc, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ r le _) (Nat.choose_le_pow_div _ _) (by positivity) (pow_nonneg (r.trans le) _)
theorem loss_nonneg {n : Numbers} (hZ : 1 ≤ n.Z) (K : ℕ) : 0 ≤ loss n K :=
  div_nonneg (pow_nonneg (mul_nonneg (sub_nonneg.2 hZ) (by positivity)) _) (by positivity)

variable {Γ : Setting} (K : ℕ) (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (o : Deal Γ.ρ) (k : Public)
theorem forger_near (hZ : 1 ≤ n.Z) : Within (loss n K) (forger K n C U j A o k) (Game.forger n C U j A o k) := by
  have e := opens (Γ.test U n.Z) n.counts (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A)) o k
  rw [Game.forger, ← e.1]
  exact Proof.Within.mono (costs _ _ _ _ _ _ _ _ K _ _ hZ e.2) (choose_le_loss hZ K)
theorem forger_same (hZ : 1 ≤ n.Z) (q : ℕ) (h : Law.Calls (fun _ => true) (Game.forger n C U j A o k) q) :
    Law.Calls (fun _ => true) (forger K n C U j A o k) q := by
  rw [Game.forger, ← drawn_asking] at h
  exact same_from hZ _ 0 q h

theorem only_imp {Q α : Type} {R : Q → Type} {P P' : Q → Prop} (e : ∀ x, P x → P' x) {p : Prog Q R α} (h : Only P p) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem atMost : AtMost := fun Γ K n C U j A o k => ⟨calls_from _ 0, fun row => only_from (only_imp
  (fun _ h w e => have c := Prem.crew_card (U := U) row w.1; ⟨c.1, c.2.1, c.2.2, h w e⟩)
  (tidy_asking (T := Γ.test U n.Z) n.counts o k (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A))).only) 0⟩
theorem onForger : OnForger := fun _ K n C U j A o k hZ => ⟨forger_near K n C U j A o k hZ, forger_same K n C U j A o k hZ⟩
theorem near : Near := fun _ K C n _ U j _ hZ o k => forger_near K n.extracted.realized C U j _ o k hZ
theorem advantages : Advantages := fun Γ K C n Qr U j A hZ =>
  ⟨hardness_abs U (near Γ K C n Qr U j A hZ), hardnessContinuous_abs U (loss_nonneg hZ K) (near Γ K C n Qr U j A hZ)⟩
theorem sameCalls : SameCalls := fun _ K C n _ U j _ hZ o k => forger_same K n.extracted.realized C U j _ o k hZ
theorem figures : Figures := fun n hZ hQ => by
  have q : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hQ
  have x : (n.Z - 1) * n.Qa ≤ 0.274 := by
    rw [hZ, add_sub_cancel_left, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; gcongr
  have x0 : 0 ≤ (n.Z - 1) * n.Qa := by rw [hZ, add_sub_cancel_left]; positivity
  have le (K : ℕ) : loss n K ≤ 0.274 ^ (K + 1) / (K + 1)! := by unfold loss; gcongr
  exact ⟨(le 32).trans (by norm_num [Nat.factorial]), (le 36).trans (by norm_num [Nat.factorial])⟩
theorem inPrint_mono (n : Numbers) (h : 0 ≤ n.R) (Qr : ℕ) {x y : ℝ} (le : x ≤ y) : n.inPrint Qr x ≤ n.inPrint Qr y := by
  unfold Numbers.inPrint; gcongr
theorem printed : Printed := fun Γ K C n Qr U j A sp sub cnt cap => by
  have hZ : 1 ≤ n.Z := by
    have : n.Z = _ := sp.caps.figures.1
    rw [this]; norm_num
  have hR : 0 ≤ n.R := zero_le_one.trans sp.caps.counts.2.2.2.2.2
  obtain ⟨a, b⟩ := advantages Γ K C n Qr U j A hZ
  exact ⟨(Whole.printed Γ C n Qr U j A sp sub cnt cap).trans (inPrint_mono n hR Qr (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 a).2)),
    fun lt => (Whole.printedContinuous Γ C n Qr U j A sp sub cnt cap lt).trans (inPrint_mono n hR Qr (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 b).2)),
    fun o k => sameCalls Γ K C n Qr U j A hZ o k _ ((Whole.unforgeable Γ C n Qr U j A sp sub cnt).2 o k)⟩
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness hardnessContinuous solver in
theorem secure : Secure := fun Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA K U j sp sub cap =>
  have a := All.Main.around Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA
  have p := printed Γ K C n Qr U j _ sp sub a.1 cap
  ⟨a.2 _ p.1, fun lt => a.2 _ (p.2.1 lt), p.2.2⟩

end Glaze.Game.Capped
