import Refine.Glaze.Proof.Crate.Up
import Refine.Glaze.Proof.Crate.Figure
import Refine.Glaze.Proof.Carried.More.Replies
/-! # The crate's programs on whole streams -/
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

/-- OnTapes for an adversary that reads chunks. -/
def Thinned : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Chunker Y) R (q M : ℕ), Y.ρ ∈ rows → Y.Δ.Sound R → Y.C.card < Y.ρ.T →
  Y.rules = .spec Y.ρ.T Y.ρ.dev₂ → A.Counted q M →
  chanceBytes K.toFuns.crate A.wide ≤
    Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (K.toFuns.thin A) + q / 2 ^ 256 + (q + 2 ^ 24 * M) / 2 ^ 400 ∧
  ∀ x, Common.Law.Calls (·.isOracle) (K.toFuns.thin A x) (q + 2 ^ 23 * M) ∧ Common.Law.Calls (!·.isOracle) (K.toFuns.thin A x) (2 * M)
theorem thinned_of (o : OnTapes) (c : Carried) (r : Recoded) (a : ∀ Y : Setup, Y.ρ ∈ rows → Apart₆ Y) : Thinned := by
  intro Y K A R q M row hs hC hr hA
  have k (x) := (chunked a Y K A row).2 q M x (hA x).1 (hA x).2
  refine ⟨(o Y K A.wide R q q M row hs hC hr fun x => ⟨(k x).1.1, weight_calls (k x).1.1, (k x).1.2⟩).1.trans (le_of_eq ?_),
    (c Y K _ R row hs hC).2.2 _ _ ((r Y K (thinned A) R row hs).2 _ M fun x => (k x).2)⟩
  exact congrArg (· + _ + _) (@thin_adv Y (recodingDry Y).toEar (a Y row) K A)
/-- The chance on whole streams, against the game with direct draws. -/
theorem whole_draws (o : Thinned) (fair : Fair) (fresh : Streams.Fresh) (K : Calls Y) (A : Chunker Y) {R} {q M : ℕ} {a : ℝ} (row : Y.ρ ∈ rows)
    (hs : Y.Δ.Sound R) (hC : Y.C.card < Y.ρ.T) (hr : Y.rules = .spec Y.ρ.T Y.ρ.dev₂) (hA : A.Counted q M)
    (hq : q + (2 ^ 23 + 38) * M ≤ Y.n.q) (hM : 2 * M ≤ Y.n.qM) (a1 : 1 < a) (a2 : a ≤ 2 ^ 14) :
    (∀ x, Common.Law.Calls (·.isOracle) (unmask (K.toFuns.thin A) x) Y.n.q ∧ Common.Law.Calls (!·.isOracle) (unmask (K.toFuns.thin A) x) Y.n.qM) ∧
    chanceWhole K.toFuns.crate A.wide ≤ 403 * (Y.n.q + 2 ^ 10) / 2 ^ 256 + Real.exp (380 * Y.n.Qs * a / 2 ^ (108.8 : ℝ)) *
      ((routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr (Streams.unstreamed (unmask (K.toFuns.thin A))) +
        (Y.n.q + Y.n.qM) / 2 ^ 256) ^ (1 - 1 / a) := by
  have more {Y' : Setup} {B : Adversary Y'.S (Forgery (types Y'.G))} (h : ∀ x, Common.Law.Calls (·.isOracle) (B x) (q + 2 ^ 23 * M + 19 * (2 * M)) ∧
      Common.Law.Calls (!·.isOracle) (B x) (2 * M)) (x) : Common.Law.Calls (·.isOracle) (B x) Y.n.q ∧ Common.Law.Calls (!·.isOracle) (B x) Y.n.qM :=
    ⟨Common.Law.calls_mono (h x).1 (by omega), Common.Law.calls_mono (h x).2 hM⟩
  refine ⟨more (unmasked Y _ _ (2 * M) a row a1 a2 (o Y K A R q M row hs hC hr hA).2).2, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨-, u2, -⟩ := untailed Y row
  choose K' hK using calls_longer row K
  obtain ⟨n, hn, h⟩ := u2 K.toFuns.crate (fun n => (K' n).toFuns.crate) A.wide Y.L ε (fun n _ => crate_cut (hK n)) hε
  rw [← wide_longer] at h
  have hA' : (A.longer n).Counted q M := fun x => longer_counts n A (hA x)
  obtain ⟨l1, l2⟩ := o (Y.longer n) (K' n) _ R q M row hs hC hr hA'
  obtain ⟨u, cnt⟩ := unmasked (Y.longer n) _ _ (2 * M) a row a1 a2 l2
  have f := (fresh Y.G (routine Y.ρ Y.shape) (Y.longer n).N Y.C Y.n Y.Qr _ (fair _ _ _ _ _ _ ⟨_, row, rfl⟩).1 (more cnt)).1
  have same : (routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr (Streams.unstreamed (unmask (Y := Y.longer n) ((K' n).toFuns.thin (A.longer n)))) =
      (routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr (Streams.unstreamed (unmask (K.toFuns.thin A))) := by
    unfold Draws.advantage Common.Threshold.Model.adv
    dsimp only
    rw [game_eq, game_eq]
    exact Prog.Same.pr (.right _ fun d => ((unstreamed_up hn _ _ (crate_up hn K.toFuns (K' n).toFuns (hK n).1 A) _).serve _ _).left _) _
  rw [same] at f
  have t0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg f t0) (Real.exp_pos ((380 * Y.n.Qs : ℝ) * a / 2 ^ (108.8 : ℝ))).le
  have c1 : ((q + 2 ^ 23 * M : ℕ) : ℝ) ≤ Y.n.q := Nat.cast_le.2 (by omega)
  have c2 : (q : ℝ) ≤ Y.n.q := Nat.cast_le.2 (by omega)
  have c4 : ((q : ℝ) + 2 ^ 24 * M) / 2 ^ 400 ≤ 2 * Y.n.q / 2 ^ 256 := by
    have : ((q + 2 ^ 24 * M : ℕ) : ℝ) ≤ (2 * Y.n.q : ℕ) := Nat.cast_le.2 (by omega)
    push_cast at this
    exact div_le_div₀ (by positivity) (by norm_num at this ⊢; linarith) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have c3 : 400 * (((q + 2 ^ 23 * M : ℕ) : ℝ) + 2 ^ 10) / 2 ^ 256 + q / 2 ^ 256 + 2 * Y.n.q / 2 ^ 256 ≤ 403 * (Y.n.q + 2 ^ 10) / 2 ^ 256 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine h.trans (add_le_add (l1.trans ((add_le_add (add_le_add (u.trans (add_le_add le_rfl p)) le_rfl) c4).trans ?_)) le_rfl)
  exact (four_sum ..).trans_le (add_le_add c3 le_rfl)
theorem secureCrate_of (o : Thinned) (fair : Fair) (tabled : Tabled) (fresh : Streams.Fresh) : SecureCrate := by
  intro Y K A U j q M a sp hU sharp hr hA hq hM tot a1 a2
  obtain ⟨c, le⟩ := whole_draws o fair fresh K A sp.row sp.dealer (few_corrupt sp hU) hr hA hq hM a1 a2
  exact ⟨_, add_nonneg ENNReal.toReal_nonneg (by positivity), bounded_draws fair tabled fresh _ U j sp hU sharp tot c, le⟩

attribute [local irreducible] Common.Law.Calls Draws.recast hardness Streams.unstreamed unmask Funs.thin Funs.crate chanceWhole printed solving₅ in
theorem closedCrate_of (o : Thinned) (tabled : Tabled) (fresh : Streams.Fresh) : ClosedCrate := by
  intro rc rt st ρ row listed L C Qa Qs Qr q M a s Y tot' K A U j hU hA D B
  obtain ⟨⟨x, hs⟩, hC⟩ := written_sound row listed rc rt L C a s tot' U hU
  obtain ⟨c, le⟩ := whole_draws (a := 2 ^ 14) o fair fresh K A row hs hC rfl hA le_rfl le_rfl (by norm_num) le_rfl
  obtain ⟨d1, d2, d3⟩ := closed_draws tabled fresh st row listed L C a s tot' _ U j hU c
  refine ⟨le.trans (add_le_add le_rfl (open_figure (by exact_mod_cast s) (add_nonneg ENNReal.toReal_nonneg (by positivity)) d1)), fun tot r => le.trans
    (closed_figure ?_ (by exact_mod_cast s) (add_nonneg ENNReal.toReal_nonneg (by positivity)) (le_max_of_le_left (by positivity))
    (d1.trans (d2 tot r))), d3⟩
  have : Y.n.q ≤ 2 ^ 128 := le_trans (by unfold Numbers.total; omega) tot
  exact_mod_cast this


end Refine.Glaze.Play
