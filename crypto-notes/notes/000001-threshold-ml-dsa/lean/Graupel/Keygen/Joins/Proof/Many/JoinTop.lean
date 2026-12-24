import Graupel.Keygen.Joins.Proof.Many.JoinCalls
import Graupel.Keygen.Joins.Statement.Own
import Graupel.Keygen.Links.Proof.JoinTop
/-! # From cut sides to many sessions over the ideal engine, and on to the ideal key generation -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Join
open Classical Finset Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Join
open MoulinUnaided.EngineWire (Limits)
open Program (Sized everyChance)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type} {A : Player J loads F Q RX} {B : Cutting J loads F Q}
  {qH q₂ M m q₁ : ℕ}

attribute [local irreducible] Env.Pr sided Cut.chance Cut.guarded Program.Fixed.compileParts Program.layout in
theorem sided_le (hS : Splits) (hC : Cut.Compiles) (s : Sized T N C) (h : Lower A B) (b : Bounded A qH q₂ M m q₁) :
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n B))) ≤
      total L n B m q₁ (everyChance (many J.late T N C loads F Q) N C (lowered L n B)) := by
  have ok := Program.setup_ok (R := R) s
  have hρ : (Program.rules T N C R n).Ok := fun t _ => Program.fits _ t
  refine ((hS T N C R J loads α F Q L n B h.own).trans ((hC _ _ _ _ _ J.wider L _ m q₁ ok hρ (fun _ _ _ _ => rfl) (h.asks b)).trans
    (add_le_add_left (add_le_add_left (engine_realizes_shared_drawn _ _ _ (Program.draw _ T N C R) _ _ _ ok (matrix_names _ L ok) hρ
      (Program.draw_right Program.gives s.2.2.1)) _) _))).trans_eq ?_
  rw [card_key, lowered, ← Program.translates]; rfl
theorem total_mono {x y : ℝ} (h : x ≤ y) : total L n B m q₁ x ≤ total L n B m q₁ y :=
  add_le_add_left (add_le_add_left (Program.Dealerless.step h) _) _
attribute [local irreducible] Law.Calls lowered atRun simulate in
theorem Lower.whole (h : Lower A B) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Joins.Costs) (b : Bounded A qH q₂ M m q₁) (g) :
    Whole.Joins.Counted T N C loads F (simulate T N C F (atRun g (Joins.lowered L n B))) (qH + 6 * M) M :=
  (by ring : qH + 3 * M + 3 * M = qH + 6 * M) ▸ hC _ _ _ _ _ _ _ _ _ _ _ (h.counted L n hS hG b g)
attribute [local irreducible] Law.Calls lowered atRun simulate Whole.Joins.tied in
theorem Lower.ideal (h : Lower A B) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Joins.Costs) (hW : Whole.Joins.Costs)
    (b : Bounded A qH q₂ M m q₁) (g) : Ideal.Counted (guessed L n B g) (qH + 9 * M) (M + 1) :=
  (by ring : qH + 6 * M + 3 * M = qH + 9 * M) ▸ hW _ _ _ _ _ _ _ _ _ _ (h.whole L n hS hG hC b g)
theorem price_le {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : Whole.price x ≤ Whole.price y := by
  unfold Whole.price; gcongr
attribute [local irreducible] Law.Calls lowered atRun simulate Whole.Joins.tied Whole.price Whole.checks Links.guesses in
theorem Lower.summed {d : Own.Bound F} (h : Lower A B) (hQ : Guess) (hR : OnRandom) (hS : Cut.SameMoves) (hG : GuessCosts)
    (hC : Joins.Costs) (hI : Whole.Joins.ToIdeal) (hW : Whole.Joins.Costs)
    (hU : ∀ B qH M, Ideal.Counted B qH M → Ideal.chance T N C F B ≤ d B qH M) (s : Sized T N C) (b : Bounded A qH q₂ M m q₁) :
    everyChance (many J.late T N C loads F Q) N C (Joins.lowered L n B) ≤ Own.summed L n d B qH q₂ M :=
  (hQ _ _ _ _ _ _ _ _ _ q₂ M s.2.1 s.2.2.1 s.2.2.2 (h.lowered L n hS (fun _ => rfl) (fun _ _ => rfl) b.vows)
    (h.lowered L n hS (fun _ => rfl) (fun _ _ => rfl) b.moves)).trans (sum_le_sum fun g _ =>
    (add_le_add_left ((hR _ _ _ _ _ _ _ _ _ _ _ (h.counted L n hS hG b g) s.2.1 s.2.2.1).trans
    (add_le_add_left ((hI _ _ _ _ _ _ _ _ _ _ s.2.1 s.2.2.1 s.2.2.2 (h.whole L n hS hG hC b g)).trans (add_le_add
      (le_of_eq (congrArg Whole.checks (show ((qH + 6 * M : ℕ) : ℝ) + M = qH + 7 * M by push_cast; ring))) (price_le (Env.pr_nonneg ..) (hU _ _ _ (h.ideal L n hS hG hC hW b g))))) _)) _).trans_eq
      (by rw [two_mul, add_assoc]; rfl))
end Graupel.Keygen.Links.Joins.Join
