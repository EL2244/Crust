import Graupel.Keygen.Links.Proof.JoinCalls
import Graupel.Keygen.Program.Proof.Dealerless
import Graupel.Keygen.Program.Proof.Fits
import Graupel.Keygen.Program.Proof.Gives
import Graupel.Keygen.Whole.Main
import MoulinUnaided.Active.Main
/-! # The claims on all rounds, from their parts -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits)
open Program (Sized everyChance)
open Program.Dealerless (Bound)
namespace Join
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type} {A : Player J loads F Q RX} {B : Cutting J loads F Q}
  {qH q₂ M m q₁ : ℕ}

theorem card_key : (Fintype.card J.engine.Tag : ℝ) = 2 ^ 256 := card_cast (by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_fin]; exact (pow_mul 2 8 32).symm)
attribute [local irreducible] Env.Pr sided Cut.chance Cut.guarded Program.Fixed.compileParts Program.layout in
theorem sided_le (hS : Splits) (hC : Cut.Compiles) (s : Sized T N C) (h : Lower A B) (b : Bounded A qH q₂ M m q₁) :
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n B))) ≤
      total L n B m q₁ (everyChance (many J.late T N C loads F Q) N C (lowered L n B)) := by
  have ok := Program.setup_ok (R := R) s
  have hρ : (Program.rules T N C R n).Ok := fun t _ => Program.fits _ t
  refine ((hS T N C R J loads E F Q L n B h.own).trans ((hC _ _ _ _ _ J.wider L _ m q₁ ok hρ (fun _ _ _ _ => rfl) (h.asks b)).trans
    (add_le_add_left (add_le_add_left (engine_realizes_shared_drawn _ _ _ (Program.draw _ T N C R) _ _ _ ok (matrix_names _ L ok) hρ
      (Program.draw_right Program.gives s.2.2.1)) _) _))).trans_eq ?_
  rw [card_key, lowered, ← Program.translates]; rfl
theorem total_mono {x y : ℝ} (h : x ≤ y) : total L n B m q₁ x ≤ total L n B m q₁ y :=
  add_le_add_left (add_le_add_left (Program.Dealerless.step h) _) _
attribute [local irreducible] Law.Calls lowered atRun simulate in
theorem Lower.whole (h : Lower A B) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Links.Costs) (b : Bounded A qH q₂ M m q₁) (g) :
    Whole.Counted T N C loads F (simulate T N C F (atRun g (Links.lowered L n B))) (qH + 8963 * M) M :=
  (by ring : qH + 8960 * M + 3 * M = qH + 8963 * M) ▸ hC _ _ _ _ _ _ _ _ _ _ _ (h.counted L n hS hG b g)
attribute [local irreducible] Law.Calls lowered atRun simulate in
theorem Lower.summed {d : Bound} (h : Lower A B) (hQ : Guess) (hR : OnRandom) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Links.Costs)
    (hU : Program.Dealerless.Holds d) (s : Sized T N C) (b : Bounded A qH q₂ M m q₁) {ε} (h0 : 0 ≤ ε) (hB : IdealKeygen.Blind E)
    (hE : IdealKeygen.Correct E ε) : everyChance (many J.late T N C loads F Q) N C (Links.lowered L n B) ≤ Links.summed L n d ε B qH q₂ M :=
  (hQ _ _ _ _ _ _ _ _ _).trans (sum_le_sum fun g _ => (hR _ _ _ _ _ _ _ _ _ _ _ (h.counted L n hS hG b g) s.2.1 s.2.2.1).trans
    (add_le_add_left (hU _ _ _ _ _ _ _ _ _ _ s.2.1 s.2.2.1 s.2.2.2 h0 hB hE (h.whole L n hS hG hC b g)) _))
end Join
open Join
attribute [local irreducible] total OnKeys.forgery OnKeys.keyTerms OnKeys.alone OnKem.forgery OnKem.keyTerms OnKem.alone lowered summed

theorem toEngine (hK : Keys) (hS : Splits) (hC : Cut.Compiles) : ToEngine := fun _ _ _ _ _ _ _ _ _ L n _ _ _ _ _ s =>
  ⟨fun A b => (uniform_le L n hK s A).trans (add_le_add_left (sided_le L n hS hC s (lower_keys A) b) _),
    fun _ _ _ _ _ _ party G A inj b => (kem_le L n party G A hK crossed_keys inj).trans
      (add_le_add_left (sided_le L n hS hC s (lower_kem party G A) b) _)⟩
theorem counts (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Costs) : Counts := fun _ _ _ _ _ _ _ _ _ L n _ _ _ _ _ _ =>
  ⟨fun A b => (lower_keys A).whole L n hS hG hC b, fun _ _ _ _ _ _ party G A _ b => (lower_kem party G A).whole L n hS hG hC b⟩
section
variable (hT : ToEngine) (hQ : Guess) (hR : OnRandom) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Costs)
include hT hQ hR hS hG hC
theorem holds {b : Bound} (hU : Program.Dealerless.Holds b) : Holds b := fun T N C R J loads E F Q L n qH q₂ M m q₁ s =>
  have t := hT T N C R J loads E F Q L n qH q₂ M m q₁ s
  ⟨fun A a _ h0 hB hE => (t.1 A a).trans (add_le_add_left (total_mono L n ((lower_keys A).summed L n hQ hR hS hG hC hU s a h0 hB hE)) _),
    fun K₀ κ σ _ _ _ party G A inj a _ h0 hB hE => (t.2 K₀ κ σ party G A inj a).trans
      (add_le_add_left (total_mono L n ((lower_kem party G A).summed L n hQ hR hS hG hC hU s a h0 hB hE)) _)⟩
theorem secure : Secure := holds hT hQ hR hS hG hC Whole.Main.unforgeable
theorem fromStandard : FromStandard := fun x hx => have h := Whole.Main.from_standard x hx
  ⟨fun y hy => holds hT hQ hR hS hG hC (h.1 y hy), fun passes pre S a b => holds hT hQ hR hS hG hC (h.2 passes pre S a b)⟩
end
end Graupel.Keygen.Links
