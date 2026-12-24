import Graupel.Keygen.Links.Proof.Own.Calls
import Graupel.Keygen.Links.Proof.JoinTop
/-! # The claims on the game with no hand-over, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits)
open Program (rules Sized everyChance)
open Program.Dealerless (Bound)
open Join (beneath dealer public_via)

attribute [local irreducible] apartChance opened ownOpened EngineWire.Probed.openedP Cut.opened stored kept passed Prog.Calls in
theorem passes (hO : Opens) (hS : Stores) (hF : Follows) : Passes := fun T N C R J loads E F Q L n X υ RX H U A _ _ _ m _ s b => by
  obtain ⟨e, -, c⟩ := hO T N C R J loads E F Q L n X υ RX H A
  obtain ⟨-, e', c'⟩ := hO T N C R J loads E F Q L n X υ RX H (kept (passed A))
  have sum {x x' p p' y : ℝ} (h₁ : |x - p| ≤ (256 * m : ℕ) / y) (h₂ : |x' - p'| ≤ (256 * m : ℕ) / y) (h₃ : p ≤ p') : x ≤ x' + 512 * m / y := by
    have a := (abs_le.1 h₁).2; have b := (abs_le.1 h₂).1
    rw [show (512 * m / y : ℝ) = (256 * m : ℕ) / y + (256 * m : ℕ) / y by push_cast; ring]; linarith
  rw [e, e']
  exact sum (hS T N C R J loads E F Q L n X υ RX H U _ _ (c m s.2.2.1 b.messages).1)
    (hS T N C R J loads E F Q L n X υ RX H U _ _ (c' m s.2.2.1 (messages_kept (bounded_passed b))).2)
    ((hF T N C R J loads E F Q L n X υ RX H U A s).pr _)
/-- A bound that holds for each draw holds for the mean. -/
theorem pr_draw {O γ : Type} {RO : O → Type} (E : Env O RO) (μ : PMF γ) {f f' : γ → Prog O RO Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ w, E.Pr (f w) ≤ E.Pr (f' w) + ε) : E.Pr (sample μ >>= f) ≤ E.Pr (sample μ >>= f') + ε := by
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) h0 ?_
  simp only [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  rw [← mean_add_const]
  refine mean_mono _ fun w _ => ?_
  rw [mean_ind_true, mean_ind_true, ← Env.ofReal_pr, ← Env.ofReal_pr, ← ENNReal.ofReal_add (E.pr_nonneg _) h0]
  exact ENNReal.ofReal_le_ofReal (h w)
/-- The same under a map of programs that lets the draw pass. -/
theorem pr_draw_under {O O' γ : Type} {RO : O → Type} {RO' : O' → Type} (E : Env O RO) (μ : PMF γ) (Ψ : Prog O' RO' Prop → Prog O RO Prop)
    (hΨ : ∀ f, Ψ (sample μ >>= f) = sample μ >>= fun w => Ψ (f w)) {f f' : γ → Prog O' RO' Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ w, E.Pr (Ψ (f w)) ≤ E.Pr (Ψ (f' w)) + ε) : E.Pr (Ψ (sample μ >>= f)) ≤ E.Pr (Ψ (sample μ >>= f')) + ε := by
  rw [hΨ, hΨ]; exact pr_draw E μ h0 h

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
def inward : (y : (Later J loads F Q).Z ⊕ Crossed.Side J.plan ⊕ EngineWire.Read (Program.setup T N C R)) →
    Crossed.Cutter J.plan (Outer J) Outer.Ans Broad (Two (Later J loads F Q).V (Two (fun _ => Unit) fun _ => EngineWire.Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (.inr (y.1.1 = some y.1.2.2, .inr y.2))) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inr y)) .ret
  | .inr (.inl s) => .ask (.inr (.inl s)) .ret
  | .inr (.inr y) => .ask (.inr (.inr (y.1 = some (Cut.session y.2).2.2, .inl y.2))) fun r => .ret r.1
theorem apartChance_eq {X υ : Type} {RX : X → Type} (H : Cuts J RX υ) (U) (p : EngineWire.Named.Open (Later J loads F Q) J.engine RX Prop) :
    apartChance H U p = (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (π := J.plan)
      ((Prod.fst <$> p.serve (beneath (Later J loads F Q) H) U).via inward))) := rfl
omit [Fintype K₀] [Inhabited K₀] in
/-- The exchange is a draw, and then a host for the further calls. -/
theorem judged_eq (p : EngineWire.Named.Open (Later J loads F Q) J.engine (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key) Prop) :
    Crossed.judged party (OnKem.half party G) (p.via outward) = sample drawAll >>= fun w => (Prod.fst <$> p.serve
      (beneath (Later J loads F Q) (dealer (π := J.plan) party (OnKem.half party G) w)) (fun _ => none, fun _ => none)).via inward := by
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [via_map, via_serve, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  iterate 3 rfl
  · simp only [beneath, dealer, via_map, public_via]
    simp only [outward, Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [outward, beneath, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
  · rfl
variable {A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)} {qH q₂ M m q₁ : ℕ}
attribute [local irreducible] opened Cut.opened Env.Pr apartChance sided OnKem.alone in
omit [Fintype K₀] [Inhabited K₀] in
theorem judged_le (hP : Passes) (s : Sized T N C) (b : Bounded A qH q₂ M m q₁) : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad)
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))) ≤ (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKem.alone party G (passed A))))) + 512 * m / 2 ^ 256 := by
  have e : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G)
      (Links.reading L n (passed A))))) = (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKem.alone party G (passed A))))) :=
    (((((Join.judged_same L n party G (passed A)).serve Crossed.marking _).map _).serve _ _).map _).pr _
  rw [← e, reading_own, reading_joined, judged_eq, judged_eq]
  refine pr_draw_under _ drawAll (fun p => aside _ (Crossed.apart p)) (fun _ => rfl) (by positivity) fun w => ?_
  have := hP T N C R J loads E F Q L n _ _ _ (dealer (π := J.plan) party (OnKem.half party G) w) (fun _ => none, fun _ => none) A _ _ _ _ _ s b
  rwa [apartChance_eq, apartChance_eq] at this
attribute [local irreducible] Env.Pr collisions rootTerms Crossed.terms Crossed.faults Crossed.judged sided reading OnKem.alone total lowered
  Law.Calls aside derived in
theorem toEngine (hP : Passes) (hD : Derives) (hS : Splits) (hC : Cut.Compiles) : ToEngine :=
  fun T N C _ J loads _ F Q L n _ _ M m q₁ _ κ σ _ _ _ party G A Φ s inj b => by
  have sum {f r r' c P P' t k k' a b e : ℝ} (h₁ : f ≤ r + c) (h : r = r') (h₂ : r' ≤ P + k + a + b) (h₃ : P ≤ P' + e) (h₄ : k ≤ k') (h₅ : P' ≤ t) :
    f ≤ t + (c + a + b + k') + e := by linarith
  exact sum (hD _ _ _ Φ (real L n party G A) (.random Public.dist) M (coins_real L n party G b)).1
    (Join.random_aside Public.dist (fun _ => unif Coins) Outer.dist (fun _ => rfl) (fun _ => rfl) _)
    (crossed_keys _ _ _ _ _ _ _ J.plan κ σ party (OnKem.half party G) J.prf J.flat (reading L n A) (.random Outer.dist) inj _)
    (judged_le L n party G hP s b) (Join.clash_le _) (Join.sided_le L n hS hC s (Join.lower_kem party G (passed A)) (bounded_passed b))
attribute [local irreducible] total forgery keyTerms OnKem.alone lowered summed passed
theorem counts (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Costs) : Counts :=
  fun _ _ _ _ _ _ _ _ _ L n _ _ _ _ _ _ _ _ _ _ _ party G A _ _ _ b => (Join.lower_kem party G (passed A)).whole L n hS hG hC (bounded_passed b)
section
variable (hT : ToEngine) (hQ : Guess) (hR : OnRandom) (hS : Cut.SameMoves) (hG : GuessCosts) (hC : Costs)
include hT hQ hR hS hG hC
theorem holds {b : Bound} (hU : Program.Dealerless.Holds b) : Holds b :=
  fun T N C R J loads E F Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj a _ h0 hB hE =>
    (hT T N C R J loads E F Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj a).trans (add_le_add_left (add_le_add_left (Join.total_mono L n
      ((Join.lower_kem party G (passed A)).summed L n hQ hR hS hG hC hU s (bounded_passed a) h0 hB hE)) _) _)
theorem secure : Secure := holds hT hQ hR hS hG hC Whole.Main.unforgeable
theorem fromStandard : FromStandard := fun x hx => have h := Whole.Main.from_standard x hx
  ⟨fun y hy => holds hT hQ hR hS hG hC (h.1 y hy), fun passes pre S a b => holds hT hQ hR hS hG hC (h.2 passes pre S a b)⟩
end
end Graupel.Keygen.Links.Own
