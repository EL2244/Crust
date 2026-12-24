import Graupel.Keygen.Joins.Proof.Own.Calls
import Graupel.Keygen.Joins.Proof.Own.Follows
import Graupel.Keygen.Joins.Proof.Own.Later
import Graupel.Keygen.Joins.Proof.Own.Opens
import Graupel.Keygen.Joins.Proof.Own.Quiet
import Graupel.Keygen.Joins.Proof.Own.Stores
import Graupel.Keygen.Joins.Proof.Many.JoinTop
import Graupel.Keygen.Joins.Proof.Many.Split
import Graupel.Keygen.Links.Proof.Own.All
/-! # The claims on the game with no hand-over, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits)
open Program (rules Sized everyChance)
open Links.Join (beneath dealer public_via)
open Links.Own (Cuts pr_draw_under)

attribute [local irreducible] apartChance opened ownOpened EngineWire.Probed.openedP Cut.opened stored kept passed Prog.Calls in
theorem passes_of (hO : Opens) (hS : Stores) (hF : Follows) : Passes := fun T N C R J loads α F Q L n X υ RX H U A _ _ _ m _ s b => by
  obtain ⟨e, -, c⟩ := hO T N C R J loads α F Q L n X υ RX H A
  obtain ⟨-, e', c'⟩ := hO T N C R J loads α F Q L n X υ RX H (kept (passed A))
  have sum {x x' p p' y : ℝ} (h₁ : |x - p| ≤ (256 * m : ℕ) / y) (h₂ : |x' - p'| ≤ (256 * m : ℕ) / y) (h₃ : p ≤ p') : x ≤ x' + 512 * m / y := by
    have a := (abs_le.1 h₁).2; have b := (abs_le.1 h₂).1
    rw [show (512 * m / y : ℝ) = (256 * m : ℕ) / y + (256 * m : ℕ) / y by push_cast; ring]; linarith
  rw [e, e']
  exact sum (hS T N C R J loads α F Q L n X υ RX H U _ _ (c m s.2.2.1 b.messages).1)
    (hS T N C R J loads α F Q L n X υ RX H U _ _ (c' m s.2.2.1 (messages_kept (bounded_passed b))).2)
    ((hF T N C R J loads α F Q L n X υ RX H U A s).pr _)
theorem passes : Passes := passes_of opens stores (follows MoulinUnaided.EngineWire.Probed.sounding quiets laters)

section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
def inward : (y : (Later J loads F Q).Z ⊕ Crossed.Side J.plan ⊕ EngineWire.Read (Program.setup T N C R)) →
    Crossed.Cutter J.plan (Outer J) Outer.Ans Broad (Two (Later J loads F Q).V (Two (fun _ => Unit) fun _ => EngineWire.Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (.inr (y.1.1 = some y.1.2.2, .inr y.2))) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inr y)) .ret
  | .inr (.inl s) => .ask (.inr (.inl s)) .ret
  | .inr (.inr y) => .ask (.inr (.inr (y.1 = some (Cut.session y.2).2.2, .inl y.2))) fun r => .ret r.1
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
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
attribute [local irreducible] opened Cut.opened Env.Pr apartChance sided alone in
omit [Fintype K₀] [Inhabited K₀] in
theorem judged_le (hP : Passes) (s : Sized T N C) (b : Bounded A qH q₂ M m q₁) : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad)
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))) ≤ (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (alone party G (passed A))))) + 512 * m / 2 ^ 256 := by
  have e : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G)
      (Joins.reading L n (passed A))))) = (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (alone party G (passed A))))) :=
    (((((Join.judged_same L n party G (passed A)).serve Crossed.marking _).map _).serve _ _).map _).pr _
  rw [← e, reading_own, reading_joined, judged_eq, judged_eq]
  refine pr_draw_under _ drawAll (fun p => aside _ (Crossed.apart p)) (fun _ => rfl) (by positivity) fun w => ?_
  have := hP T N C R J loads α F Q L n _ _ _ (dealer (π := J.plan) party (OnKem.half party G) w) (fun _ => none, fun _ => none) A _ _ _ _ _ s b
  rwa [apartChance_eq, apartChance_eq] at this
attribute [local irreducible] Env.Pr collisions rootTerms Crossed.terms Crossed.faults Crossed.judged sided reading alone total lowered
  Law.Calls aside derived in
/-- From real messages with no hand-over to many sessions over the ideal engine. -/
theorem toEngine (Φ) (s : Sized T N C) (inj : Injective party) (b : Bounded A qH q₂ M m q₁) : forgery L n party G A Φ ≤
    total L n (alone party G (passed A)) m q₁ (everyChance (many J.late T N C loads F Q) N C (lowered L n (alone party G (passed A)))) +
      keyTerms L n party G A Φ M + 512 * m / 2 ^ 256 := by
  have sum {f r r' c P P' t k k' a b e : ℝ} (h₁ : f ≤ r + c) (h : r = r') (h₂ : r' ≤ P + k + a + b) (h₃ : P ≤ P' + e) (h₄ : k ≤ k') (h₅ : P' ≤ t) :
    f ≤ t + (c + a + b + k') + e := by linarith
  exact sum (Main.derives _ _ _ Φ (real L n party G A) (.random Public.dist) M (coins_real L n party G b)).1
    (Join.random_aside Public.dist (fun _ => unif Coins) Outer.dist (fun _ => rfl) (fun _ => rfl) _)
    (crossed_keys _ _ _ _ _ _ _ J.plan κ σ party (OnKem.half party G) J.prf J.flat (reading L n A) (.random Outer.dist) inj _)
    (judged_le L n party G passes s b) (Join.clash_le _)
    (Join.sided_le L n splits Cut.compiles s (Join.lower_kem party G (passed A)) (bounded_passed b))
end
attribute [local irreducible] total forgery keyTerms alone lowered summed passed guessed
theorem counts_of (hG : GuessCosts) (hC : Joins.Costs) (hW : Whole.Joins.Costs) : Counts :=
  fun _ _ _ _ _ _ _ _ _ L n _ _ _ _ _ _ _ _ _ _ _ party G A _ _ _ b =>
    (Join.lower_kem party G (passed A)).ideal L n Cut.sameMoves hG hC hW (bounded_passed b)
section
variable (hQ : Guess) (hG : GuessCosts) (hR : OnRandom) (hC : Joins.Costs) (hI : Whole.Joins.ToIdeal) (hW : Whole.Joins.Costs)
include hQ hG hR hC hI hW
theorem carries_of : Carries := fun _ _ _ _ _ _ _ _ _ hU _ L n _ _ _ _ _ _ _ _ _ _ _ party G A Φ s inj a =>
  (toEngine L n party G Φ s inj a).trans (add_le_add_left (add_le_add_left (Join.total_mono L n
    ((Join.lower_kem party G (passed A)).summed L n hQ hR Cut.sameMoves hG hC hI hW hU s (bounded_passed a))) _) _)
theorem toIdeal_of : ToIdeal := fun T N C R J loads α F => carries_of hQ hG hR hC hI hW T N C R J loads α F _ fun _ _ _ _ => le_rfl
end
end Graupel.Keygen.Links.Joins.Own
