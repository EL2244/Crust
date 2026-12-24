import MoulinUnaided.Carries.Proof.Active.Counts
import MoulinUnaided.Carries.Proof.Active.Top
import MoulinUnaided.Proof.Active.StopsChain
/-! # The chain of the reduction, for a goal that reads the adversary's output alone -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (lay : Moulin.Engine.Task G → Layout G)
def CompiledC (ρ : Rules G) {Γ : Suite G} (Φ : Wider Γ) (L : Limits) (n q : ℕ) {F : Face G} (P : After F α) : Prop := ∀ A : Cutter F Γ α, Asks A n q →
  chanceC Φ ρ L P A ≤ (Engine.Shared.gameC (naming L G) ρ P).chance (compileParts L (guarded Φ A)) + guesses Γ n q + 256 * n / Fintype.card Γ.Tag
theorem compiles_endingC (hE : CompilesC) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (n q) (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) :
    CompiledC ρ Φ L n q (ending K l ρ.lay) := by
  have move {F F' : Face G} (e : F = F') {P : After F α} {P' : After F' α} (e' : HEq P P') (h : CompiledC ρ Φ L n q P) : CompiledC ρ Φ L n q P' := by
    subst e; cases e'; exact h
  exact move (face_eq K l) (after_heq K l ρ.lay) fun A => hE G α { K with last := l } ρ Γ Φ L A n q hG hρ hK
end MoulinUnaided.EngineWire.Apart

namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs)
open OneKey (Tools Stream)
open EngineWire (Limits naming compileParts Read)
open IdealSigner (Oracle)
open Crossed (Side)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} (φ : Forgery τ → Prop)

def toldC : Goal (heardC Q T L n).onBoard (Forgery τ) := fun a _ => pure (φ a)
variable (Q T L n) in
def timedC : LogGoal (heardC Q T L n) (Forgery τ) := fun a _ => timely (pure (φ a))
theorem right_toldC (B : Beside (heardC Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ)) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (boardC Q T L n) C (timedC Q T L n φ)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (boardC Q T L n) C (loggedC (toldC φ)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show timedC Q T L n φ = fun a w => loggedC (toldC φ) a w >>= _ from rfl, read_then (τ := τ), ← read_serve (τ := τ), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (boardC Q T L n) C (loggedC (toldC φ)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Right T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl
theorem split_toldC (B : Beside (heardC Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ))
    (hB : (readGame (boardC Q T L n) C (loggedC (toldC φ)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart ((readGame (boardC Q T L n) C (loggedC (toldC φ)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (boardC Q T L n) C (timedC Q T L n φ)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())) := by
  rw [env_pr, left_eq, right_toldC]
  generalize readGame (boardC Q T L n) C (loggedC (toldC φ)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [EngineWire.Apart.Sides.init], fun _ _ => False.elim, id,
    fun _ _ => rfl, fun _ _ => rfl⟩ _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
theorem play_toldC (s : Crs (Z.setup C R)) (hN : NoName) (p : Prog (Move (heardC Q T L n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streamsC 0)
    (u) (hu : InvC u) : (p.serve (boardC Q T L n).answer (raisedC s u) >>= fun r => timely (pure (φ r.1))).Same
      (p.serve (descendC s) u >>= fun r => timely (pure (φ r.1))) := by
  induction p generalizing u with
  | ret a => exact .refl _
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b (hp b) u hu
  | ask x f ih =>
    have m : streamsC x = false := by have := hp.1; cases e : streamsC x <;> simp_all
    obtain ⟨p, h1, h2, h3⟩ := moveC s hN x m hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog (Ora (Z.setup C R)) (Ora.Ans _) Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (h3.left _).trans (.trans ?_ (h2.left _).symm)
    rw [bind_map_left]
    clear h2 h3
    induction p with
    | ret r => exact ih r.1 (by simpa [m] using hp.2 r.1) r.2 h1
    | draw d k ih' => exact Prog.Same.right (sample d) fun b => ih' b (h1 b)
    | ask y k ih' => exact Prog.Same.right (call y) fun b => ih' b (h1 b)
theorem board_toldC (B : Adversary (heardC Q T L n).onBoard (Forgery τ)) :
    (boardC Q T L n).game C (timedC Q T L n φ).onBoard B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (boardC Q T L n).answer (raisedC s (beginC Q T L n)) >>= fun r => timely (pure (φ r.1)) := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  rw [show (timedC Q T L n φ).onBoard = fun a _ => timely (pure (φ a)) from rfl, e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
theorem whole_toldC (B : Apart.Cutter (heardC Q T L n) T.suite (Forgery τ)) :
    timely ((EngineWire.Named.gameC T.wider (rules n) L (telling Q Z C R φ) (loweredC B)).via widen) = EngineWire.constants >>= fun s =>
    (Apart.simulator 2 B (input C)).serve (descendC s) (beginC Q T L n) >>= fun r => timely (pure (φ r.1)) := by
  have host (s : Crs (Z.setup C R)) : EngineWire.Named.hostC (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) T.wider (rules n) L s
      (telling Q Z C R φ) = EngineWire.Named.hostC T.wider (rules n) L s (after Q Z C R) := by
    have : EngineWire.Named.atop (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) (Γ := T.engine) (telling Q Z C R φ) =
        EngineWire.Named.atop (after Q Z C R) := funext₂ fun x _ => by rcases x with (_ | _ | _) | _ <;> rfl
    refine funext₂ fun x _ => ?_
    cases x
    exacts [by rw [EngineWire.Named.hostC, this]; rfl, rfl]
  rw [EngineWire.Named.gameC, timely]
  erw [via_bind, constants_via, LawfulMonad.bind_assoc]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  rw [host]
  show Prog.via _ ((loweredC B (((), fun i => if i ∈ C then some .init else none), s)).serve
    (EngineWire.Named.hostC T.wider (rules n) L s (after Q Z C R)) (beginC Q T L n).2 >>= fun r => pure (decide (φ r.1) = true)) >>= _ = _
  erw [via_bind, via_serve, funext₂ (host_widenC s)]
  simp only [decide_eq_true_eq, via_pure]
  rw [loweredC]
  erw [serve_map, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
  rfl
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (A : PlayerC Q T L n κ σ X (Forgery τ))
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] gameC Crossed.terms Crossed.faults compileParts Crossed.judged Channels.Apart.game Apart.simulator
  EngineWire.Named.gameC EngineWire.Apart.guarded Env.Pr aloneC declaringC in
/-- The chance of the goal, down to the engine's network. -/
theorem told_leC [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (hK : Crossed.Claim) (hR : Readers)
    (hF : EngineWire.ForgetsC) (hW : Apart.Realizes) (hN : NoName) (hS : Apart.SameCalls) (hE : EngineWire.Apart.CompilesC) {k s m w p d}
    (b : BoundedC A k s m w p d) (ok : Z.Ok C) (inj : Injective party) (x₀) : let D := gameC (toldC φ) A; let E := Env.random Oracle.law
    chanceC party F₀ Ψ (toldC φ) A ≤ (Engine.Shared.gameC (naming L _) (rules n) (telling Q Z C R φ)).chance
      (compileParts L (plainlyC party F₀ A)) + EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 +
      collision E (fun x => pure (flat T x)) (Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ D)) x₀) +
      Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) D E := by
  obtain ⟨quiet, bud, asks⟩ := askingC hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (gameC (toldC φ) A) (.random Oracle.law) inj x₀
  have d := ((((((judged_sameC party F₀ (toldC φ) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_toldC φ _ (calls_last (no_strayC party F₀ A hR hF) fun _ h => calls_last h fun _ _ => trivial))
  rw [← alone_eqC] at d
  have e := hW τ _ _ _ _ _ _ (boardC Q T L n) (env _) C (timedC Q T L n φ) _ _ _ _ bud
  have f : (boardC Q T L n).adv (env _) C (timedC Q T L n φ).onBoard (Apart.simulator 2 (aloneC party F₀ A)) =
      EngineWire.Apart.chanceC T.wider (rules n) L (telling Q Z C R φ) (lowerC party F₀ A) := by
    show (env _).Pr ((boardC Q T L n).game C (timedC Q T L n φ).onBoard _) = _
    rw [board_toldC, (Prog.Same.right _ fun s => play_toldC φ s hN _
      ((hS τ _ _ _ rounds (heardC Q T L n) T.suite _ 2 0).1 _ false (fun _ => false) quiet _) _ inv_beginC).pr _, ← whole_toldC]
    exact env_timely (T := T) _
  have g := EngineWire.Apart.compiles_endingC (rest Q Z C R) (fun a _ => pure (decide (φ a))) hE (rules n) T.engine T.wider L _ _ (setup_ok ok)
    (rules_ok n) JoinedReal.blind _ asks
  have u : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 :=
    figure τ rounds T.suite _ _ _ (card_octets 32) (card_octets 64) (card_octets 64) le_rfl (Nat.le_of_ble_eq_true rfl) b.caps.1 le_rfl
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c k₁ k₂ P₁ P₂ P₃ N u u' s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ = P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (u₁ : u ≤ u') : r ≤ N + g + u' + (s + 256 * m) / t + c + k₁ + k₂ := by
    rw [add_div]; linarith
  intro D E
  rw [← t]
  exact sum a d e f g u
end MoulinUnaided.Active
