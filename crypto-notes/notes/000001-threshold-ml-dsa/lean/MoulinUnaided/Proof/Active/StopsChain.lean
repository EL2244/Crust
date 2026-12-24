import MoulinUnaided.Proof.Active.Top
import MoulinUnaided.Proof.Active.Counts
/-! # The chain of the reduction, for a goal that reads the adversary's output alone -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (lay : Moulin.Engine.Task G → Layout G)
/-- The later game with another last step. -/
def ending : After K.face α := { K.after lay with last := fun a w => l a w.1 }
theorem face_eq : ({ K with last := l } : Rest G α).face = K.face := by
  delta Engine.Rest.face Engine.Rest.Reply Engine.Rest.Reply.match_1; rfl
theorem after_heq : HEq (({ K with last := l } : Rest G α).after lay) (ending K l lay) := by
  delta ending Engine.Rest.after Engine.Rest.functionality Engine.Rest.functionality.match_1 Engine.Rest.face Engine.Rest.Reply
    Engine.Rest.Reply.match_1; rfl
def Compiled (ρ : Rules G) {Γ : Suite G} (Φ : Wider Γ) (L : Limits) (n q : ℕ) {F : Face G} (P : After F α) : Prop := ∀ A : Cutter F Γ α, Asks A n q →
  chance Φ ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compileParts L (guarded Φ A)) + guesses Γ n q + 256 * n / Fintype.card Γ.Tag
theorem compiles_ending (hE : Compiles) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (n q) (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) :
    Compiled ρ Φ L n q (ending K l ρ.lay) := by
  have move {F F' : Face G} (e : F = F') {P : After F α} {P' : After F' α} (e' : HEq P P') (h : Compiled ρ Φ L n q P) : Compiled ρ Φ L n q P' := by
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

def told : Goal (heard Q T L n).onBoard (Forgery τ) := fun a _ => pure (φ a)
variable (Q T L n) in
def timed : LogGoal (heard Q T L n) (Forgery τ) := fun a _ => timely (pure (φ a))
variable (Q Z C R) in
/-- The later game that ends in this goal. -/
abbrev telling := EngineWire.Apart.ending (rest Q Z C R) (fun a _ => pure (decide (φ a))) layout
theorem calls_last {Q α β γ : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {g : α → Prog Q R γ}
    (h : (p >>= f).Calls o 0) (e : ∀ a, (f a).Calls o 0 → (g a).Calls o 0) : (p >>= g).Calls o 0 := by
  induction p with
  | ret a => exact e a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem right_told (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ)) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (timed Q T L n φ)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (board Q T L n) C (logged (told φ)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show timed Q T L n φ = fun a w => logged (told φ) a w >>= _ from rfl, read_then (τ := τ), ← read_serve (τ := τ), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (board Q T L n) C (logged (told φ)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Right T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl
theorem split_told (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ))
    (hB : (readGame (board Q T L n) C (logged (told φ)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart ((readGame (board Q T L n) C (logged (told φ)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (timed Q T L n φ)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())) := by
  rw [env_pr, left_eq, right_told]
  generalize readGame (board Q T L n) C (logged (told φ)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [EngineWire.Apart.Sides.init], fun _ _ => False.elim, id,
    fun _ _ => rfl, fun _ _ => rfl⟩ _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
theorem play_told (s : Crs (Z.setup C R)) (hN : NoName) (p : Prog (Move (heard Q T L n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0)
    (u) (hu : Inv u) : (p.serve (board Q T L n).answer (raised s u) >>= fun r => timely (pure (φ r.1))).Same
      (p.serve (descend s) u >>= fun r => timely (pure (φ r.1))) := by
  induction p generalizing u with
  | ret a => exact .refl _
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b (hp b) u hu
  | ask x f ih =>
    have m : streams x = false := by have := hp.1; cases e : streams x <;> simp_all
    obtain ⟨p, h1, h2, h3⟩ := move s hN x m hu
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
theorem board_told (B : Adversary (heard Q T L n).onBoard (Forgery τ)) :
    (board Q T L n).game C (timed Q T L n φ).onBoard B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q T L n).answer (raised s (begin Q T L n)) >>= fun r => timely (pure (φ r.1)) := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  rw [show (timed Q T L n φ).onBoard = fun a _ => timely (pure (φ a)) from rfl, e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
theorem whole_told (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ)) :
    timely ((EngineWire.Named.game T.wider (rules n) L (telling Q Z C R φ) (lowered B)).via widen) = EngineWire.constants >>= fun s =>
    (Apart.simulator 2 B (input C)).serve (descend s) (begin Q T L n) >>= fun r => timely (pure (φ r.1)) := by
  have host (s : Crs (Z.setup C R)) : EngineWire.Named.host (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) T.wider (rules n) L s
      (telling Q Z C R φ) = EngineWire.Named.host T.wider (rules n) L s (after Q Z C R) := by
    have : EngineWire.Named.atop (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) (Γ := T.engine) (telling Q Z C R φ) =
        EngineWire.Named.atop (after Q Z C R) := funext₂ fun x _ => by rcases x with (_ | _ | _) | _ <;> rfl
    refine funext₂ fun x _ => ?_
    cases x
    exacts [by rw [EngineWire.Named.host, this]; rfl, rfl]
  rw [EngineWire.Named.game, timely]
  erw [via_bind, constants_via, LawfulMonad.bind_assoc]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  rw [host]
  show Prog.via _ ((lowered B (((), fun i => if i ∈ C then some .init else none), s)).serve
    (EngineWire.Named.host T.wider (rules n) L s (after Q Z C R)) (begin Q T L n).2 >>= fun r => pure (decide (φ r.1) = true)) >>= _ = _
  erw [via_bind, via_serve, funext₂ (host_widen s)]
  simp only [decide_eq_true_eq, via_pure]
  rw [lowered]
  erw [serve_map, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
  rfl
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ))
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] game Crossed.terms Crossed.faults compileParts Crossed.judged Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr alone declaring in
/-- The chance of the goal, down to the engine's network. -/
theorem told_le [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (hK : Crossed.Claim) (hR : Readers)
    (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hN : NoName) (hS : Apart.SameCalls) (hE : EngineWire.Apart.Compiles) {k s m w p d}
    (b : Bounded A k s m w p d) (ok : Z.Ok C) (inj : Injective party) (x₀) : let D := game (told φ) A; let E := Env.random Oracle.law
    chance party F₀ Ψ (told φ) A ≤ (Engine.Shared.game (naming L _) (rules n) (telling Q Z C R φ)).chance
      (compileParts L (plainly party F₀ A)) + EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 +
      collision E (fun x => pure (flat T x)) (Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ D)) x₀) +
      Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) D E := by
  obtain ⟨quiet, bud, asks⟩ := asking hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game (told φ) A) (.random Oracle.law) inj x₀
  have d := ((((((judged_same party F₀ (told φ) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_told φ _ (calls_last (no_stray party F₀ A hR hF) fun _ h => calls_last h fun _ _ => trivial))
  rw [← alone_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (timed Q T L n φ) _ _ _ _ bud
  have f : (board Q T L n).adv (env _) C (timed Q T L n φ).onBoard (Apart.simulator 2 (alone party F₀ A)) =
      EngineWire.Apart.chance T.wider (rules n) L (telling Q Z C R φ) (lower party F₀ A) := by
    show (env _).Pr ((board Q T L n).game C (timed Q T L n φ).onBoard _) = _
    rw [board_told, (Prog.Same.right _ fun s => play_told φ s hN _
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite _ 2 0).1 _ false (fun _ => false) quiet _) _ inv_begin).pr _, ← whole_told]
    exact env_timely (T := T) _
  have g := EngineWire.Apart.compiles_ending (rest Q Z C R) (fun a _ => pure (decide (φ a))) hE (rules n) T.engine T.wider L _ _ (setup_ok ok)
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
