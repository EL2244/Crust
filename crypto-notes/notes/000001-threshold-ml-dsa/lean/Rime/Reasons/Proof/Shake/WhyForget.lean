import Rime.Proof.Core.Cut
import Rime.Proof.Game.Face
import Rime.Proof.Game.LiftTree
import Rime.Reasons.Statement.Shake.Claims
import Rime.Witness.Shake
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Model.Hosted
open Shared.Games.Roster.Core (val_cut)
open Rime.Reasons (Why)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {σ D α : Type} (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
  (τ : Tell ρ W σ C.L D)

theorem hosts : Host := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
theorem countable (L : ℕ) (z : Hash) : Countable (Ans L z) := by cases z <;> infer_instance
def firstPart {L : ℕ} : (y : Hash ⊕ Move ρ W σ) → Replies ρ W σ L D y → Shake.Replies ρ W σ L y | .inl _, r => r | .inr _, r => r.1
theorem forget_eq {L : ℕ} (A : Model.Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ L) α) (vk) :
    forget D A vk = (A vk).via fun y => .ask y fun r => .ret (firstPart y r) :=
  congrArg (Prog.via · (A vk)) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem fixed_first (g : (z : Hash) → Ans C.L z) (y) (s) :
    fixed g ((fun r => (firstPart y r.1, r.2)) <$> host x C S τ y s) = fixed g (Shake.host x C S y s) := by
  rcases y with o | y
  · rfl
  · show fixed g (_ <$> answer x C S τ y s) = fixed g (Shake.answer x C S y s)
    rw [answer, fixed_map, fixed_bind, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_pure _)
    rw [fixed_map, PMF.map_comp]
    exact PMF.map_const _ r
theorem forget_on (last : α → State ρ W σ → Code C.L Bool) (A : Model.Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ C.L) α) :
    (Game.on (law C.L) (opening C S) (host x C S τ) last).chance (forget D A) =
      (Game.on (law C.L) (opening C S) (Shake.host x C S) last).chance A := by
  have := countable C.L
  have same (g : (z : Hash) → Ans C.L z) : fixed g (play (opening C S) (host x C S τ) last (forget D A)) true =
      fixed g (play (opening C S) (Shake.host x C S) last A) true := by
    have e : play (opening C S) (host x C S τ) last (forget D A) =
        play (opening C S) (fun y s => (fun r => (firstPart y r.1, r.2)) <$> host x C S τ y s) last A := by
      simp only [play, forget_eq]
      exact congrArg _ (funext fun y => congrArg (· >>= _) (Small.serve_renamed id firstPart (host x C S τ) (A y.1) y.2))
    rw [e, Sim.fixed_play rfl (fixed_first x C S τ g) fun _ _ => rfl, Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl]
  rw [chance_on, chance_on, le_antisymm (Sim.lazy_mono _ fun g => (same g).le) (Sim.lazy_mono _ fun g => (same g).ge)]
theorem forget_tallied {L : ℕ} (A : Model.Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ L) α) :
    (fun vk => (forget D A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0) =
      forget D fun vk => (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0 := funext fun vk => by
  rw [forget_eq, forget_eq]
  generalize A vk = p, 0 = n
  induction p generalizing n with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => exact congrArg (Prog.ask y) (funext fun r => ih _ _)
theorem forgets : Forgets := fun _ _ _ C S _ τ x _ _ _ A =>
  ⟨forget_on x C S τ _ A, by rw [printed, forget_tallied]; exact forget_on x C S τ _ _⟩
theorem forget_calls {L : ℕ} (c : Hash ⊕ Move ρ W σ → Bool) {A : Model.Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ L) α} {vk n}
    (h : Law.Calls c (A vk) n) : Law.Calls c (forget D A vk) n := by
  rw [forget_eq]
  exact one_mul n ▸ Hop.calls_via (k := 1) h fun y => ⟨(one_mul _).ge, fun _ => trivial⟩
theorem printed_le (k : Counts) (least weak) (d) (A : Player ρ W σ C.L D (Output ρ W σ)) :
    printed x C S τ k least weak A ≤ (game x C S τ k least weak).chance (capped k d A) := by
  have e : (game x C S τ k least weak).chance (capped k d A) =
      (counting x C S τ k least weak).chance fun vk => (·, 0) <$> capped k d A vk := by
    unfold game counting
    rw [chance_on, chance_on]
    simp only [play, serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W σ) (n : ℕ) (s : State ρ W σ × Tab (Ans C.L)) : (counting x C S τ k least weak).fin (a, n) s =
      avg (lazy (law C.L) (final C S k least weak a s.1) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, counting, Game.on, raise_lower]
    rw [lazy_map, map_true]
  have pos : 0 ≤ (counting x C S τ k least weak).chance fun vk => (·, 0) <$> capped k d A vk := ENNReal.toReal_nonneg
  rw [e, ← ENNReal.ofReal_le_ofReal_iff pos, printed, valued, valued]
  refine avg_le_avg fun y _ => val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : State ρ W σ × Tab (Ans C.L)) e
    refine (fin a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : State ρ W σ × Tab (Ans C.L))
    refine (fin a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
theorem forget_foe {L : ℕ} (A : _root_.Quantum.Attacker (Model.Keys ρ W) (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ L) (Output ρ W σ))
    (caps : A.Caps Sum.isLeft 1 1 1 0) : ∃ F : QuantumAdversary ρ W σ L D, F.Caps Sum.isLeft 1 1 1 0 ∧ F.shadow = forget D A.shadow := by
  let one (y : Hash ⊕ Move ρ W σ) : Prog _ (Replies ρ W σ L D) (Shake.Replies ρ W σ L y) := .ask y fun r => .ret (firstPart y r)
  let up (y : Hash ⊕ Move ρ W σ) (s : Unit) := Functor.map (f := Prog _ (Replies ρ W σ L D)) (·, s) (one y)
  have ora : ∀ (x : Hash ⊕ Move ρ W σ) s, Sum.isLeft x → ∃ z, ∃ m : Replies ρ W σ L D z → Shake.Replies ρ W σ L x, Sum.isLeft z ∧
      up x s = .ask z fun r => .ret (m r, s) := fun x s c => ⟨x, firstPart x, c, rfl⟩
  have msg : ∀ (x : Hash ⊕ Move ρ W σ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (up x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨⟨A.S, A.start, fun i => tree up (fun a _ => .ret a) (A.tree i) ()⟩, ⟨caps.1, fun i =>
    tree_caps _ _ ora msg (fun _ _ => by trivial) (fun f s k => plain_kept _ ora f s 1 k) _ _ _ _ _ (caps.2 _)⟩,
    funext fun i => (tree_shadow ..).trans ?_⟩
  rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc, forget_eq]
  exact bind_pure _
theorem met : Met := fun ρ m K h few hh => by
  obtain ⟨W₀, lab, a, b, c, d, e, f⟩ := Witness.Shake.met.2.2 ρ m K h few hh
  refine ⟨W₀, lab, a, b, c, d, e, fun w hw => ⟨(f w hw).1, fun x least weak => ?_⟩⟩
  obtain ⟨A, N, caps, n, one, ⟨pos, -⟩, u⟩ := (f w hw).2 x least weak
  obtain ⟨F, caps', e⟩ := forget_foe (D := Option Why) A caps
  have one' (i) : Law.Calls Sum.isLeft (F.shadow i) 1 := e ▸ forget_calls _ (one i)
  exact ⟨F, N, caps', fun i => e ▸ forget_calls _ (n i), one', ⟨pos, (tools.meets _ _ _ _ _).1 _ 1 one'⟩,
    e ▸ u.trans_eq (forgets ρ _ _ _ _ _ _ x _ least weak A.shadow).1.symm⟩
end Rime.Shake.Reasons
