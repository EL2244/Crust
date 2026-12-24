import Refine.Graupel.Statement.RawRelease
import Refine.Graupel.RawGame
import Refine.Graupel.Release
/-! # The crate graupel: the bound at a true release against an adversary that reads the bytes of the hashes -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Raw
open Classical Finset Common Common.Threshold _root_.Graupel MeasureTheory
open Graupel.Proof.Whole (Costs costs_call costs_map costs_le costs_serve)
variable {L : ℕ} (D : Deployment) (C : Finset Party) (A : Attacker D L)

/-- The model's game at a true release, with the calls for bytes passed on. -/
def released : Prog Calls (Replies L) Prop := up (scheme D.F D.T D.N).setup >>= fun d =>
  (relayed D A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (lift (Release.answer D.F D.T D.N))
    (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩, []) >>= fun r => up (Release.goal D.F D.T D.N r.2.2 r.1 r.2.1)
/-- The model's game at a true release. -/
abbrev game (B : Adversary D.F D.T D.N) := Release.play D.F D.T D.N C B >>= fun r => Release.goal D.F D.T D.N r.2.2 r.1 r.2.1
theorem released_bytes (g : Point → Block L) :
    game D C (D.relay fun v => (A v).via (answered g)) = (released D C A).via (answered g) := by
  simp only [released, via_bind, up_answered, game, Release.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [← serve_answered]
  unfold relayed Deployment.relay
  rw [via_map, serve_answered]
  rfl
theorem released_table : game D C (D.relay (behind D A)) = aside (held D.σ L) ((released D C A).via (plain L)) := by
  have e {α : Type} (p : Prog Oracle Oracle.Ans α) : (up p).via (plain L) = up p := up_via (fun _ => rfl) p
  simp only [released, via_bind, e, aside_first, aside_last, game, Release.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [relay_behind, aside_lift]
  rw [moved (h := lift (Release.answer D.F D.T D.N)) (a' := plain L) ?_]
  · rfl
  rintro (x | y) s
  · rw [plainMoves, serve_call, lift, lift, e]
  · rw [plainMoves, serve_via, lift, via_map, via_call, ← via_self (plain L (.inr y)), ← serve_still, via_self]
    exact congrArg (fun h => Prog.serve h _ s) (funext fun c => funext fun s => by cases c <;> rfl)
variable {D A} {qH M : ℕ}
theorem asks_released (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) :
    Asks (released D C A) (qH + 2 ^ 14 * (M + 1)) := by
  refine Costs.calls (w := fun _ => 1) (costs_le (n := 3) (m := 1 * qH + 8960 * M + 4) (costs_up ?_) (fun d => costs_le
    (costs_serve (fun c s => ?_) (costs_relayed 1 8960 h _) _) (fun r => costs_up ?_) le_rfl) (by omega)) fun _ => le_rfl
  · exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  · rcases c with x | y; exacts [costs_up (costs_map (costs_answer x s.1)), costs_map (costs_call _ le_rfl)]
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem unforgeable_at_release : UnforgeableAtRelease := fun D L C ε A qH M hL hC hε hE hA => by
  let G := (released D C A).via (reading D.σ L)
  have : IsProbabilityMeasure (drawn L) := by unfold drawn; infer_instance
  refine ⟨fun r => (Env.fixed r).Pr G, Integrable.of_bound (Tables.measurable_pr G).aestronglyMeasurable 1 (.of_forall fun r => ?_),
    fun r => ((Main.carried_at_release D C _).1 _).trans_eq ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · let a : Bytes' L | .inl z => table D.σ r z | .inr x => r (.inr x)
    simp only [Env.Pr, Env.law_fixed, G]
    rw [show _ >>= _ = _ from released_bytes D C A _, fixed_via (table D.σ r) _ a (by rintro (z | x) <;> rfl), fixed_via r _ a ?_]
    rintro (z | x)
    · rw [reading, Witness.fixed_bind]
      refine (PMF.pure_bind ..).trans ?_
      rw [Witness.fixed_bind, fixed_each r _ _ (fun k => r (.inr (spot z k))) fun _ => rfl, PMF.pure_bind]
      rfl
    · rfl
  · have s := (step D.σ L ((fun a => decide a) <$> released D C A) _ hL (Law.calls_map.2 (asks_released C hA))).1
    rw [via_map, via_map, aside_map, lazy_map, lazy_map, decided, decided, ← released_table] at s
    have b := _root_.Graupel.unforgeable_at_release D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE (bounded hA)
    rw [drawn, Tables.integral_pr]
    simp only [Release.forge, Env.Pr, Env.law_random] at b ⊢
    linarith [(abs_le.1 s).2]
end Refine.Graupel.Raw
