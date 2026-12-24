import Flurry.Proof.LawCalls
import Flurry.Model.Proof.Setup.Own
import Common.Ladder.Pruned
/-! # Signatures and decapsulations, and the step to the published SelfTargetMSIS -/
noncomputable section
open Common
namespace Flurry
open Finset Strong
namespace Setup
theorem fewOwnCalls : FewOwnCalls := fun _ _ _ _ S _ _ _ _ _ mv =>
  own_calls S fun i => (mv i).1.of_le fun x => by cases x <;> simp [Move.signsOne, Move.isHash]
variable {B : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target} {n : ℕ}
theorem le_published (h : ∀ a t, Law.Calls (fun _ => true) (B a t) n) : World.rom.stmsis65 B ≤ published B n :=
  (Ladder.pruned B n h).1.trans_eq (congrArg (· + Ladder.oracleLoss n) (Ladder.pruneIsIdle B))
set_option exponentiation.threshold 400 in
theorem priced (h : ∀ a t, Law.Calls (fun _ => true) (B a t) n) (l : n + 7 ≤ 2 ^ 128) : Priced B n := by
  have one {α : Type} {p : P α} {k} (hp : Law.Calls (fun _ => true) p k) (T) :
      Law.Calls (fun _ => true) (p.serve Ladder.merged T) k :=
    Law.calls_mono (Sampled.serve_calls_law (a := 1) (b := 0) (n := 0) (m := fun _ => true)
      (fun x T => (Ladder.merged_calls x T).law) hp (Prog.Calls.none p 0) T) (by omega)
  refine ⟨?_, fun A t => Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add (one (h _ _) _) fun _ =>
    calls_add (b := 0) (one (Ladder.challengeOf_calls _ _).law _) fun _ => trivial) (by omega)⟩
  have e : (n : ℝ) + 7 ≤ 2 ^ 128 := by exact_mod_cast l
  have z : (0 : ℝ) ≤ n := n.cast_nonneg
  calc Ladder.oracleLoss n ≤ (2 ^ 128 - 5) ^ 2 / 2 ^ 384 + (2 ^ 128 - 4) / 2 ^ 400 := by
        unfold Ladder.oracleLoss; gcongr <;> linarith
    _ ≤ 1 / 2 ^ 128 := by norm_num
theorem publishedWith {key : KeySolver} {sis : SisSolver} {ε : ℝ} (h : FiguresWith key sis ε)
    (hs : @sis = @Strong.toSis ∨ ∃ f : Sampler, f.Near (1 / 2 ^ 512) ∧ @sis = @toSisBy f) : PublishedWith key sis ε := by
  intro N T U C hc ht hn G I _ K S qI ap bd w q qS qD v 𝒜 mv hq cap a b d
  obtain ⟨-, -, k, l⟩ := fullCalls G I K S qI w q qS qD v 𝒜 (show 0 < N by omega) bd mv hq
  have k τ a t : Law.Calls (fun _ => true) (sis (toIdeal S 𝒜) τ a t) (q + 2 * (qI + 1) * N ^ 2 * (qS + 2) + 7 * w + 6 * qS) := by
    rcases hs with rfl | ⟨f, near, rfl⟩
    exacts [(k 0 0 τ a t).2.1, ((k 0 0 τ a t).2.2.2.2.2 f _ near).1]
  refine ⟨(h N T U C hc ht hn I K S qI ap bd w q qS qD v 𝒜 mv hq cap a b d).trans ?_, fun τ => priced (k τ) (l.trans cap)⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => add_le_add le_rfl (le_published (k τ))) (by norm_num))) le_rfl
theorem published_of (h1 : Figures) (h2 : GridFigures) (h3 : SamplerFigures) : Published :=
  ⟨publishedWith h1 (.inl rfl), fun Γ g => ⟨publishedWith (h2 Γ g) (.inl rfl),
    fun f near => publishedWith (h3 Γ g f near).1 (.inr ⟨f, near, rfl⟩)⟩⟩
end Setup
namespace OneTarget
open Setup
theorem publishedWith {key : KeySolver} {sis : OneSolver} (h : FiguresWith key sis) {f : Sampler} {ε : ℝ} (near : f.Near ε)
    (hs : @sis = @toSis ∨ @sis = @toSisBy f) : PublishedWith key sis := by
  intro N T U C hc ht hn G I _ K S qI ap bd w q qS qD v 𝒜 mv hq cap a b d u
  have N0 : 0 < G.N := show 0 < N by omega
  have k a t : Law.Calls (fun _ => true) (sis (toIdeal S 𝒜) a t) (q + 2 * (qI + 1) * N ^ 2 * (qS + 2) + 7 * w + 6 * qS) :=
    Law.calls_mono ((fullCalls G I K S qI w q qS qD v 𝒜 N0 bd mv hq f ε near a t).2 _ (by
      rcases hs with rfl | rfl <;> simp)) (Nat.add_right_comm ..).le
  refine ⟨(h N T U C hc ht hn I K S qI ap bd w q qS qD v 𝒜 mv hq cap a b d u).trans ?_,
    priced k ((Setup.fullCalls G I K S qI w q qS qD v 𝒜 N0 bd mv hq).2.2.2.trans cap)⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_published k)) (by norm_num))) le_rfl
theorem published_of (h1 : Figures) (h2 : GridFigures) (h3 : SamplerFigures) : Published :=
  have same : Sampler.Near (fun _ χ => χ) 0 := fun _ _ => ⟨by simp [statDist], le_rfl⟩
  have h1' : FiguresWith (toKey 25.28 6 25.2 5.6) toSis := fun N T U C a b c I _ K S qI ap bd w q qS qD v 𝒜 mv hq d e f g u => by
    rw [outer, one_mul]; exact h1 N T U C a b c I K S qI ap bd w q qS qD v 𝒜 mv hq d e f g u
  ⟨publishedWith h1' same (.inl rfl), fun Γ g => ⟨publishedWith (h2 Γ g) same (.inl rfl),
    fun f near => publishedWith (h3 Γ g f near).1 near (.inr rfl)⟩⟩
end OneTarget
end Flurry
