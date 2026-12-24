import Ml87.Glaze.Joined.Proof.Pool.SimScoreKeep
-- A copy of `Glaze.Joined.Proof.Pool.SimScoreRun` at the constants of ML-DSA-87.
/-! # The step Score: two first runs side by side, and the second run of the simulator -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {σ τ : Type} (C : Finset (Party Γ.ρ)) (S : Finset (Party Γ.ρ)) (B : Order Γ) (id : Sid) (b : ℕ) (picks : Block Γ Dig) (c : Late Γ)

/-- One attempt on both sides: one challenge and one score. -/
def Pass (n : Fin B.K) (x y : Option (Dig × Chal) × Score) (a : Cells Γ) : Prop :=
  y = x ∧ ∃ ch, Fixed (pick (picks n)) ch a.1 ∧ if Fit ch then x.1 = some (picks n, ch) ∧ a.2 (id, B.number b n) ≠ none else x = (none, 0)
/-- The host reads the oracles from the cells, and answers a score by `f` of the shares plus a draw. -/
structure Serves (h : (x : Op Γ) → σ → PMF (x.Ans × σ)) (e : Cells Γ → σ) (f : Fin B.K → (Party Γ.ρ → Score) → Score)
    (μ : Fin B.K → Chal → PMF ℤ) : Prop where
  read : ∀ {α : Type} (p : Reads Γ α) T u, lawWith h (p.via asOp) (e (T, u)) = (lawWith (ro laws) p T).map fun r => (r.1, e (r.2, u))
  score : ∀ (n : Fin B.K) ch a, lawWith h (op (.score id S B (B.number b n) ch)) (e a) =
    (dealt C c (id, B.number b n) a.2).bind fun u => (μ n ch).map fun x : ℤ => (f n u.1 + x, e (a.1, u.2))
variable {C S B id b picks c} {h : (x : Op Γ) → σ → PMF (x.Ans × σ)} {h' : (x : Op Γ) → τ → PMF (x.Ans × τ)} {e : Cells Γ → σ}
  {e' : Cells Γ → τ} {f μ}
theorem Pass.mono {n x y a a'} (le : Later B id b a a') (p : Pass B id b picks n x y a) : Pass B id b picks n x y a' :=
  ⟨p.1, p.2.imp fun ch z => ⟨z.1.mono le.1, by
    have := z.2
    split_ifs at this ⊢
    exacts [⟨this.1, (le.2.1.eq this.2).trans_ne this.2⟩, this]⟩⟩
theorem coupled_pass (H : Serves C S B id b c h e f μ) (H' : Serves C S B id b c h' e' f μ) (n : Fin B.K) (a : Cells Γ) :
    Coupled (fun r r' => ∃ a', r.2 = e a' ∧ r'.2 = e' a' ∧ Later B id b a a' ∧ Pass B id b picks n r.1 r'.1 a') 1 0
      (lawWith h (pass S B id b picks n) (e a)) (lawWith h' (pass S B id b picks n) (e' a)) := by
  rw [pass, lawWith_seq, lawWith_seq, H.read _ a.1 a.2, H'.read _ a.1 a.2, PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_self _) ?_
  rintro ⟨ch, T⟩ _ ⟨rfl, hr⟩
  obtain ⟨g, fix⟩ := replay laws (Sure.map _ (sure_hashing _)).out a.1 _ hr
  simp only [Function.comp]
  split_ifs with fit
  swap
  · exact Coupled.pure ⟨(T, a.2), rfl, rfl, ⟨g, .refl _, fun _ _ => rfl⟩, rfl, ch, fix, by rw [if_neg fit]⟩
  simp only [lawWith_map, H.score, H'.score, PMF.map_bind, PMF.map_comp]
  refine Coupled.bind' (coupled_self _) ?_
  rintro u _ ⟨rfl, hu⟩
  refine coupled_maps _ fun x _ => ⟨(T, u.2), rfl, rfl, ⟨g, (ro_grows hu).1, fun y hy => ?_⟩, rfl, ch, fix, ?_⟩
  · rw [(mem_ro _ hu).1]; simp [update_of_ne, hy n]
  · rw [if_pos fit]; exact ⟨rfl, (ro_grows hu).2.trans_ne nofun⟩
theorem coupled_scoring (H : Serves C S B id b c h e f μ) (H' : Serves C S B id b c h' e' f μ) (a : Cells Γ) :
    Coupled (fun r r' => ∃ a', r.2 = e a' ∧ r'.2 = e' a' ∧ Later B id b a a' ∧ ∀ n, Pass B id b picks n (r.1 n) (r'.1 n) a') 1 0
      (lawWith h (each B.K fun n => pass S B id b picks n) (e a)) (lawWith h' (each B.K fun n => pass S B id b picks n) (e' a)) :=
  coupled_loop e e' Later.refl Later.trans (P := Pass B id b picks) (fun _ _ _ _ _ => Pass.mono) (coupled_pass H H') a
/-- The second run reads what the tables hold, and takes each score from the first run. -/
theorem replay_scoring {w : σ} {a : Cells Γ} {x y : Fin B.K → Option (Dig × Chal) × Score} (out : ∀ n, Pass B id b picks n (x n) (y n) a)
    (read : ∀ {α : Type} (p : Reads Γ α) z, Fixed p z a.1 → lawWith h (p.via asOp) w = .pure (z, w))
    (score : ∀ (n : Fin B.K) ch, lawWith h (op (.score id S B (B.number b n) ch)) w = .pure ((x n).2, w)) :
    lawWith h (each B.K fun n => pass S B id b picks n) w = .pure (x, w) := lawWith_each_pure fun n => by
  obtain ⟨-, ch, fix, z⟩ := out n
  rw [pass, lawWith_seq, read _ _ fix, PMF.pure_bind]
  split_ifs at z ⊢
  · rw [lawWith_map, score, PMF.pure_map, ← z.1]
  · rw [z]; rfl

end Glaze.Game.Joined.Hybrid
