import Gyre.Async.ReadsOn.Quantum.Statement
import Gyre.Async.ReadsOn.Proof
import Gyre.Async.Quantum.Seeded
noncomputable section
namespace Gyre.Async.ReadsOn.Quantum
open Common Gyre.Async.Quantum
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem close_mono {p : Game.Setup L} {a x e} {l l' r : ℝ} (h : Rule.Close p a x e l r) (k : l' ≤ l) : Rule.Close p a x e l' r :=
  ⟨h.1, (Real.sqrt_le_sqrt (by linarith)).trans h.2⟩
section
open _root_.Quantum Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Seeded Classical
theorem enters : Enters L := by
  intro p H Ex S A last
  obtain ⟨_, g, ⟨n, st⟩, all, -⟩ : ∃ x, (whole' A).ChanceIn Rule.oracle (fun _ => Common.unif Common.Out) (fun 𝒜 => ofCoins (run p H Ex S 𝒜 last)) x :=
    Hosted.enters (k := 0) (.coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ =>
      .base _ _ _ _ (pointwise_pure _ (Ideal.keeps_state p H _ _ _ _))) _ _
  let host : (x : Call₂ (V L) ⊕ Omega) → Public × g.σ → Prog Bytes (fun _ => Common.Out) (Reply x × Public × g.σ)
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> g.host x s.2
    | .inr ω, s => .ret (s.1.2.1 ω, s)
  have go (u) (z : Prog (Call₂ (V L) ⊕ Omega) Reply Forgery) : ∀ s, z.serve host (u, s) =
      (fun r => (r.1, u, r.2)) <$> (drop u.2.1 z).serve g.host s := by
    induction z with
    | ret a => exact fun _ => rfl
    | draw μ f ih => exact fun s => congrArg (Prog.draw μ) (funext fun b => ih b s)
    | ask x f ih =>
      intro s
      rcases x with x | ω
      · show (_ <$> g.host x s) >>= _ = _ <$> (g.host x s >>= _)
        rw [bind_map_left, _root_.map_bind]
        exact bind_congr fun r => ih r.1 r.2
      · exact ih _ s
  refine ⟨_, ⟨Public × g.σ, (fun y => ((y.1.1, y.1.2.2), y)) <$> g.first, host, fun f s => g.last f s.2⟩, ⟨n, ?_⟩, fun c => ?_, rfl⟩
  · rintro (x | ω) s hx
    · obtain ⟨f, hf, e⟩ := st x s.2 ((oracle_inl x).trans hx)
      exact ⟨f, hf, by simp only [host, e, Functor.map_map]⟩
    · exact ⟨.ret (s.1.2.1 ω), trivial, rfl⟩
  · rw [all]
    simp only [_root_.Quantum.Game.chance, bind_map_left, go, coins_seeded]
end
theorem whole_of (u : Seeded.Whole L) : Whole L := ⟨enters, fun p X Ex A j q d h a passes a₁ a₂ a₃ a₄ η e =>
  let ⟨B, c, s, y⟩ := u.2.2.2.2 p X.out Ex A j q d h a passes a₁ a₂ a₃ a₄ η e
  ⟨B, c, s, y.mono fun S b => have t := step_all p Ex S (Claim.seeded c)
    ⟨close_mono (b.1 _ (.tail _ (.head _))) (sub_le_iff_le_add.2 ((t.1 _).1 ▸ (t.2 X).1)), close_mono b.2 (sub_le_iff_le_add.2 ((t.1 _).2 ▸ (t.2 X).2))⟩⟩⟩
end Gyre.Async.ReadsOn.Quantum
