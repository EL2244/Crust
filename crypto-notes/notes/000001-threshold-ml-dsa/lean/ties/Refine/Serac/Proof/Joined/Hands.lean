import Refine.Serac.Proof.Joined.Sim
/-! # The state after a turn is one that the engine reaches -/
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Result Rust Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine (run.Run)
variable {α : Type} {aes : Cipher} {r r' : run.Run} {x : Party}

theorem Goes.engaged [serac.Ext] {t : Turn α} {Q e} (g : Goes aes t r x Q) (h : t r = some (e, r')) : Engaged aes r' := by
  obtain ⟨_, _, y, a, S, -⟩ := g
  cases a.symm.trans h; exact ⟨y, S.reached, S.runs⟩
theorem hands_ok [X : serac.Ext] (W : Words64) (A : Aes inferInstance aes) (L : Aligns inferInstance) {k} (hk : Either k) (h : Between aes r x) (b : Slice U8)
    {T T'} (wet : ¬ Dry aes k r b T') (go : ∀ s y, Sim aes s y → Took x y → ∀ t, T s t → Engaged aes t) : Hands aes k r b T := fun _ _ e t => by
  obtain ⟨o, s, e', m⟩ := take_ok W A L hk h b fun d => wet (.inl ⟨x, h.runs, d⟩)
  cases Result.ok_injective (e.symm.trans e')
  obtain ⟨y, S, tk⟩ := m rfl
  exact go _ y S tk _ t

end Refine.Serac.Proof.Joined
