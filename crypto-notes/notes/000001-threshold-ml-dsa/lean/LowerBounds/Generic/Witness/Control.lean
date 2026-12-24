import LowerBounds.Generic.Proof.Signer
/-! # Controls: the game can be won, and the log counts

Where the verifier accepts a fixed pair under every key, a forger that asks nothing wins surely. A forger that first asks
an honest party for its message never wins, under any scheme. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-- A forger that asks nothing and outputs a fixed pair. -/
def idle (C : Finset (Fin ρ.N)) (σ : S.Γ.Sig) : Forger ρ E := ⟨C, fun _ => pure ([], σ)⟩
/-- A forger that first asks party `i` for the message. -/
def echo (C : Finset (Fin ρ.N)) (i : Fin ρ.N) (σ : S.Γ.Sig) : Forger ρ E :=
  ⟨C, fun _ => call (R := fun _ => Fin ρ.m → ZMod E.P) (i, ([] : Bytes)) >>= fun _ => pure ([], σ)⟩

/-- The game can be won. -/
theorem won (C : Finset (Fin ρ.N)) (σ : S.Γ.Sig) (h : ∀ pk, S.Γ.verify pk [] σ = pure True) :
    law (game ρ E (idle ρ E C σ)) = PMF.pure True := by
  simp only [game, idle, serve_pure, prog_pure_bind, h, law_bind, law_sample, law_pure]
  simp [PMF.bind_const]

/-- The log counts. -/
theorem lost (C : Finset (Fin ρ.N)) (i : Fin ρ.N) (hi : i ∉ C) (σ : S.Γ.Sig) :
    law (game ρ E (echo ρ E C i σ)) = PMF.pure False := by
  simp only [game, echo, Common.serve_seq, Common.serve_call, answer, if_neg hi, serve_pure, prog_pure_bind, law_bind,
    law_sample, law_pure, prog_bind_map, prog_bind_assoc]
  simp [PMF.bind_const]

/-- A scheme whose verifier accepts everything, so that the premise of `won` can be met by a hedged signer. -/
def lax : Signer where
  Γ := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  Coins := Unit
  rep _ msg := msg
  signMu _ _ _ := some ()

theorem lax_hedged : lax.Hedged ∧ ∀ pk, lax.Γ.verify pk [] () = pure True :=
  ⟨fun _ _ _ => (law_pure _).trans (PMF.map_const _ _).symm, fun _ => rfl⟩

end LowerBounds.Generic
