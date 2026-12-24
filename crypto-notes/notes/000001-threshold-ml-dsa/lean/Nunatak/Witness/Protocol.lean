import Nunatak.Statement.Protocol
import Nunatak.Witness.Play
/-! # The protocol game can be won -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (fixedHash law)

/-- The protocol game can be won (by a forger with no bound on its work and no request). -/
theorem winnable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (M : EtaMac) (strong : Bool) (c : Corruption) :
    ∃ B : Forger (.plain H E) M, B.Requests 0 ∧ (World.plain H E).Pr (game _ M strong c B) = 1 := by
  refine ⟨⟨Key, fun pk => pure (0, pk), fun pk => pure ([], Nunatak.Witness.forgery H pk)⟩, fun _ => trivial, ?_⟩
  change (law (game (.plain H E) M strong c _) True).toReal = 1
  suffices e : law (game (.plain H E) M strong c ⟨Key, fun pk => pure (0, pk), fun pk => pure ([], Nunatak.Witness.forgery H pk)⟩) True = 1 by
    rw [e, ENNReal.toReal_one]
  have e0 : law (game (.plain H E) M strong c ⟨Key, fun pk => pure (0, pk), fun pk => pure ([], Nunatak.Witness.forgery H pk)⟩) =
      (law ((World.plain H E).matrix : Gyre.Online.Closed (Rho × Mat))).bind fun a => Stock.key.bind fun s =>
        law ((accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] (Nunatak.Witness.forgery H (a, image a.2 s)) >>= fun r =>
          pure (r ∧ if strong then (([] : Bytes), some (Nunatak.Witness.forgery H (a, image a.2 s))) ∉ ([] : Log)
            else ([] : Bytes) ∉ ([] : Log).map Prod.fst)) : Gyre.Online.Closed Prop) := by
    refine (Gyre.Online.law_bind _ _).trans (congrArg _ (funext fun a => ?_))
    refine (Gyre.Online.law_bind _ _).trans ?_
    congr 1
    exact Gyre.Online.law_sample _
  rw [e0, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
  rw [mean_bind]
  refine (mean_congr _ fun s hs => ?_).trans (mean_const _ 1)
  have hs' : Gyre.Online.Short s := Stock.key_short hs
  rw [mean_ind_true]
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H a hs' []
  have hf : accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] (Nunatak.Witness.forgery H (a, image a.2 s)) = pure True :=
    epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] σ = pure True) ⟨σ, hσ⟩
  rw [hf]
  change law (pure _ : Gyre.Online.Closed Prop) True = 1
  rw [Gyre.Online.law_pure]
  cases strong <;> simp
end Nunatak.Protocol.Witness
