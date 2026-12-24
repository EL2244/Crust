import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem seedsFixKey_needs_dealers : ctx.Fails (Faults.only .keyFew) (ctx.SeedsFixKey Faults.none) :=
  fails_of_run good preFree (ps := keygenDeal ++ keygenKing ++ keygenRest ++ reshareOn) (t := wrongKeyB ctx)
    (by decide +kernel) fun σ h hS => by
      obtain ⟨y, hy, h1⟩ := someB_sound h
      split at h1
      · rw [Bool.and_eq_true] at h1
        obtain ⟨hs, ho⟩ := of_decide_eq_true h1.1
        obtain ⟨-, -, -, ys, hv, hk, -⟩ := hS (bitsOk_of rfl) _ hy
        rw [ho] at hv hk
        obtain ⟨D, ⟨x, hx, hD⟩, rfl⟩ := valuesAre_keygen rfl hv
        rw [if_neg hs] at hk
        exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1.2 x hx) _ hD) ⟨rfl, rfl⟩ hk
      · cases h1

end BoxD

end Gyre.Async
