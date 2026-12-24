import Glaze.Game.Proof.Honest.Block
import Glaze.Game.Proof.Honest.Relay
import Glaze.Game.Quantum.At228.Statement.HonestWhole
import Glaze.Game.Proof.Honest.Correct
/-! # The honest run: the verifier accepts what Combine returns -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Cpl Table Valid carried_oracle lawWith_serve' lower never_refused reads_fixed step valid_lead valid_lead₂ zero_of_fixed)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (map_left)
end Glaze.Game.At228.Run.Cpl
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {σ α β : Type}

variable {g : Table Γ} {J : Job Γ} {pub : Public × Pair}
variable {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (g y, s))
include oracle
omit oracle

/-- The part of a table of the whole protocol that the steps over the board read. -/
def middle (G : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y) : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y
  | .inl x => G (.inl x) | .inr z => G (.inr (.inl z))
theorem opened_oracle {G} {h : (x : Act (scheme₃ Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (y s) :
    under h opened (.oracle y) s = .pure (middle G y, s) := by
  rcases y with y | y
  · change PMF.map _ (lawWith h ((·, s.1) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inl y))) s.2) = _
    rw [lawWith_map, lawWith_call, oracle, PMF.pure_map, PMF.pure_map]; rfl
  · change PMF.map _ (lawWith h ((·, s.1) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inr (.inl y)))) s.2) = _
    rw [lawWith_map, lawWith_call, oracle, PMF.pure_map, PMF.pure_map]; rfl
theorem valid_lead₃ {G} {h : (x : Act (scheme₃ Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (last m s) :
    Valid (lower (middle G)) J pub (lawWith h (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened m) s) := by
  have := valid_lead₂ (J := J) (pub := pub) (step := step₂) (G := middle G) (h := under h opened) (opened_oracle oracle) last (m, s)
  rw [Valid, lawWith_map, lawWith_serve', PMF.map_comp]
  exact Cpl.map_left this
theorem correct₃ : Correct₃ := fun Γ Qa Qs Qr C J last => zero_of_fixed _ _ fun G => never_refused (g := lower (middle G)) G _ C _ _ _
  (fun _ _ => (reads_fixed G).accepts (fun _ => rfl) ..) fun _ u => valid_lead₃ (carried_oracle G _ _ _) last _ u
theorem anyReplies : AnyReplies := fun _ _ last => by
  refine ⟨fun g _ _ _ s o r hr x hx => ?_, fun g _ _ _ s o r hr x hx => ?_, fun g _ _ _ s o r hr x hx => ?_⟩ <;>
    refine ((reads_fixed g).accepts (fun _ => rfl) ..).trans (congrArg PMF.pure (eq_true ?_))
  · exact ((valid_lead o s).support hr).choose_spec x hx
  · exact ((valid_lead₂ o last s).support hr).choose_spec x hx
  · exact ((valid_lead₃ o last _ s).support hr).choose_spec x hx

end Glaze.Game.At228.Run
