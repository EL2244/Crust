import Nunatak.Engine.Statement.Closed
import Nunatak.Engine.Proof.Wire.Join
import Common.Channels.Main
/-! # The engine's bound in one claim, from its parts -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Common.Channels Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A program calls at most as many handles as there are. -/
theorem handles_card {O H X Y : Type} {RO : O → Type} [Fintype H] (p : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (s : Finset H) :
    Handles (Fintype.card H) p s := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih =>
    rcases x with y | y
    · exact fun r => ih r s
    · exact ⟨card_le_univ _, fun r => ih r _⟩
theorem kmacTerm_eq [EarlyRule] {F : Field₂} {M : EtaMac} {L : ℕ} (W : World) (c : Corruption) (C : Wire.Code F M L)
    (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (strong : Bool) (B : Wire.Forger F M W) :
    prfMany W.env kmac ((toStreams e e' (splitProg W c C (wireDesign e e' L kmac) strong B)).via padReads) =
      kmacTerm W c C e e' strong B :=
  many_keys _ _ _ _ _ _ W.env kmac _ 3 (handles_card (H := Party) _ ∅)
theorem unforgeableKmac_of (h : BoundedKmac) (pu : Protocol.Unforgeable65) : UnforgeableKmac := by
  intro _ H expandA F M L C e e' c B N P n q b hn hb hN hP
  have h1 := h H expandA F M L C e e' false c B n q b hn hb
  have h2 := pu H expandA M c N P _ (sim_requests (c := c) (Fpr := design e e' kmac)
    (Wire.toLink_requests (C := C) (Fw := wireDesign e e' L kmac) (c := c) hN)) hP
  simp only [kmacTerm_eq] at h1 h2 ⊢
  linarith
theorem strongUnforgeableKmac_of (h : BoundedKmac) (pu : Protocol.StrongUnforgeable65) : StrongUnforgeableKmac := by
  intro _ H expandA F M L C e e' c B N P n q b hn hb hN hP
  have h1 := h H expandA F M L C e e' true c B n q b hn hb
  have h2 := pu H expandA M c N P _ (sim_requests (c := c) (Fpr := design e e' kmac)
    (Wire.toLink_requests (C := C) (Fw := wireDesign e e' L kmac) (c := c) hN)) hP
  simp only [kmacTerm_eq] at h1 h2 ⊢
  linarith
end Nunatak.Engine.Labels
