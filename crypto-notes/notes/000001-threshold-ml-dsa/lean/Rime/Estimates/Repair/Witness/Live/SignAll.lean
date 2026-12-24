import Rime.Estimates.Repair.Witness.Live.SignDealt
import Rime.Estimates.Repair.Witness.Live.SignMask
import Rime.Estimates.Witness.Live.SignAll
open Rime.Estimates.Rest
noncomputable section
namespace Rime.Estimates.Repair.Live.Sign
open Rime.Estimates.Live Rime.Estimates.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live (Goes onGame fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_call free fixed_via goes_lower good any any_mem zero_mem_pieceLaw)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine any
export Rime.Estimates.Live.Sign (Rowed Serves)
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Live.Sign (members mem_members members_nodup members_length Rowed.quorum ready_rest)
attribute [local irreducible] Masked.ready Masked.rest
export Rime.Estimates.Live.Sign (ev_noise)
theorem given_up (msg x) : ¬ (Masked.signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h
export Rime.Estimates.Live.Sign (given_low)

export Rime.Estimates.Live.Sign (sessUp handUp handUp_support handLow noise_handUp)
variable (h : Rowed ρ) (w : Serves W 0) {lab : Dig}
  (hr : ∀ i ∉ W.C, Masked.ready (W := W) i (fun _ => 0) (fun _ => W.prf.use 0 (.dither lab)) = true) (C' : PieceSet (setting ρ W))
include h w
include hr in
theorem dealt_run (c) : ∃ l s, Ends (dealtGame (Masked.signer ρ W) c C') l s ∧ s.lost = false ∧
    ∃ S : SignerSet (setting ρ W), ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M m, ∀ j ∈ S.1,
    Honest j → ∃ k fr u salt f want z, (∃ u' n, ⟨.request j k fr (.commit u salt), (some (cms j, sw j, u'), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.reveal u S cms (∑ i ∈ S.1, sw i) ctx M), (some (sd j), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.sign u sd), (some f, n)⟩ ∈ l) ∧ f m = true ∧
      (∃ n, ⟨.request j k fr (.answer u want), (some z, n)⟩ ∈ l) ∧ (z m).isSome := by
  obtain ⟨S⟩ := h.quorum W
  obtain ⟨l, L, r, hm, hl, sw, cms, sd, ctx, M, q⟩ := M.session (D.group (setting ρ W)) (fun _ => handUp lab) (sessUp lab)
    (D.share (G := setting ρ W)) (members S)
    (members_nodup S) S h.coins ⟨0, h.pos⟩ (fun _ _ => rfl) fun i hi => ⟨rfl, (mem_members.1 hi).1, ⟨fun _ => rfl, w.nonce, w.coins⟩, by
      rw [M.restOf, noise_handUp]; exact ready_rest (i := i) (E := fun _ => 0) (hr i (mem_members.1 hi).2) (mem_members.1 hi).1⟩
  obtain ⟨s, e, n⟩ := D.plays (T := Masked.signer ρ W) C' w.wide c (handUp_support lab) (fun _ _ => rfl)
    (zero_mem_pieceLaw h.piece h.zero) (fun _ _ => rfl) (fun i hi => (congrArg _ (noise_handUp lab 0 i)).trans (hr i hi)) r
    (fun m t => (mem_members.1 (hm m t)).2) (by have := members_length S; have := h.small; omega)
  refine ⟨_, s, e, n, S, sw, cms, sd, ctx, M, ⟨0, h.pos⟩, fun j a b => ?_⟩
  obtain ⟨u, salt, f, want, z, ⟨_, _, q₁⟩, ⟨_, q₂⟩, ⟨_, q₃⟩, a', ⟨_, q₄⟩, b'⟩ := q j (mem_members.2 ⟨a, b⟩)
  exact ⟨_, _, u, salt, f, want, z, ⟨_, _, D.mem_request q₁⟩, ⟨_, D.mem_request q₂⟩, ⟨_, D.mem_request q₃⟩, a',
    ⟨_, D.mem_request q₄⟩, b'⟩
export Rime.Estimates.Live.Sign (rest_run box_run)
omit w in
include hr in
theorem wins : (∀ c, (∃ B, 0 < (dealtGame (Masked.signer ρ W) c C').chance B) ∧
    ∃ B, 0 < (Rest.dealtGame (Rest.Masked.signer ρ W) c C').chance B) ∧ ∀ weak, ∃ B, 0 < (triesMasked ρ W C' weak).chance B :=
  ⟨fun c => ⟨D.wins (T := Masked.signer ρ W) C' c (handUp_support lab) (fun _ _ => rfl) (zero_mem_pieceLaw h.piece h.zero)
      (fun _ _ => rfl) (fun i hi => (congrArg _ (noise_handUp lab 0 i)).trans (hr i hi)) (fun _ => rfl) given_up,
    RD.wins (T := Rest.Masked.signer ρ W) C' c (v := handLow) (fun _ => any_mem _) (RD.zero_mem_starLaw _ h.piece) h.zero
      (fun _ => rfl) given_low⟩, B.box_wins C' (RD.zero_mem_starLaw _ h.piece)⟩
end Rime.Estimates.Repair.Live.Sign
