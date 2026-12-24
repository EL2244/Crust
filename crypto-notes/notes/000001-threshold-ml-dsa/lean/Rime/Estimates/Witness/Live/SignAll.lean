import Rime.Estimates.Model.Entries
import Rime.Estimates.Witness.Live.SignBox
import Rime.Estimates.Witness.Live.SignMask
import Rime.Estimates.Witness.Live.SignRest
open Rime.Estimates.Masked Rime.Estimates.Rest
noncomputable section
namespace Rime.Estimates.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live (Goes onGame fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_call free fixed_via goes_lower good any any_mem zero_mem_pieceLaw)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine any
structure Rowed (ρ : Row) : Prop where
  piece : ∃ X, ρ.dist.draw X = some 0
  zero : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true
  coins : Coins ρ
  pos : 0 < ρ.K
  small : ρ.t ≤ 9
  seats : ρ.t ≤ ρ.n
structure Serves {ρ : Row} (W : World ρ.n) (K : Key) : Prop where
  wide : Wide W
  few : #W.C < ρ.t
  nonce : ∀ lab, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (W.prf.use K (.nonce lab)) = some 0
  coins : ∀ lab, W.prf.use K (.coins lab) = 0
variable {ρ : Row} {W : World ρ.n}
def members (S : SignerSet (setting ρ W)) : List (Fin ρ.n) := (List.finRange ρ.n).filter fun i => i ∈ S.1 ∧ i ∉ W.C
theorem mem_members {S : SignerSet (setting ρ W)} {i} : i ∈ members S ↔ i ∈ S.1 ∧ i ∉ W.C := by simp [members]
theorem members_nodup (S : SignerSet (setting ρ W)) : (members S).Nodup := (List.nodup_finRange _).filter _
theorem members_length (S : SignerSet (setting ρ W)) : (members S).length ≤ ρ.t := by
  rw [← List.toFinset_card_of_nodup (members_nodup S), ← show #S.1 = ρ.t from S.2]
  exact card_le_card fun i hi => (mem_members.1 (List.mem_toFinset.1 hi)).1
theorem Rowed.quorum (h : Rowed ρ) (W : World ρ.n) : Nonempty (SignerSet (setting ρ W)) :=
  let ⟨S, _, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t) (by simpa using h.seats); ⟨⟨S, e⟩⟩
theorem ready_rest {i E X} (h : Masked.ready (W := W) i E X = true) {S : SignerSet (setting ρ W)} (hi : i ∈ S.1) :
    keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Masked.rest i E X S) = true := (of_decide_eq_true h).2 S hi
attribute [local irreducible] Masked.ready Masked.rest
theorem ev_noise (v : M.Handler ρ W) (gid i) : ev v (noise (Point.estimate gid) id i) =
    fun j => if j = i then v (.own (.dither (v (.h (.estimate gid))))) else v (.pair j (.dither (v (.h (.estimate gid))))) := by
  simp only [noise, ev_bind, ev_each, ev_call]; funext j; split <;> rfl
theorem given_low (msg x) : ¬ (Rest.Masked.signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h

def sessUp (lab : Dig) : (x : Masked.Point ρ W) → x.Ans | .estimate _ => lab | x => any x.law
def handUp (lab : Dig) : M.Handler ρ W
  | .h x => sessUp lab x | .f _ => fine | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
theorem handUp_support (lab : Dig) (x : Masked.Point ρ W) : handUp lab (.h x) ∈ x.law.support := by
  cases x with
  | estimate _ => exact Rime.Live.Sign.mem_unif _
  | _ => exact any_mem _
def handLow : R.Handler ρ W | .h x => any x.law | .f _ => fine | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
theorem noise_handUp (lab gid : Dig) (i) : ev (handUp (W := W) lab) (noise (Point.estimate gid) id i) =
    fun _ => W.prf.use 0 (.dither lab) := by rw [ev_noise]; funext j; split <;> rfl
variable (h : Rowed ρ) (w : Serves W 0)
  (C' : PieceSet (setting ρ W))
include h w
theorem rest_run (c) : ∃ l s, Ends (Rest.dealtGame (Rest.Masked.signer ρ W) c C') l s ∧ s.lost = false ∧
    ∃ S : SignerSet (setting ρ W), ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M m,
    ∀ j ∈ S.1, Honest j → ∃ k fr u salt o, (∃ u' n, ⟨.request j k fr (.commit u salt), (some (cms j, sw j, u'), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.reveal u S cms (∑ i ∈ S.1, sw i) ctx M), (some (sd j), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.sign u sd), (some o, n)⟩ ∈ l) ∧ (o m).isSome := by
  obtain ⟨S⟩ := h.quorum W
  obtain ⟨l, L, r, hm, hl, sw, cms, sd, ctx, M, q⟩ := R.session (RD.group (setting ρ W)) (fun _ => handLow) (fun x => any x.law)
    (RD.share (G := setting ρ W)) (members S)
    (members_nodup S) S h.coins ⟨0, h.pos⟩ (fun _ _ => rfl) fun i hi => ⟨rfl, (mem_members.1 hi).1, ⟨fun _ => rfl, w.nonce, w.coins⟩,
      (congrArg (keyCheck ρ.nb ρ.nom ρ.tilt ρ.off) (RD.shareOf_zero (G := setting ρ W) i S)).trans h.zero⟩
  obtain ⟨s, e, n⟩ := RD.plays (T := Rest.Masked.signer ρ W) C' w.wide c (v := handLow) (fun _ => any_mem _) (fun _ _ => rfl)
    (RD.zero_mem_starLaw _ h.piece) h.zero r
    (fun m t => (mem_members.1 (hm m t)).2) (by have := members_length S; have := h.small; omega)
  refine ⟨_, s, e, n, S, sw, cms, sd, ctx, M, ⟨0, h.pos⟩, fun j a b => ?_⟩
  obtain ⟨u, salt, o, ⟨_, _, q₁⟩, ⟨_, q₂⟩, ⟨_, q₃⟩, b'⟩ := q j (mem_members.2 ⟨a, b⟩)
  exact ⟨_, _, u, salt, o, ⟨_, _, RD.mem_request q₁⟩, ⟨_, RD.mem_request q₂⟩, ⟨_, RD.mem_request q₃⟩, b'⟩
theorem box_run (weak) : ∃ l, Plays (triesMasked ρ W C' weak) l ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ l ∧ (o k).2.2.isSome := by
  obtain ⟨S⟩ := h.quorum W
  obtain ⟨i, hi, hc⟩ := exists_mem_notMem_of_card_lt_card (s := W.C) (t := S.1) (S.2.symm ▸ w.few)
  obtain ⟨l, j, e⟩ := (List.eq_nil_or_concat (members S)).resolve_left (List.ne_nil_of_mem (mem_members.2 ⟨hi, hc⟩))
  rw [List.concat_eq_append] at e
  exact B.box_plays C' S (RD.zero_mem_starLaw _ h.piece) h.zero (lt_of_lt_of_le (by decide) w.wide.2.2)
    (accept_rest h.coins _ _ h.zero) ⟨_, w.nonce 0⟩ ⟨0, h.pos⟩ (good (setting ρ W)) l j ((List.nodup_finRange _).filter _)
    (fun i => by simp only [good, List.mem_filter, List.mem_finRange, true_and]; exact decide_eq_true_iff) (e ▸ members_nodup S) (fun i => by rw [← e, mem_members, mem_sdiff]) weak
end Rime.Estimates.Live.Sign
