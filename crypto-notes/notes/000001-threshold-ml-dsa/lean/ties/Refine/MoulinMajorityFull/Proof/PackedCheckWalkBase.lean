import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Quorum
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Finset
open Refine.MoulinMajorityFull.Check (Lands)

theorem meets_bind_proj' {T₁ T L₁ L γ β : Type} {X : Tables} {line₁ : L₁ → Line} {line : L → Line}
    {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L₁ → γ → Prop} {R : T → L → β → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L₁)} {K : T₁ × L₁ → Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X line₁ kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (K (t, L₁)) (f a) (line₁ L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t' L', K (t, L₁) = .ok (t', L') ∧ line L' = line₁ L₁ ∧ kind t' h) :
    Meets X line kind (c₁ >>= K) (p >>= f) l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have ha := pointsAsked_prg_bind X p f l
  have h₁ := h₁ fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at h₁ ha
  · obtain ⟨t, L₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, hkind⟩
  · obtain ⟨t, L₁, hc, hl, hR⟩ := h₁
    have hm := hok t L₁ a hR
    unfold Meets at hm
    rw [hl] at hm
    rw [hc, Aeneas.Std.bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, L₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, h, hkind⟩
  · trivial

variable {G : Setup} {S L₁ L T β : Type} {X : Tables} {p : Role G S} {line₁ : L₁ → Line} {line : L → Line}

theorem meets_round_proj {c : Result (core.result.Result Received End × L₁)} {s : Outgoing G (PartyState G)} {σ : S}
    {l : Line} {Q : Received → L₁ → Broadcast G → (Party G → Vals) → S → Prop} (h : Lands p line₁ X c s σ l Q)
    {k : Broadcast G → (Party G → Vals) → PreCommit G β}
    {K : core.result.Result Received End × L₁ → Result (core.result.Result T End × L)}
    {R : core.result.Result T End → L → Last β × S → Prop}
    (hok : ∀ d L' r l σ', Q d L' r l σ' → Meets X line endKind (K (.Ok d, L')) ((earlyP p (k r l)).run σ') (line₁ L') R)
    (herr : ∀ e L', ∃ L'', K (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= K) ((earlyP p (.send s k)).run σ) l R := by
  rw [Check.earlyP_send, StateT.run_bind]
  refine meets_bind_proj' (K := K) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, x, rfl, rfl, hQ⟩
    exact hok d L' _ _ σ' hQ
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    obtain ⟨L'', hK, hl⟩ := herr e L'
    refine ⟨_, L'', hK, hl, ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end Refine.MoulinMajorityFull.Packed
