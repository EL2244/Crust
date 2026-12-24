import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsGen
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup} {Self S β : Type}

theorem earlyP_send (p : Role G S) (s : Outgoing G (PartyState G)) (κ : Broadcast G → (Party G → Vals) → PreCommit G β) :
    earlyP p (.send s κ) = (do
      let σ ← get
      match ← sendAfter p (s.body (p.own σ)) s.echo s.lists s.spread s.step with
      | .last m => pure (.last m)
      | .done (r, l) => earlyP p (κ r l)) := by
  simp only [earlyP, sendAfter, bind_assoc]
  congr 1; funext σ
  congr 1; funext v
  rcases v with m | ⟨r, l⟩ <;> simp
theorem meets_sendAfter {X : Tables} {T₁ T L₁ L : Type} {line₁ : L₁ → Line} {line : L → Line} {p : Role G S}
    {s : Outgoing G (PartyState G)} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {σ : S} {l : Line}
    {c : Aeneas.Std.Result (core.result.Result T₁ End × L₁)}
    {F : core.result.Result T₁ End × L₁ → Aeneas.Std.Result (core.result.Result T End × L)}
    {Q : T₁ → L₁ → Broadcast G × (Party G → Vals) → S → Prop} {R : core.result.Result T End → L → Last β × S → Prop}
    (h : Meets X line₁ endKind c ((sendAfter p (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hok : ∀ d L' y σ', Q d L' y σ' → Meets X line endKind (F (.Ok d, L')) ((earlyP p (κ y.1 y.2)).run σ') (line₁ L') R)
    (herr : ∀ e L', ∃ L'', F (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= F) ((earlyP p (.send s κ)).run σ) l R := by
  rw [earlyP_send]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine meets_bind_gen (k := F) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
    exact hok d L' y σ' hQ
  · intro r L' hh he
    obtain ⟨e, rfl⟩ := endKind_err he
    obtain ⟨L'', e1, e2⟩ := herr e L'
    refine ⟨_, L'', e1, e2, ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end Refine.MoulinMajorityFull.Batch
