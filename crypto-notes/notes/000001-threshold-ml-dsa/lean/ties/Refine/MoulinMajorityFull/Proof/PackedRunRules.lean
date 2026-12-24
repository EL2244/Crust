import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.PackedRunGame
import Refine.MoulinMajorityFull.Proof.PackedRunLaws
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
variable {G : Setup} {S T₁ T L₁ L α β : Type} {X : Tables} {line₁ : L₁ → Line} {line : L → Line} {p : Role G S}

theorem endKind_cast {e : End} {h : Halt} (he : endKind (.Err e : core.result.Result T₁ End) h) :
    endKind (.Err e : core.result.Result T End) h := by
  cases e with
  | Failed x => cases x <;> exact he
  | _ => exact he
theorem branch_ok' (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T End) = ok (.Continue x) := rfl
theorem branch_err' (e : End) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T End) = ok (.Break (.Err e)) := rfl
theorem residual_err' (T : Type) (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame End) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem meets_seq {c : Result (core.result.Result T₁ End × L₁)} {F : core.result.Result T₁ End × L₁ → Result (core.result.Result T End × L)}
    {q : Prg α} {f : α → Prg β} {l : Line} {R₁ : core.result.Result T₁ End → L₁ → α → Prop}
    {R : core.result.Result T End → L → β → Prop} (h : Meets X line₁ endKind c q l R₁)
    (hok : ∀ r L' a, R₁ r L' a → Meets X line endKind (F (r, L')) (f a) (line₁ L') R)
    (herr : ∀ e L', ∃ L'', F (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= F) (q >>= f) l R := by
  unfold Meets at h ⊢
  intro hg
  have ha := pointsAsked_prg_bind X q f l
  have h := h fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  have err (t : core.result.Result T₁ End) (L' : L₁) (k : Halt) (hk : endKind t k) :
      ∃ t' L'', F (t, L') = ok (t', L'') ∧ line L'' = line₁ L' ∧ endKind t' k := by
    obtain ⟨e, rfl⟩ := endKind_err hk
    obtain ⟨L'', e1, e2⟩ := herr e L'
    exact ⟨_, L'', e1, e2, endKind_cast hk⟩
  rcases he : exec X q.run l with ⟨(k | a) | _ | _, l'⟩ <;> rw [he] at h ha
  · obtain ⟨t, L', hc, hl, hk⟩ := h
    obtain ⟨t', L'', e1, e2, e3⟩ := err t L' k hk
    exact ⟨t', L'', by rw [hc, bind_tc_ok, e1], e2.trans hl, e3⟩
  · obtain ⟨t, L', hc, hl, hR⟩ := h
    have hm := hok t L' a hR
    unfold Meets at hm
    rw [hl] at hm
    rw [hc, bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, L', hc, hl, k, hk⟩ := h ho
    obtain ⟨t', L'', e1, e2, e3⟩ := err t L' k hk
    exact ⟨t', L'', by rw [hc, bind_tc_ok, e1], e2.trans hl, k, e3⟩
  · trivial

theorem meets_pre {γ : Type} {m : Result γ} {Q : γ → Prop} (h : m ⦃ Q ⦄) {f : γ → Result (core.result.Result T End × L)}
    {q : Prg β} {l : Line} {R : core.result.Result T End → L → β → Prop}
    (hk : ∀ x, Q x → Meets X line endKind (f x) q l R) : Meets X line endKind (m >>= f) q l R := by
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists h
  rw [e, bind_tc_ok]; exact hk x hx

theorem earlyP_sendOn (m : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G β) : earlyP p (.send m k) =
    sendOn p true m >>= fun | .last x => pure (.last x) | .done y => earlyP p (k y.1 y.2) := by
  simp only [earlyP, sendOn, LawfulMonad.bind_assoc, if_true]
  refine bind_congr fun _ => bind_congr fun y => ?_
  rcases y with ⟨r, l⟩ | m <;> simp only [LawfulMonad.bind_assoc, pure_bind]
theorem sendOn_after (m : Outgoing G (PartyState G)) : sendOn p true m = sendOn p false m >>= fun
    | Last.last x => pure (Last.last x) | Last.done y => p.after m.echo m.lists m.spread >>= fun _ => pure (Last.done y) := by
  simp only [sendOn, LawfulMonad.bind_assoc, if_true]
  refine bind_congr fun _ => bind_congr fun y => ?_
  rcases y with ⟨r, l⟩ | m <;> simp only [LawfulMonad.bind_assoc, pure_bind, Bool.false_eq_true, if_false]
theorem earlyP_seq (f : PreCommit G α) (g : α → PreCommit G β) : earlyP p (f >>= g) =
    earlyP p f >>= fun | .last x => pure (.last x) | .done a => earlyP p (g a) := by
  induction f with
  | done a => simp only [earlyP, pure_bind]; rfl
  | fail =>
    apply StateT.ext; intro s
    rfl
  | ask x k => exact x.elim
  | send m k ih =>
    rw [Frame.fly_bind, earlyP_sendOn, earlyP_sendOn, LawfulMonad.bind_assoc]
    refine bind_congr fun y => ?_
    rcases y with y | x
    · exact ih _ _
    · simp only [pure_bind]

variable {t : MoulinMajority.Task G} {i : Party G} {R : core.result.Result T End → L → Last β × S → Prop}
theorem meets_then {c : Result (core.result.Result T₁ End × L₁)} {F : core.result.Result T₁ End × L₁ → Result (core.result.Result T End × L)}
    {f : PreCommit G α} {g : α → PreCommit G β} {s : S} {l : Line} {Q : T₁ → L₁ → α → S → Prop}
    (h : Meets X line₁ endKind c ((earlyP p f).run s) l fun r L' v => ∃ d a, r = .Ok d ∧ v.1 = .done a ∧ Q d L' a v.2)
    (hok : ∀ d L' a s', Q d L' a s' → Meets X line endKind (F (.Ok d, L')) ((earlyP p (g a)).run s') (line₁ L') R)
    (herr : ∀ e L', ∃ L'', F (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= F) ((earlyP p (f >>= g)).run s) l R := by
  rw [earlyP_seq, StateT.run_bind]
  refine meets_seq h ?_ herr
  rintro _ L' ⟨_, s'⟩ ⟨d, a, rfl, rfl, hQ⟩
  exact hok d L' a s' hQ
theorem meets_staged {c : Result (core.result.Result T₁ End × L₁)} {F : core.result.Result T₁ End × L₁ → Result (core.result.Result T End × L)}
    {γ : ℕ → Broadcast G} {m j : ℕ} {s : S} {l : Line} {Q : T₁ → L₁ → Broadcast G → S → Prop}
    {R : core.result.Result T End → L → Last (ℕ → Broadcast G) × S → Prop}
    (h : Meets X line₁ endKind c ((sendOn p true (sentAt t γ i (m + 1))).run s) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y.1 v.2)
    (hok : ∀ d L' r s', Q d L' r s' → Meets X line endKind (F (.Ok d, L'))
      ((earlyP p (if Packed.Test t (update γ (m + 1) r) (m + 1) then staged t i (update γ (m + 1) r) (m + 1) j else .fail)).run s')
      (line₁ L') R)
    (herr : ∀ e L', ∃ L'', F (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= F) ((earlyP p (staged t i γ m (j + 1))).run s) l R := by
  rw [staged, earlyP_sendOn, StateT.run_bind]
  refine meets_seq h ?_ herr
  rintro _ L' ⟨_, s'⟩ ⟨d, y, rfl, rfl, hQ⟩
  exact hok d L' y.1 s' hQ
theorem meets_done {d : T} {b : β} {L' : L} {s : S} (h : R (.Ok d) L' (.done b, s)) :
    Meets X line endKind (ok (.Ok d, L')) ((earlyP p (.done b)).run s) (line L') R := fun _ => ⟨_, L', rfl, rfl, h⟩
theorem meets_fail {x : _root_.moulin_majority_full.Test} (hx : x ≠ .FreeName) (L' : L) (s : S) :
    Meets X line endKind (ok (.Err (.Failed x), L')) ((earlyP p (.fail : PreCommit G β)).run s) (line L') R :=
  fun _ => ⟨_, L', rfl, rfl, by cases x <;> first | exact absurd rfl hx | exact .inr rfl | rfl⟩
end Refine.MoulinMajorityFull.PackedRun
