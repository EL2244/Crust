import Refine.MoulinMajorityFull.Proof.BatchRules
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
variable {G : Setup} {S α β : Type}

def afterLast (p : Role G S) (f : α → PreCommit G β) : Last α → StateT S Prg (Last β)
  | .done a => earlyP p (f a)
  | .last m => pure (.last m)

theorem earlyP_bind (p : Role G S) (f : α → PreCommit G β) :
    ∀ (e : PreCommit G α) (s : S), (earlyP p (e.bind f)).run s = ((earlyP p e) >>= afterLast p f).run s := by
  intro e
  induction e with
  | done b => intro s; simp [earlyP, PartySteps.bind, afterLast]
  | fail => intro s; simp [earlyP, PartySteps.bind]; rfl
  | send m k ih =>
    intro s
    simp only [earlyP, PartySteps.bind, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
    refine bind_congr fun v => ?_
    rcases v with ⟨y | m', s'⟩
    · rcases y with ⟨r, l⟩
      simp only [StateT.run_bind, LawfulMonad.bind_assoc]
      refine bind_congr fun u => ?_
      exact ih r l u.2
    · simp [afterLast]
  | ask x k => exact x.elim
section
open Aeneas Aeneas.Std
variable {T L γ : Type} {X : Tables} {line : L → Line} (K : Kem)
theorem meets_send_head_ends {c : Aeneas.Std.Result (core.result.Result T End × L)} {s : Outgoing G (PartyState G)}
    {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {H : Here G} {l : Line} {Q : T → L → Landing G → Here G → Prop}
    {R : core.result.Result γ End → L → Last β × Here G → Prop}
    {Kc : core.result.Result T End × L → Aeneas.Std.Result (core.result.Result γ End × L)}
    (h : Meets X line endKind c ((Here.sendHead (s.body H.own) s.echo s.lists s.spread s.step).run H) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hok : ∀ d L' y H', Q d L' y H' → ∃ H1, EndsR X (Here.takeTail K y) H' (line L') (.ok ((y.r, y.lst), H1)) (line L') ∧
      ((∀ z ∈ pointsAsked X ((Here.takeTail K y).run H').run (line L'), Risky z → ¬ Bad X z) →
        Meets X line endKind (Kc (.Ok d, L')) ((earlyP (partyRole K) (κ y.r y.lst)).run H1) (line L') R))
    (herr : ∀ e L', Kc (.Err e, L') = Aeneas.Std.Result.ok (.Err e, L')) :
    Meets X line endKind (c >>= Kc) ((earlyP (partyRole K) (.send s κ)).run H) l R := by
  simp only [earlyP, Role.oneRound, partyRole, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  refine meets_bind_fun (K := Kc) h ?_ ?_
  · rintro _ L' ⟨_, H'⟩ ⟨d, y, rfl, rfl, hQ⟩
    obtain ⟨H1, he, hm⟩ := hok d L' y H' hQ
    simp only [StateT.run_map, bind_map_left]
    exact meets_exec_bind_asked (a := ((y.r, y.lst), H1)) he.1 hm
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨_, herr e L', ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end

theorem meets_of_eq {T L β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c : Aeneas.Std.Result (T × L)} {p p' : Prg β} {l : Line} (e : p = p') (h : Meets X line kind c p l R) :
    Meets X line kind c p' l R := e ▸ h

theorem meets_st_bind_fun {T₁ T L γ β S : Type} {X : Tables} {line : L → Line} {kind₁ : T₁ → Halt → Prop}
    {kind : T → Halt → Prop} {R₁ : T₁ → L → γ × S → Prop} {R : T → L → β × S → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L)} {K : T₁ × L → Aeneas.Std.Result (T × L)} {x : StateT S Prg γ}
    {f : γ → StateT S Prg β} {s : S} {l : Line}
    (h₁ : Meets X line kind₁ c₁ (x.run s) l R₁)
    (hok : ∀ t L₁ a s₁, R₁ t L₁ (a, s₁) → Meets X line kind (K (t, L₁)) ((f a).run s₁) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', K (t, L₁) = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= K) ((x >>= f).run s) l R := by
  rw [StateT.run_bind]
  exact meets_bind_fun h₁ (fun t L₁ a hR => hok t L₁ a.1 a.2 hR) herr

theorem earlyP_bind_st (p : Role G S) (f : α → PreCommit G β) (e : PreCommit G α) :
    earlyP p (e >>= f) = (earlyP p e) >>= afterLast p f := StateT.ext fun s => earlyP_bind p f e s

section
open Aeneas Aeneas.Std
variable {T L γ : Type} {X : Tables} {line : L → Line}
theorem meets_send_head_pure {p : Role G S} {c : Aeneas.Std.Result (core.result.Result T End × L)} {s : Outgoing G (PartyState G)}
    {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {σ : S} {l : Line} {Q : T → L → Landing G → S → Prop}
    {R : core.result.Result γ End → L → Last β × S → Prop}
    {Kc : core.result.Result T End × L → Aeneas.Std.Result (core.result.Result γ End × L)}
    (h : Meets X line endKind c ((p.head (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hok : ∀ d L' y σ', Q d L' y σ' → ∃ σ₁ σ₂, (p.tail y).run σ' = pure ((y.r, y.lst), σ₁) ∧
      (p.after s.echo s.lists s.spread).run σ₁ = pure ((), σ₂) ∧
      Meets X line endKind (Kc (.Ok d, L')) ((earlyP p (κ y.r y.lst)).run σ₂) (line L') R)
    (herr : ∀ e L', Kc (.Err e, L') = Aeneas.Std.Result.ok (.Err e, L')) :
    Meets X line endKind (c >>= Kc) ((earlyP p (.send s κ)).run σ) l R := by
  simp only [earlyP, Role.oneRound, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  refine meets_bind_fun (K := Kc) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
    obtain ⟨σ₁, σ₂, e1, e2, hm⟩ := hok d L' y σ' hQ
    simp only [StateT.run_map, e1, map_pure, pure_bind, StateT.run_bind, e2]
    exact hm
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨_, herr e L', ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end

end Refine.MoulinMajorityFull
