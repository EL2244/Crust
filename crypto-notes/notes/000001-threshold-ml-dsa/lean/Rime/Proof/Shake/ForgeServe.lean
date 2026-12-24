import Rime.Proof.Shake.ForgeHeld
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
theorem parties_set {β γ : Type} {l : List (β × γ)} {m : ℕ} {i : β} {a b : γ} (h : l[m]? = some (i, a)) :
    (l.set m (i, b)).map (·.1) = l.map (·.1) := by
  rw [List.map_set]
  obtain ⟨u, e⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun n _ _ => ?_
  rw [List.getElem_set]
  split_ifs with c
  · subst c; simp [e]
  · rfl
theorem answer_start (i) (s : Rime.State (Tm W₀ lab σ)) : Ends Any (Rime.answer (.start i) s) fun r =>
    (r.2.runs.map (·.1) = if r.1.isSome then s.runs.map (·.1) ++ [i] else s.runs.map (·.1)) ∧ ∀ m ∈ r.1, ∃ e, m = .one e := by
  rw [Rime.answer]
  split
  · split_ifs
    · refine Ends.map ((start_sure _ _ _).mono fun o h => ?_)
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 h.1
      exact ⟨by simp, fun m e => Option.some.inj e ▸ h.2 y rfl⟩
    · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩
theorem answer_same (x) (s : Rime.State (Tm W₀ lab σ)) (h : ∀ i, x ≠ .start i) (h' : ∀ m r, x ≠ .step m r) :
    Ends Any (Rime.answer x s) fun r => r.2.runs = s.runs := by
  cases x with
  | start i => exact (h i rfl).elim
  | step m r => exact (h' m r rfl).elim
  | ora z => exact Ends.map (ends_all fun _ => rfl)
  | name p => show (ite _ _ _ : Rime.State _).runs = _; split_ifs <;> rfl
  | recover i r =>
    rw [Rime.answer]; split
    · split_ifs
      · exact ends_then fun _ => Ends.map (ends_all fun _ => rfl)
      · rfl
    · rfl
  | request n l y =>
    rw [Rime.answer]; split
    · exact Ends.map (ends_all fun _ => rfl)
    · rfl
  | away i y =>
    rw [Rime.answer]; split_ifs
    · exact Ends.map (ends_all fun _ => rfl)
    · rfl
abbrev Post (x : Call (Tm W₀ lab σ)) (s : Now (Tm W₀ lab σ)) (r : x.Reply × Now (Tm W₀ lab σ)) : Prop :=
  Kept (bringing x) s r.2 ∧ Spec s x r.1 r.2
theorem work_plain (x) (s : Now (Tm W₀ lab σ)) (h : ∀ i, x ≠ .start i) (h' : ∀ m r, x ≠ .step m r)
    (spec : ∀ r s', partiesOf s' = partiesOf s → Spec s x r s') :
    Ends OkFull ((fun r => (r.1, r.2, s.2)) <$> Shell.low (answer₁ x s.1)) (Post x s) :=
  Ends.map (((answer_same x s.1 h h').viaAny.viaAny).mono fun _ e =>
    ⟨kept_same (fun _ m => m) rfl, spec _ _ (congrArg (List.map Prod.fst) e)⟩)
theorem work_post (x) (s : Now (Tm W₀ lab σ)) (n : s.2.forged = none) : Ends OkFull (work' x s) (Post x s) := by
  cases x with
  | start i =>
    refine Ends.map (((answer_start i s.1).viaAny.viaAny).mono fun r e => ⟨kept_same ?_ ?_, e⟩) <;> (dsimp only; split) <;>
      first | exact fun _ m => m | rfl
  | step m r =>
    rw [work']
    split
    · rename_i p i a _ e
      refine Ends.bind (plan_lists p i a r).viaAny.viaAny fun j u => ?_
      refine Ends.bind (job_lists (get := fun x => carried x.1) _ i (j := j.map (·.1)) fun b v => ?_) fun o v => ?_
      · obtain ⟨y, c, rfl⟩ := Option.map_eq_some_iff.1 v; exact u y c
      refine Ends.bind (P := fun y => ∀ z ∈ y, ∀ mr ∈ carried z, (i, mr.1.1) ∈ o.2) ?_ fun y c => ?_
      · rcases o with ⟨_ | b, l⟩
        · exact ((spill_bare i a r).viaAny.viaAny).mono fun y c z d mr f => by rw [c z d] at f; cases f
        · exact fun z d => Option.some.inj d ▸ v b rfl
      · refine ⟨kept_same (List.subset_append_right _ _) rfl, parties_set e, fun z d mr f => ⟨n, i, ?_, ?_⟩⟩
        · simp [partiesOf, e]
        · exact List.mem_append_left _ (c z d mr f)
    · exact ⟨kept_same (fun _ m => m) rfl, rfl, nofun⟩
  | away i y =>
    rw [work']
    split_ifs
    · cases y
      case ack gid rnd =>
        refine Ends.bind (P := fun j => ∀ a ∈ j, Lists some a) (fun a e => Option.some.inj e ▸ fun _ => rfl) fun j u => ?_
        exact (job_lists _ i u).bind fun o v => ⟨kept_same (List.subset_append_right _ _) rfl, rfl,
          fun mr e => ⟨n, List.mem_append_left _ (v mr e mr rfl)⟩⟩
      all_goals exact ends_then fun _ => ends_then fun _ => ⟨kept_same (List.subset_append_right _ _) rfl, rfl⟩
    · cases y <;> first | exact ⟨kept_same (fun _ m => m) rfl, rfl⟩ | exact ⟨kept_same (fun _ m => m) rfl, rfl, nofun⟩
  | ora z => exact work_plain _ s nofun nofun fun _ _ e => e
  | name p => exact work_plain _ s nofun nofun fun _ _ e => e
  | recover i r => exact work_plain _ s nofun nofun fun _ _ e => e
  | request m l y => exact work_plain _ s nofun nofun fun _ _ e => e
theorem serve_post (x) (s : Now (Tm W₀ lab σ)) : Ends OkFull (Shell.serve x s) (Post x s) := by
  rw [Shell.serve]
  split_ifs with c
  · exact Ends.map ((spec_refused rfl x).mono fun _ e => ⟨kept_same (fun _ m => m) rfl, e⟩)
  · have n : s.2.forged = none := by simpa using (not_or.1 c).2
    refine Ends.bind (brought_bring s.1 x).viaAny.viaAny fun o u => ?_
    split
    · rename_i f e
      refine Ends.map ((spec_refused (s' := (s.1, { s.2 with forged := f })) rfl x).mono fun _ v => ⟨⟨fun _ m => m, fun _ => n, ?_⟩, v⟩)
      exact fun f' d => .inr ⟨n, Option.some.inj d ▸ spot_fresh u e⟩
    · exact work_post x s n
theorem found_post (f : Forgery (Gm W₀ lab σ)) (s : Now (Tm W₀ lab σ)) : Ends Any (Shell.found f s) fun o =>
    ∀ y ∈ o, s.2.forged = some y ∨ s.2.forged = none ∧ Fresh (fun j => some (f.recoveryData.certifications j).2) s y := by
  unfold Shell.found
  cases e : s.2.forged with
  | some y => exact fun z d => .inl d
  | none =>
    refine Ends.map (Ends.mono (P := fun o => ∀ l ∈ o, ∀ y ∈ l, some (f.recoveryData.certifications y.1.1).2 = some y.2.2 ∧ y.2.1.1 ≠ []) (Ends.viaAny ?_)
      fun o u y d => .inr ⟨rfl, spot_fresh u d⟩)
    cases s.1.description with
    | none => exact gives_pure nofun
    | some p => exact (certs_bring p _).mono fun o h l e f m => ⟨congrArg some (h l e f m).1, (h l e f m).2⟩
end Rime.Shake.Forge
