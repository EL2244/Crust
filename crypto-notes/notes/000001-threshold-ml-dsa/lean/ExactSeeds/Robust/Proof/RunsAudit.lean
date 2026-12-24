import ExactSeeds.Robust.Proof.RunsFirst
/-! # The audit of an honest run on one attempt -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {x : Session E.Γ E.ρ} {s : E.St}
theorem opened_clear {k g w p p'} (j) : ((opened x k g w p p').party j).audits = [] ∧ ((opened x k g w p p').party j).refused = [] := by
  rw [opened_party, readyOn, readyOn]
  split_ifs <;> exact ⟨rfl, rfl⟩
/-- A pass closes no attempt for an audit. -/
theorem not_refuses_pass {Γ : Profile} {r : Request Γ} {e u a} : ¬ r.Refuses e u .pass a := by
  unfold Request.Refuses
  split <;> simp_all
/-- The list of the one attempt is accepted and found true after a refusal, and it is not accepted after a signature. -/
theorem ends_audit {cap} (F : Fits E.C cap E.s x 1 1) {w p p' o v} (R : Ran (x.request 1 1) 0 (opened x 1 1 w p p') (o, v) s) :
    E.Ends (do
      pure (o, ← toAll E.Γ E.ρ E.C x.O (.audit · [⟨x.request 1 1, v, 0⟩]), ← ask E.Γ E.ρ (.audited x.O [⟨x.request 1 1, v, 0⟩]))) s
      fun q _ => q.2 = if q.1 = none then (.done, .truth True) else (.refused, .refused) := by
  have audits j (hj : j ∈ x.O \ E.C) : (s.party j).audits = [] := (R.audits j hj).1.trans (opened_clear j).1
  have refused j (hj : j ∈ x.O \ E.C) y : y ∈ (s.party j).refused ↔ Closes (x.request 1 1) v y := by
    rw [(R.audits j hj).2, (opened_clear j).2]; simp
  obtain ⟨u, z, e, l⟩ := R.last (gated_request F)
  obtain rfl : v = u ++ [z] := e
  by_cases c : o = none
  · obtain ⟨a, ha, ref, sound⟩ := (if_pos c).mp l
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    refine ends_bind (ends_put_done x.O _ (fun _ p => { p with audits := [⟨x.request 1 1, u ++ [z], 0⟩] :: p.audits })
      fun j hj s' e _ => ?_) fun o' s' ⟨e, e'⟩ => ?_
    · rw [← e]
      refine if_pos ⟨(mem_sdiff.1 hj).2, ?_⟩
      rw [e]
      simpa [Local.MayAudit, audits j hj, refused j hj] using closes_last.2 ⟨ha, ref⟩
    subst e e'
    rw [← R.same.1] at sound
    exact ends_bind (ends_ask (Post := fun o _ => o = .truth True) (if_pos ⟨F.sets.1, by simp [Session.request], fun j hj hc => by
      rw [putAll_in (mem_sdiff.2 ⟨hj, hc⟩)]; exact List.mem_cons_self⟩) (congrArg _ (eq_true (List.forall_mem_singleton.2 sound))))
      fun _ _ e => ends_pure (by rw [if_pos c, e])
  · obtain rfl : z = .pass := (if_neg c).mp l
    obtain ⟨i, hi⟩ := (online_of_fits F (r := x.request 1 1) rfl).honest
    refine ends_bind (ends_toAll x.O _ (fun D o s' => s' = s ∧ (D.Nonempty → o = .refused)) ⟨rfl, by simp⟩
      fun D _ j hj _ _ s' e => ?_) fun o' s' ⟨e, e'⟩ => ?_
    · rw [e.1]
      exact ends_ask (if_neg fun d => not_refuses_pass (closes_last.1 ((refused j hj _).1 (d.2.2.2.2 _ List.mem_cons_self).1)).2)
        ⟨rfl, fun _ => rfl⟩
    subst e
    refine ends_bind (ends_ask (Post := fun o _ => o = .refused) (if_neg fun d => ?_) rfl)
      fun _ _ e => ends_pure (by rw [if_neg c, e, e' ⟨i, hi⟩])
    simpa [audits i hi] using d.2.2 i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2
/-- What the coordinator does after the two first batches. -/
def thenAudit (x : Session E.Γ E.ρ) : Driver E.Γ E.ρ (Option Sig × Answer E.ρ × Answer E.ρ) := do
  let (o, v) ← run E.H E.Γ E.ρ E.C E.pk (x.request 1 1) 0
  pure (o, ← toAll E.Γ E.ρ E.C x.O (.audit · [⟨x.request 1 1, v, 0⟩]), ← ask E.Γ E.ρ (.audited x.O [⟨x.request 1 1, v, 0⟩]))
end Runs

open Runs Common Robust.Completes ExactSeeds.Proof.Loop in
theorem audited : Audited := fun H Γ ρ C cap a s x F r hr => by
  let E : Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  let G (r : (Option Sig × Answer ρ × Answer ρ) × E.St) : Prop :=
    r.1.2 = if r.1.1 = none then (.done, .truth True) else (.refused, .refused)
  have := (same_first (E := E) F (thenAudit (E := E) x) G (fun _ _ _ => pure True) fun kp f m h p p' _ => by
    obtain ⟨q, st, e, R⟩ := ends_bind (f := fun q => match q with
        | (o, v) => do
          pure (o, ← toAll Γ ρ C x.O (.audit · [⟨x.request 1 1, v, 0⟩]), ← ask Γ ρ (.audited x.O [⟨x.request 1 1, v, 0⟩])))
      (ends_run (ready_request (E := E) F h p p')) fun _ _ R => ends_audit (E := E) F R
    erw [e]
    exact .of_eq ((map_pure _ _).trans (congrArg pure (eq_true R)))).env_law Env.closed
  have e : (play H C cap a s (signAudited H C · x)).map G = PMF.pure True := by
    unfold play signAudited opening
    rw [← law_map]
    simp only [bind_assoc]
    refine Eq.trans this ?_
    change LowerBounds.Exact.law _ = _
    simp only [law_bind, law_pure, PMF.bind_const]
  have mem := (PMF.mem_support_map_iff G _ _).2 ⟨r, hr, rfl⟩
  rw [e, PMF.mem_support_pure_iff] at mem
  exact of_eq_true mem
end ExactSeeds.Robust.Proof
