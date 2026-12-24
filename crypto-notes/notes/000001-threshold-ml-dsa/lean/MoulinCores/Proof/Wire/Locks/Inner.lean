import MoulinCores.Proof.Wire.Locks.Drawn

/-! # The last values of the last sender are uniform -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-- The cell holds no last values. -/
def Cell.Outer : Cell → Prop | .inner _ => False | _ => True
/-- Two tables of cells that differ in last values alone. -/
def Agree (K K' : Cells R) : Prop := ∀ c, c.Outer → K c = K' c
/-- Last values are drawn at complete labels alone. -/
def Drawn (C : Finset p.Party) (B : Board R) (K : Cells R) : Prop := ∀ a v, K (.inner (a, v)) ≠ none →
  ∃ J, B.jobs (.release a v) = some J ∧ crowd C J ⊆ B.who (.release a v)
def InnerRel (C : Finset p.Party) (s t : St R × Cells R) : Prop := s.1 = t.1 ∧ Agree s.2 t.2 ∧ Drawn C s.1.B s.2

theorem agree_read {K K' : Cells R} (e : Agree K K') {c : Cell} (hc : c.Outer) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree r.2 r'.2 ∧ r.2 c = some r.1 ∧ r'.2 c = some r.1 ∧ ∀ c', c' ≠ c → r.2 c' = K c' ∧ r'.2 c' = K' c') 1 0
      (ro (Cell.law R) c K) (ro (Cell.law R) c K') := by
  rcases h : K c with _ | y
  · rw [ro_none _ h, ro_none _ ((e c hc).symm.trans h)]
    refine coupled_maps _ fun y _ => ⟨rfl, fun c' h' => ?_, update_self c _ K, update_self c _ K', fun c' n => ⟨update_of_ne n .., update_of_ne n ..⟩⟩
    by_cases n : c' = c
    · subst n; simp only [update_self]
    · simp only [update_of_ne n, e c' h']
  · rw [ro_some _ h, ro_some _ ((e c hc).symm.trans h)]
    exact Coupled.pure ⟨rfl, e, h, (e c hc).symm.trans h, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Drawn.step {B B' : Board R} {K K' : Cells R} (d : Drawn C B K) {l : Label} (hj : ∀ l', l' ≠ l → B'.jobs l' = B.jobs l')
    (hw : ∀ l', l' ≠ l → B'.who l' = B.who l') (hK : ∀ a v, Label.release a v ≠ l → K' (.inner (a, v)) = K (.inner (a, v)))
    (hl : ∀ a v, Label.release a v = l → K' (.inner (a, v)) ≠ none → ∃ J, B'.jobs l = some J ∧ crowd C J ⊆ B'.who l) : Drawn C B' K' := by
  intro a v h
  by_cases e : Label.release a v = l
  · exact e ▸ hl a v e h
  · rw [hj _ e, hw _ e]; exact d a v (hK a v e ▸ h)

theorem inner_sim : Sim (InnerRel C) (host (R := R) C C' [.secrets] .early) (host C C' [.secrets] .mid) := by
  rintro x ⟨S, K⟩ ⟨_, K'⟩ ⟨rfl, ag, dr⟩
  dsimp only at ag dr
  by_cases h : S.B.Allows C x
  swap
  · rw [mid_refuse h, mid_refuse h]; exact Coupled.pure ⟨rfl, rfl, ag, dr⟩
  cases x with
  | fix a y => rw [mid_fix h, mid_fix h]; exact Coupled.pure ⟨rfl, rfl, ag, dr⟩
  | hash z =>
    rcases e : S.B.set z with _ | y
    · rw [mid_hash h e, mid_hash h e]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl, ag, dr⟩
    · rw [mid_set h e, mid_set h e]; exact Coupled.pure ⟨rfl, rfl, ag, dr⟩
  | send j l J =>
    by_cases hl : ∀ a v, l ≠ .release a v
    · rw [mid_plain hl h, mid_plain hl h]
      exact coupled_maps _ fun m _ => ⟨rfl, rfl, ag, dr.step (fun _ n => noted_jobs n m) (fun _ n => noted_who n m) (fun _ _ _ => rfl)
        fun a v e => absurd e.symm (hl a v)⟩
    push Not at hl
    obtain ⟨a, v, rfl⟩ := hl
    have fresh : K (.inner (a, v)) = none := by
      by_contra n
      obtain ⟨J', e, hs⟩ := dr a v n
      rcases h.2.2.2.2 with e' | e'
      · rw [e] at e'; cases e'
      · rw [e] at e'; cases e'; exact h.2.1 (hs h.1)
    rw [host_secrets h, host_secrets h]
    refine coupled_seq (agree_read ag (c := .keys (a, v)) trivial) ?_
    rintro ⟨k, K₁⟩ ⟨_, K₁'⟩ ⟨rfl, ag₁, k₁, k₁', o₁⟩
    refine coupled_seq (agree_read ag₁ (c := .blinds (a, v)) trivial) ?_
    rintro ⟨β, K₂⟩ ⟨_, K₂'⟩ ⟨rfl, ag₂, b₂, b₂', o₂⟩
    dsimp only at *
    have k₂ : K₂ (.keys (a, v)) = some k := (o₂ (.keys (a, v)) nofun).1.trans k₁
    have k₂' : K₂' (.keys (a, v)) = some k := (o₂ (.keys (a, v)) nofun).2.trans k₁'
    have same (y : Lab) : K₂ (.inner y) = K (.inner y) := (o₂ (.inner y) nofun).1.trans (o₁ (.inner y) nofun).1
    refine Coupled.map ?_
    by_cases hc : (crowd C J).erase j ⊆ S.B.who (.release a v)
    swap
    · rw [release_open hc, release_open hc]
      refine coupled_binds _ fun r _ => coupled_binds _ fun u _ => coupled_maps _ fun o _ => ⟨rfl, rfl, ag₂, ?_⟩
      exact dr.step (fun _ n => noted_jobs (j := j) n u) (fun _ n => noted_who (J := J) n u) (fun _ _ _ => same _) fun a' v' e n => by
        cases e; exact absurd ((same _).trans fresh) n
    have full (sχ m T) {K₃ : Cells R} (e : ∀ y, y ≠ (a, v) → K₃ (.inner y) = K (.inner y)) :
        Drawn C (closing C C' S j a v J sχ m T).B K₃ :=
      dr.step (l := .release a v) (fun _ n => by rw [closing_jobs, update_of_ne n]) (fun _ n => by rw [closing_who, update_of_ne n])
        (fun _ _ n => e _ fun c => n (by cases c; rfl)) fun _ _ _ _ =>
          ⟨J, by rw [closing_jobs, update_self], by rw [closing_who, update_self]; exact subset_insert_iff.2 hc⟩
    rw [release_full (mode := .early) nofun k₂ b₂ hc, release_full (mode := .mid) nofun k₂' b₂' hc]
    refine coupled_binds _ fun r _ => ?_
    have nm : ¬ (Mode.mid = .early ∧ j ≠ lone C' J) := fun c => nomatch c.1
    simp only [if_neg nm, lawWith_pure, PMF.pure_bind, true_and]
    by_cases hj : j = lone C' J
    · have ne : ¬ (j ≠ lone C' J) := fun c => c hj
      simp only [if_neg ne, lawWith_pure, PMF.pure_bind]
      exact coupled_binds _ fun u _ => coupled_maps _ fun o _ => ⟨rfl, rfl, ag₂, full _ _ _ fun _ _ => same _⟩
    have ye : j ≠ lone C' J := hj
    have rd : lawWith (ro (Cell.law R)) (cell (.inner (a, v))) K₂ =
        (unif (Hid R)).map fun ι => (ι, update K₂ (.inner (a, v)) (some ι)) := (run_cell _ _).trans (ro_none _ ((same _).trans fresh))
    simp only [if_pos ye, lawWith_map, PMF.bind_const, PMF.bind_map, comp_def]
    erw [rd, PMF.bind_map]
    simp only [comp_def]
    generalize hid (ours C C' J _ r.1 a v - _) = X
    have cp : Coupled (fun (ι : Hid R) (u : Last R) => X - ι = hid u) 1 0 (unif (Hid R)) (unif (Last R)) := by
      refine Coupled.of_map (f := (X - ·)) (g := hid) (Rel := Eq) ?_
      rw [unif_map_sub, unif_hid]; exact Coupled.refl _
    refine coupled_seq cp fun ι u e => ?_
    rw [e]
    refine coupled_maps _ fun o _ => ⟨rfl, rfl, fun c hc => ?_, full _ _ _ fun y n => ?_⟩
    · exact (update_of_ne (fun e => by subst e; exact hc) ..).trans (ag₂ c hc)
    · exact (update_of_ne (fun e => n (by cases e; rfl)) ..).trans (same y)

theorem reads_anyOf (S : St R) (l : List (Hash R)) : Reads Cell.Outer (anyOf C' S l) := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    refine Reads.bind (Reads.map _ ?_) fun _ => ih.bind fun _ => trivial
    unfold keysAt
    split
    · exact Reads.map _ ⟨trivial, fun _ => trivial⟩
    · exact Reads.map _ ⟨trivial, fun _ => trivial⟩
    · trivial

theorem inner (_ : Fine (R := R) C C' ε) : Inner (R := R) C C' := fun D => by
  have c := (inner_sim (C := C) (C' := C')).run D (s := (({} : St R), fun _ => none)) (t := ({}, fun _ => none))
    ⟨rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩
  have w := c (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]
  have l := c (fun r => risk C' r.2) (fun r => risk C' r.2) (fun _ => PMF.coe_le_one _ _) fun r r' e => by
    obtain ⟨-, e, ag, -⟩ := e
    rw [risk, risk, ← e, lazy_congr (reads_anyOf _ _) ag]
  rw [one_mul, add_zero] at w l
  exact ⟨w, l⟩

end MoulinCores.Wire.Locks
