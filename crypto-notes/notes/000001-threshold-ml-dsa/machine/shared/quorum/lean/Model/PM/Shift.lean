import Model.PM.Stmt
/-! The shift stays, and before it t is not read. -/
namespace E2E.PM.Sh
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PF2.Lw
attribute [local irreducible] unifT draws tab iid keyLaw matLaw xaLaw

section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (n : Nat) (t : List Fq)
noncomputable def stM : Step (SM × Table Bytes Y) Lighter.CallS Lighter.AnsS := wrap (srvT H E ρ sd m srcH true t) (lazy (univ Y))
theorem stM_early (t' : List Fq) (s) (q : Lighter.CallS) (h : earlyS q = 0) (g) : (stM H E ρ sd m t s q).E g = (stM H E ρ sd m t' s q).E g := by
  cases q with
  | base c =>
    cases c with
    | hash x => simp only [stM, wrap, srvT, srv]
    | key => simp only [stM, wrap, srvT, srv]
    | convert V => simp only [stM, wrap, srvT, srv, Lighter.Layer.simLaws]
    | _ => cases h
  | _ => cases h
abbrev SD := (Option (List Fq) × SW × SM) × Option (List Fq) × Table Bytes Y
def RelM (s : SW × SM × Table Bytes Y) (s' : SD) : Prop := s'.1.2.1 = s.1 ∧ s'.1.2.2 = s.2.1 ∧ s'.2.2 = s.2.2 ∧
  ((s.1.2.2.2.e = none ∧ s'.1.1 = none ∧ s'.2.1 = none) ∨ ∃ e, s.1.2.2.2.e = some e ∧ s'.1.1 = some t ∧ s'.2.1 = some (shiftOf (E.xa ρ) e))
theorem E_goM (ot o : Option (List Fq)) (w : SW) (l : SM) (τ : Table Bytes Y) (q : Q2)
    (G : (A2 × Option (List Fq) × SW × SM) × Option (List Fq) × Table Bytes Y → Rat) :
    (((liftB ((funW (E.xa ρ) ρ (ot.getD []) n w q).via (srvT H E ρ sd m srcH true (ot.getD [])) l)).map fun r => (r.1.1, ot, r.1.2, r.2)).run
      (wrap (feed fun _ => t) (lazy (univ Y))) (o, τ)).E G =
    ((funW (E.xa ρ) ρ (ot.getD []) n w q).run (stM H E ρ sd m (ot.getD [])) (l, τ)).E fun r => G ((r.1.1, ot, r.1.2, r.2.1), o, r.2.2) := by
  rw [E_run_map, E_liftB]
  exact E_run_via (srvT H E ρ sd m srcH true (ot.getD [])) (lazy (univ Y)) (funW (E.xa ρ) ρ (ot.getD []) n w q) l τ
    fun r => G ((r.1.1, ot, r.1.2, r.2.1), o, r.2.2)
theorem stepM (s : SW × SM × Table Bytes Y) (s' : SD) (q : Q2) (h : RelM E ρ t s s') (f : A2 × SW × SM × Table Bytes Y → Rat) (f' : A2 × SD → Rat)
    (hf : ∀ a u u', RelM E ρ t u u' → f (a, u) ≤ f' (a, u')) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (funW (E.xa ρ) ρ t n) (stM H E ρ sd m t) s q).E f ≤
      (wrap (funM H E ρ sd m n) (wrap (feed fun _ => t) (lazy (univ Y))) s' q).E f' := by
  obtain ⟨w, l, τ⟩ := s
  obtain ⟨⟨ot, w', l'⟩, o, τ'⟩ := s'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3
  by_cases hq : IsShift q
  · obtain ⟨e, rfl⟩ : ∃ e, q = .kg (.shift e) := by
      cases q with
      | kg c => cases c with | shift e => exact ⟨e, rfl⟩ | _ => exact hq.elim
      | _ => exact hq.elim
    rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e', a, rfl, rfl⟩
    · rw [wrap, wrap, E_map, E_map]
      simp only [funM, run, E_bind]
      rw [wrap, E_map]
      simp only [feed, Option.isSome_none, Bool.false_eq_true, if_false, run, E_pure]
      rw [E_goM H E ρ sd m n t (some t)]
      simp only [Option.getD_some, funW]
      split
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e, rfl, rfl, rfl⟩⟩
      · simp only [E_run_fail]; exact Rat.le_refl
    · rw [wrap, E_map]
      simp only [funW, a, Option.isNone_some, Bool.false_eq_true, and_false, if_false, E_run_fail]
      exact E_nonneg _ h0
  · have eB : ∀ ot, funM H E ρ sd m n (ot, w', l') q = (liftB ((funW (E.xa ρ) ρ (ot.getD []) n w' q).via
        (srvT H E ρ sd m srcH true (ot.getD [])) l')).map fun r => (r.1.1, ot, r.1.2, r.2) := fun ot => by
      unfold funM
      split
      · exact (hq trivial).elim
      · rfl
    rw [wrap, wrap, E_map, E_map, eB, E_goM]
    rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e', a, rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := early_W (E.xa ρ) ρ t [] n w' q hq a
      rw [Option.getD_none, ← e1, same_run (c := earlyS) (stM_early H E ρ sd m t []) e2]
      exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inl ⟨hr.trans a, rfl, rfl⟩⟩
    · exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e', hr.trans a, rfl, rfl⟩⟩
noncomputable def lastM (o : Option (List Fq)) (x : Sol ⊕ Sis) (τ : Table Bytes Y) : Rat :=
  ((checkM E.sb (E.xa ρ) (addL t (o.getD [])) x).run (lazy (univ Y)) τ).E fun u => ind u.1
theorem to_bodyM (A : Adv2) : solved H E ρ sd m t (coreW E ρ t n A) ≤ goodM H E ρ sd m t n A := by
  have l0 : ∀ o x τ, 0 ≤ lastM E ρ t o x τ := fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _
  unfold solved goodM win
  rw [E_run_bind, E_run_bind]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (feed fun _ => t) (lazy (univ Y)) (bodyM H E ρ sd m n A) none []
    fun r => lastM E ρ t r.2.1 r.1 r.2.2).symm)
  refine Rat.le_trans (le_of_eq' (E_run_via (srvT H E ρ sd m srcH true t) (lazy (univ Y)) (coreW E ρ t n A) sM0 []
    fun r => (((endM H E ρ sd m t r.1.2 r.1.1 r.2.1).bind (checkM E.sb (E.xa ρ) (addL t ((r.1.2.map (shiftOf (E.xa ρ))).getD [])))).run
      (lazy (univ Y)) r.2.2).E fun u => ind u.1)) ?_
  unfold coreW bodyM
  rw [E_run_map, E_run_bind]
  refine Rat.le_trans (le_of_eq' (E_run_via (funW (E.xa ρ) ρ t n) (stM H E ρ sd m t) A sW0 (sM0, [])
    fun r => (((endM H E ρ sd m t r.2.1.2.2.2.e r.1 r.2.2.1).bind (checkM E.sb (E.xa ρ) (addL t ((r.2.1.2.2.2.e.map (shiftOf (E.xa ρ))).getD [])))).run
      (lazy (univ Y)) r.2.2.2).E fun u => ind u.1)) ?_
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (funM H E ρ sd m n) (wrap (feed fun _ => t) (lazy (univ Y))) A _ (none, [])
    fun r => ((liftB (endM H E ρ sd m (r.2.1.1.getD []) r.2.1.2.1.2.2.2.e r.1 r.2.1.2.2)).run
      (wrap (feed fun _ => t) (lazy (univ Y))) r.2.2).E fun u => lastM E ρ t u.2.1 u.1 u.2.2).symm)
  refine run_sim (RelM E ρ t) (stepM H E ρ sd m n t) A _ _ ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩ _ _ (fun x u u' h => ?_)
    fun _ => E_nonneg _ fun _ => l0 _ _ _
  obtain ⟨w, l, τ⟩ := u
  obtain ⟨⟨ot, w', l'⟩, o, τ'⟩ := u'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h2 h3
  rw [E_run_bind]
  rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e, a, rfl, rfl⟩
  · simp only [endM, a, E_run_fail]
    exact E_nonneg _ fun _ => l0 _ _ _
  · rw [E_liftB, Option.getD_some, a]
    exact Rat.le_refl
end
theorem succ_ixM (H : AnaL) (n : Nat) (A : Env → Adv2) :
    succKM (koM H n A) = ixLaw.E fun i => H.ana.simW.E fun m => goodM H i.E i.k.rho i.sd m (tOf i.A i.s) n (A i.E) := by
  have h : succKM (koM H n A) = (unifT Sb).E fun sb => matLaw.E fun M => keyLaw.E fun s => xaLaw.E fun xa => (draws unifP 0 12).E fun sd =>
      H.ana.simW.E fun m => goodM H (Ix.E ⟨sb, s, sd, M, xa⟩) (Ix.k ⟨sb, s, sd, M, xa⟩).rho sd m (tOf M s) n (A (Ix.E ⟨sb, s, sd, M, xa⟩)) := by
    unfold succKM
    refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun s => ?_
    rw [PK.out_sysH]
    simp only [shiftedM, koM, via, Prog.bind, run, E_bind, id]
    refine E_congr _ fun xa => E_congr _ fun sd => E_congr _ fun m => ?_
    unfold goodM win
    rw [Ix.mat]
    rfl
  rw [h, E_ix]
  refine E_congr _ fun sb => ?_
  rw [E_comm]
  refine E_congr _ fun s => ?_
  exact (E_congr _ fun M => E_comm ..).trans (E_comm ..)
end E2E.PM.Sh
namespace E2E.PM
theorem stShift : StShift := ⟨fun H E ρ sd m t n A => Sh.to_bodyM H E ρ sd m n t A, Sh.succ_ixM⟩
end E2E.PM
