import Model.QL.LowA
/-! The classical forger: t is asked for at the shift. -/
namespace E2E.QM.Lq
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2 E2E.PF2.Lw
attribute [local irreducible] unifT draws tab iid stS stO

section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat) (t : List Fq)
abbrev SD := SC × Option (List Fq) × Tb
def RelC (s : SW × WO × S2 × Tb) (s' : SD) : Prop := s'.1.2.1 = s.1 ∧ s'.1.2.2 = (s.2.1, s.2.2.1) ∧ s'.2.2 = s.2.2.2 ∧
  ((s.1.2.2.2.e = none ∧ s'.1.1 = none ∧ s'.2.1 = none) ∨ ∃ e, s.1.2.2.2.e = some e ∧ s'.1.1 = some t ∧ s'.2.1 = some (shiftOf (E.xa ρ) e))
theorem E_goC (ot o : Option (List Fq)) (w : SW) (l : WO × S2) (τ : Tb) (q : Q2) (G : (A2 × SC) × Option (List Fq) × Tb → Rat) :
    (((liftB (servedQ H E ρ sd m y (ot.getD []) l (funW (E.xa ρ) ρ (ot.getD []) n w q))).map fun r => (r.1.1, ot, r.1.2, r.2)).run
      (wrap (feed fun _ => t) (lazy (univ Y))) (o, τ)).E G =
    ((funW (E.xa ρ) ρ (ot.getD []) n w q).run (stO H E ρ sd m y (ot.getD [])) (l.1, l.2, τ)).E fun r =>
      G ((r.1.1, ot, r.1.2, r.2.1, r.2.2.1), o, r.2.2.2) := by
  rw [E_run_map, E_liftB, E_servedQ]
theorem funC_eq (ot : Option (List Fq)) (w : SW) (l : WO × S2) {q : Q2} (hq : ¬ IsShift q) : funC H E ρ sd m y n (ot, w, l) q =
    (liftB (servedQ H E ρ sd m y (ot.getD []) l (funW (E.xa ρ) ρ (ot.getD []) n w q))).map fun r => (r.1.1, ot, r.1.2, r.2) := by
  unfold funC
  split
  · exact (hq trivial).elim
  · rfl
theorem stepC (s : SW × WO × S2 × Tb) (s' : SD) (q : Q2) (h : RelC E ρ t s s') (f : A2 × SW × WO × S2 × Tb → Rat) (f' : A2 × SD → Rat)
    (hf : ∀ a u u', RelC E ρ t u u' → f (a, u) ≤ f' (a, u')) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (funW (E.xa ρ) ρ t n) (stO H E ρ sd m y t) s q).E f ≤
      (wrap (funC H E ρ sd m y n) (wrap (feed fun _ => t) (lazy (univ Y))) s' q).E f' := by
  obtain ⟨w, p, l, τ⟩ := s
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
      simp only [funC, run, E_bind]
      rw [wrap, E_map]
      simp only [feed, Option.isSome_none, Bool.false_eq_true, if_false, run, E_pure]
      rw [E_goC H E ρ sd m y n t (some t)]
      simp only [Option.getD_some, funW]
      split
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e, rfl, rfl, rfl⟩⟩
      · simp only [E_run_fail]; exact Rat.le_refl
    · rw [wrap, E_map]
      simp only [funW, a, Option.isNone_some, Bool.false_eq_true, and_false, if_false, E_run_fail]
      exact E_nonneg _ h0
  · rw [wrap, wrap, E_map, E_map, funC_eq H E ρ sd m y n ot w' (p, l) hq, E_goC]
    rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e', a, rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := early_W (E.xa ρ) ρ t [] n w' q hq a
      rw [Option.getD_none, ← e1, same_run (c := earlyS) (stO_early H E ρ sd m y t []) e2]
      exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inl ⟨hr.trans a, rfl, rfl⟩⟩
    · exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e', hr.trans a, rfl, rfl⟩⟩
/-- The classical forger once xa, sd, the first answer and y are drawn. -/
noncomputable def bodyC (A : Adv2) : FB2 Sol := (A.via (funC H E ρ sd m y n) sC0).bind (endC H E ρ sd m y)
theorem to_bodyC (A : Adv2) (c : Lighter.Sol → Tb → Rat) (c' : Option (List Fq) → Sol → Tb → Rat) (h0 : ∀ a b d, 0 ≤ c' a b d)
    (hc : ∀ e x τ, x.sh = vq ((shiftOf (E.xa ρ) e).getD · 0) → c x τ ≤ c' (some (shiftOf (E.xa ρ) e)) (toSol x) τ) :
    ((advW E ρ t n A).run (stO H E ρ sd m y t) ({}, sC0.2.2.2, [])).E (fun r => c r.1 r.2.2.2) ≤
      (((bodyC H E ρ sd m y n A).via (feed fun _ => t) none).run (lazy (univ Y)) []).E fun r => c' r.1.2 r.1.1 r.2 := by
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (feed fun _ => t) (lazy (univ Y)) (bodyC H E ρ sd m y n A) none []
    fun r => c' r.2.1 r.1 r.2.2).symm)
  unfold advW bodyC
  rw [E_run_bind, E_run_bind]
  refine Rat.le_trans (le_of_eq' (E_run_via (funW (E.xa ρ) ρ t n) (stO H E ρ sd m y t) A sW0 _
    fun r => ((finW E ρ t r.2.1.2.2.2 r.1).run (stO H E ρ sd m y t) r.2.2).E fun u => c u.1 u.2.2.2)) ?_
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (funC H E ρ sd m y n) (wrap (feed fun _ => t) (lazy (univ Y))) A sC0 (none, [])
    fun r => ((endC H E ρ sd m y (r.1, r.2.1)).run (wrap (feed fun _ => t) (lazy (univ Y))) r.2.2).E fun u => c' u.2.1 u.1 u.2.2).symm)
  refine run_sim (RelC E ρ t) (stepC H E ρ sd m y n t) A _ _ ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩ _ _ (fun x u u' h => ?_)
    fun _ => E_nonneg _ fun _ => h0 _ _ _
  obtain ⟨w, p, l, τ⟩ := u
  obtain ⟨⟨ot, w', l'⟩, o, τ'⟩ := u'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h2 h3
  rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e, a, rfl, rfl⟩
  · simp only [finW, a, E_run_fail]
    exact E_nonneg _ fun _ => h0 _ _ _
  · unfold endC
    dsimp only
    rw [E_run_map, E_liftB, E_servedQ, Option.getD_some]
    exact (fin_sh E ρ t _ x a).le _ _ fun r hr => hc e _ _ hr
end

/-- The end of the game of the forger. -/
noncomputable def lastC (E : Env) (M : Mat) (t : List Fq) (r : Sol × Option (List Fq)) : Prog Bytes Y Bool :=
  solCheck E.sb M (addL t (r.2.getD [])) r.1
noncomputable def goodC (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (t : List Fq) (A : Adv2) : Rat :=
  H.ana.simW.E fun m => (unifT Y).E fun y =>
    ((((bodyC H E ρ sd m y n A).via (feed fun _ => t) none).bind (lastC E (E.xa ρ) t)).run (lazy (univ Y)) []).E fun r => ind r.1
theorem sim_leC (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (s : Nat → Int) (A : Adv2) :
    KL.winSim E.sib (cutA (E.xa ρ)) H.ana.toSims 769537 (KL.abar (cutA (E.xa ρ)) s) sd
      (KL.lowP E.sib (cutA (E.xa ρ)) (outer E ρ (tOf (E.xa ρ) s) n A)) ≤ goodC H E ρ sd n (tOf (E.xa ρ) s) A := by
  have e : KL.abar (cutA (E.xa ρ)) s = vq ((tOf (E.xa ρ) s).getD · 0) := (LF.vq_tOf _ s).symm
  have u : unif (univ Y) = unifT Y := by unfold unifT; rfl
  rw [e, Lighter.Layer.winSim_eq, u]
  generalize tOf (E.xa ρ) s = t
  refine E_mono _ fun m => E_mono _ fun y => ?_
  have a := outer_le H E ρ sd m y n t A sC0.2.2.2
  have b := to_bodyC H E ρ sd m y n t A (chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)))
    (fun o x τ => ((lastC E (E.xa ρ) t (x, o)).run (lazy (univ Y)) τ).E fun u => ind u.1)
    (fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _) fun e x τ hx => check_le E _ _ _ x hx τ
  rw [E_run_bind]
  unfold stS stR at a
  exact Rat.le_trans a b
end E2E.QM.Lq
