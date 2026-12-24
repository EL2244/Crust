import Model.PF2.LowA
/-! The adversary against the functionality with phases: the shift stays, and before it t is not read. -/
namespace E2E.PF2.Lw
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT draws tab iid

def IsShift : Q2 → Prop | .kg (.shift _) => True | _ => False
macro "ends_tac" : tactic => `(tactic| repeat' (first | exact ends_fail _ | rfl | split | (refine Ends.map _ fun _ => ?_; try dsimp only) | (refine Ends.bind _ fun _ => ?_; try dsimp only) | (intro _; try dsimp only)))
theorem keeps (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) (h : ¬ IsShift q) :
    Ends (fun r => r.2.2.2.2.e = s.2.2.2.e) (funW A ρ t n s q) := by
  cases q with
  | kg c =>
    cases c with
    | shift e => exact absurd trivial h
    | first => simp only [funW]; ends_tac
    | tie V => simp only [funW]; ends_tac
  | hash x => simp only [funW]; ends_tac
  | sample f K H xk => simp only [funW]; ends_tac
  | psi b I M kn ts => simp only [funW]; ends_tac
  | test b I => simp only [funW]; ends_tac
  | chalIx b I g => simp only [funW]; ends_tac
  | encResp b I i j => simp only [funW]; ends_tac
  | key b I i j x => simp only [funW]; ends_tac
macro "bud_tac" : tactic => `(tactic| repeat' (first | exact budget_fail _ _ | exact True.intro | split | (refine bud_map _ ?_) | (refine ⟨Nat.le_refl _, fun _ => ?_⟩; try dsimp only) | (intro _; try dsimp only)))
theorem early_W (A : Mat) (ρ : Rho) (t t' : List Fq) (n : Nat) (s : SW) (q : Q2) (h : ¬ IsShift q) (he : s.2.2.2.e = none) :
    funW A ρ t n s q = funW A ρ t' n s q ∧ Budget earlyS (funW A ρ t n s q) 0 := by
  cases q with
  | kg c =>
    cases c with
    | shift e => exact absurd trivial h
    | first => exact ⟨rfl, by simp only [funW]; bud_tac⟩
    | tie V => exact ⟨rfl, by simp only [funW]; bud_tac⟩
  | hash x => exact ⟨rfl, by simp only [funW, askH, upH]; bud_tac⟩
  | sample f K H xk =>
    refine ⟨rfl, ?_⟩
    simp only [funW]
    rw [if_pos fun c => by have := c.2.2.2.1; rw [he] at this; cases this]
    exact budget_fail _ _
  | psi b I M kn ts =>
    have e : ∀ u, funW A ρ u n s (.psi b I M kn ts) = Prog.fail := fun u => by
      simp only [funW, he]
      split
      · rename_i c; cases c
      · rfl
    rw [e, e]; exact ⟨rfl, budget_fail _ _⟩
  | test b I => exact ⟨rfl, by simp only [funW]; bud_tac⟩
  | chalIx b I g => exact ⟨rfl, by simp only [funW]; bud_tac⟩
  | encResp b I i j => exact ⟨rfl, by simp only [funW]; bud_tac⟩
  | key b I i j x => exact ⟨rfl, by simp only [funW]; bud_tac⟩
theorem fin_sh (E : Env) (ρ : Rho) (t : List Fq) (kr : KSt) (o : Sg) {e : Nat → Fq} (h : kr.e = some e) :
    Ends (fun x => x.sh = vq ((shiftOf (E.xa ρ) e).getD · 0)) (finW E ρ t kr o) := by
  simp only [finW, h]
  split
  · exact Ends.map _ fun _ => rfl
  · exact ends_fail _

section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat) (t : List Fq)
abbrev SB := (Option (List Fq) × SW × SL) × Option (List Fq) × Table Bytes Y
def Rel (s : SW × S2) (s' : SB) : Prop := s'.1.2.1 = s.1 ∧ s'.1.2.2 = (s.2.1, s.2.2.1) ∧ s'.2.2 = s.2.2.2 ∧
  ((s.1.2.2.2.e = none ∧ s'.1.1 = none ∧ s'.2.1 = none) ∨ ∃ e, s.1.2.2.2.e = some e ∧ s'.1.1 = some t ∧ s'.2.1 = some (shiftOf (E.xa ρ) e))
/-- One step of the forger with ot, o and the value u of t. -/
theorem E_go (ot o : Option (List Fq)) (w : SW) (l : SL) (τ : Table Bytes Y) (q : Q2) (G : (A2 × Option (List Fq) × SW × SL) × Option (List Fq) × Table Bytes Y → Rat) :
    (((liftB (served H E (E.xa ρ) sd m y (ot.getD []) l (funW (E.xa ρ) ρ (ot.getD []) n w q))).map fun r => (r.1.1, ot, r.1.2, r.2)).run
      (wrap (feed fun _ => t) (lazy (univ Y))) (o, τ)).E G =
    ((funW (E.xa ρ) ρ (ot.getD []) n w q).run (stS H E (E.xa ρ) sd m y (ot.getD [])) (l.1, l.2, τ)).E fun r =>
      G ((r.1.1, ot, r.1.2, r.2.1, r.2.2.1), o, r.2.2.2) := by
  rw [E_run_map, E_liftB, E_served]
theorem step (s : SW × S2) (s' : SB) (q : Q2) (h : Rel E ρ t s s') (f : A2 × SW × S2 → Rat) (f' : A2 × SB → Rat)
    (hf : ∀ a u u', Rel E ρ t u u' → f (a, u) ≤ f' (a, u')) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (funW (E.xa ρ) ρ t n) (stS H E (E.xa ρ) sd m y t) s q).E f ≤
      (wrap (funB H E ρ sd m y n) (wrap (feed fun _ => t) (lazy (univ Y))) s' q).E f' := by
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
      simp only [funB, run, E_bind]
      rw [wrap, E_map]
      simp only [feed, Option.isSome_none, Bool.false_eq_true, if_false, run, E_pure]
      rw [E_go H E ρ sd m y n t (some t)]
      simp only [Option.getD_some, funW]
      split
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e, rfl, rfl, rfl⟩⟩
      · simp only [E_run_fail]; exact Rat.le_refl
    · rw [wrap, E_map]
      simp only [funW, a, Option.isNone_some, Bool.false_eq_true, and_false, if_false, E_run_fail]
      exact E_nonneg _ h0
  · have eB : ∀ ot, funB H E ρ sd m y n (ot, w', p, l) q = (liftB (served H E (E.xa ρ) sd m y (ot.getD []) (p, l)
        (funW (E.xa ρ) ρ (ot.getD []) n w' q))).map fun r => (r.1.1, ot, r.1.2, r.2) := fun ot => by
      unfold funB
      split
      · exact (hq trivial).elim
      · rfl
    rw [wrap, wrap, E_map, E_map, eB, E_go]
    rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e', a, rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := early_W (E.xa ρ) ρ t [] n w' q hq a
      rw [Option.getD_none, ← e1, same_run (c := earlyS) (stS_early H E (E.xa ρ) sd m y t []) e2]
      exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inl ⟨hr.trans a, rfl, rfl⟩⟩
    · exact (keeps (E.xa ρ) ρ t n w' q hq).le _ _ fun r hr => hf _ _ _ ⟨rfl, rfl, rfl, .inr ⟨e', hr.trans a, rfl, rfl⟩⟩
/-- The forger once xa, sd, the first answer and y are drawn. -/
noncomputable def body (A : Adv2) : FB2 Sol :=
  (A.via (funB H E ρ sd m y n) (none, sW0, .init, ⟨[], [], 1, 0, fun _ => .done⟩)).bind fun r =>
    (liftB (served H E (E.xa ρ) sd m y (r.2.1.getD []) r.2.2.2 (finW E ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1))).map fun x => toSol x.1
theorem to_body (A : Adv2) (c : Lighter.Sol → Table Bytes Y → Rat) (c' : Option (List Fq) → Sol → Table Bytes Y → Rat) (h0 : ∀ a b d, 0 ≤ c' a b d)
    (hc : ∀ e x τ, x.sh = vq ((shiftOf (E.xa ρ) e).getD · 0) → c x τ ≤ c' (some (shiftOf (E.xa ρ) e)) (toSol x) τ) :
    ((advW E ρ t n A).run (stS H E (E.xa ρ) sd m y t) (.init, ⟨[], [], 1, 0, fun _ => .done⟩, [])).E (fun r => c r.1 r.2.2.2) ≤
      (((body H E ρ sd m y n A).via (feed fun _ => t) none).run (lazy (univ Y)) []).E fun r => c' r.1.2 r.1.1 r.2 := by
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (feed fun _ => t) (lazy (univ Y)) (body H E ρ sd m y n A) none []
    fun r => c' r.2.1 r.1 r.2.2).symm)
  unfold advW body
  rw [E_run_bind, E_run_bind]
  refine Rat.le_trans (le_of_eq' (E_run_via (funW (E.xa ρ) ρ t n) (stS H E (E.xa ρ) sd m y t) A sW0 _
    fun r => ((finW E ρ t r.2.1.2.2.2 r.1).run (stS H E (E.xa ρ) sd m y t) r.2.2).E fun u => c u.1 u.2.2.2)) ?_
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (funB H E ρ sd m y n) (wrap (feed fun _ => t) (lazy (univ Y))) A _ (none, [])
    fun r => (((liftB (served H E (E.xa ρ) sd m y (r.2.1.1.getD []) r.2.1.2.2 (finW E ρ (r.2.1.1.getD []) r.2.1.2.1.2.2.2 r.1))).map
      fun x => toSol x.1).run (wrap (feed fun _ => t) (lazy (univ Y))) r.2.2).E fun u => c' u.2.1 u.1 u.2.2).symm)
  refine run_sim (Rel E ρ t) (step H E ρ sd m y n t) A _ _ ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩ _ _ (fun x u u' h => ?_)
    fun _ => E_nonneg _ fun _ => h0 _ _ _
  obtain ⟨w, p, l, τ⟩ := u
  obtain ⟨⟨ot, w', l'⟩, o, τ'⟩ := u'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h2 h3
  rcases h4 with ⟨a, rfl, rfl⟩ | ⟨e, a, rfl, rfl⟩
  · simp only [finW, a, E_run_fail]
    exact E_nonneg _ fun _ => h0 _ _ _
  · rw [E_run_map, E_liftB, E_served, Option.getD_some]
    exact (fin_sh E ρ t _ x a).le _ _ fun r hr => hc e _ _ hr
end
end E2E.PF2.Lw
