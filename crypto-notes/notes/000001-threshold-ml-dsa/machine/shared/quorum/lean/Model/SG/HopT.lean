import Model.SG.Spent
import Model.TR.Main
/-! The cap on key generations shrinks by the number of honest places (store with a table). -/
namespace E2E.SG.T
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.TR
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {s : RWorld K} {g m : Nat}

theorem full_due {c : Cx} {x σ z q P rid} (J : RInv c s x σ z) (h : Stays c.U m) (d : Due s q P rid) : Full m s rid := by
  obtain ⟨⟨_, _, _, _, -, hP⟩, d1, d2, d3, d4, d5, d6⟩ := d
  obtain ⟨Q, _, ρ, co, rfl, -, -, rfl | ⟨⟨-, -, -, -, _, -, -, e⟩, -⟩⟩ := (J.procs P (List.mem_of_getElem? hP)).live rid d2 d1 d5
  · have r := co.pr.round
    rw [csOf_none d3, List.length_map] at r
    exact full_of h co.static.ok d4 co.static.admit (J.inv.toInv0.opens co (by omega))
  · rw [e] at d3; cases d3
theorem many (c : Cx) (T) (x : SB K) (d : ¬ Few g s) : En.valL c (rforged (Spent c.U g) c.E) T s x ≤ 0 := by
  induction T generalizing s x with
  | ret a => simp only [En.valL, via, run, E_pure, spent_neg d, ite_self]; exact Rat.le_refl
  | coin e k ih => simp only [En.valL, via, run, E_bind]; exact E_le_const _ Rat.le_refl fun b _ => ih b x d
  | ask q k ih =>
    rw [En.valL_ask]
    exact E_le_const _ Rat.le_refl fun r hr => ih _ _ fun f => d (f.back (En.all_supp (En.log_grows c s q) hr))
def cut (c : Cx) (m : Nat) : Cx := { c with cap := { c.cap with kg := c.cap.kg / m } }
attribute [local irreducible] rstep in
theorem few_le {c : Cx} (hm : 0 < m) (h : Stays c.U m) (T : Prog (RCmd K) (RAns K) _) : ∀ s x σ z, RInv (cut c m) s x σ z → Each (Full m s) s.kgs →
    En.valL c (rforged (Spent c.U c.cap.kg) c.E) T s x ≤ En.valL (cut c m) (rforged (RSigned c.U) c.E) T s x := by
  have nn : ∀ (T : Prog (RCmd K) (RAns K) _) s x, 0 ≤ En.valL (cut c m) (rforged (RSigned c.U) c.E) T s x := fun _ _ _ =>
    E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  induction T with
  | ret o =>
    intro s x σ z _ _
    by_cases f : Few c.cap.kg s
    · simp only [En.valL, via, run, E_pure, spent_pos f]; exact Rat.le_refl
    · exact Rat.le_trans (many c _ x f) (nn ..)
  | coin d _ ih => intro s x σ z J e; simp only [En.valL, via, run, E_bind]; exact E_mono _ fun v => ih v s x σ z J e
  | ask q f ih =>
    intro s x σ z J e
    by_cases w : Few c.cap.kg s
    case neg => exact Rat.le_trans (many c _ x w) (nn ..)
    rw [En.valL_ask, En.valL_ask, same_ctrl (Nat.div_le_self _ m) _ _ q fun _ _ d => w.room hm J.inv.kgs.2.1 e (full_due J h d)]
    refine sub_le _ (Rat.le_trans (supp_le (p := fun r : (RAns K × RWorld K) × SB K => Each (Full m s) r.1.2.kgs ∧ s.log ⊆ r.1.2.log) (fun r hr =>
      ⟨En.all_supp (kg_ctrl e _ _ q fun _ _ d => full_due J h d) hr, En.all_supp (En.log_grows (cut c m) s q) hr⟩) _)
      (Rat.le_trans (keeps (cut c m) q _ x _ z (J.wake q) _ (fun _ => 0) (fun r r' p => ite_neg fun y => ?_) (fun r d => ite_neg fun _ => ?_)
        (fun _ => Rat.le_refl) fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))))
    · have := ih r.1.1 _ _ _ _ p.2 fun v u => (y.1 v u).mono y.2
      grind
    · have := En.lost c (rforged (Spent c.U c.cap.kg) c.E) (f r.1.1) _ r.2 d; have := nn (f r.1.1) r.1.2 r.2
      grind
theorem fewer (K : Kem1) [Tb K] : Fewer K (boxFSys K) := fun cd U cap _ np nk cm m named A sm h e => by
  subst e
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  have i1 : ∀ F : SB K → Rat, (boxFSys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := few_le (c := ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) h.1 h.2 (A E) {} ({}, {}) {} _ (En.rinv0 _) nofun
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind, E_map, E_bind]
  exact Rat.le_trans (le_of_eq' ((i1 _).trans (E_run_bind ..))) (Rat.le_trans a (le_of_eq' ((i1 _).trans (E_run_bind ..)).symm))

end E2E.SG.T
