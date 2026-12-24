import Model.SG.Same
import Model.AR.Main
/-! The cap on key generations shrinks by the number of places that stay honest, under adaptive corruption. -/
namespace E2E.SG
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX E2E.AR E2E.SK
attribute [local irreducible] unifT
variable {K : Kem1} {α : Type} {cap : Caps} {E : Env} {np k g m : Nat} {named : Bool} {a : ZA K}

noncomputable def fewA (g : Nat) (fin : EndA K α) : EndA K α := fun E o U s => if Few g s then fin E o U s else .ret false
theorem onlyH_fewA {fin : EndA K α} (h : OnlyHA fin) : OnlyHA (fewA g fin) := fun E o U s => by
  unfold fewA; split
  · exact h ..
  · trivial
def DueA (a : ZA K) (q : RCmdA K) (P : RProc K) (rid : Y) : Prop := ∃ x, q = .c x ∧ Due a.s x P rid ∧ ¬ Cor a.U P.p
theorem Due.late {x P rid} (n : ¬ ∃ p, partySlot a.s x = some p ∧ Cor a.U p) (d : Due a.s x P rid) : DueA a (.c x) P rid :=
  ⟨x, rfl, d, fun c => n ⟨_, by obtain ⟨⟨_, _, _, _, rfl, e⟩, -⟩ := d; simp only [partySlot, e, Option.map_some], c⟩⟩
attribute [local irreducible] rctrl in
theorem same_late (le : k ≤ cap.kg) (q : RCmdA K) (r : ∀ P rid, DueA a q P rid → rid ∈ a.s.kgs ∨ a.s.kgs.length < k) :
    rctrlA cap E np named a q = rctrlA { cap with kg := k } E np named a q := by
  cases q with
  | corrupt p => rfl
  | c x =>
    unfold rctrlA; dsimp only
    refine ite_congr rfl (fun _ => rfl) fun n => ?_
    have e := fun U => same_ctrl (U := U) (E := E) le np named x fun P rid d => r P rid (d.late n)
    cases x <;> simp only [e]
attribute [local irreducible] rctrl in
theorem kg_late {l : Y → Prop} (e : Each l a.s.kgs) (q : RCmdA K) (r : ∀ P rid, DueA a q P rid → l rid) :
    All (fun u => Each l u.2.s.kgs) (rctrlA cap E np named a q) := by
  cases q with
  | c x =>
    by_cases n : ∃ p, partySlot a.s x = some p ∧ Cor a.U p
    · rw [show rctrlA cap E np named a (.c x) = .ret (.a .quiet, a) from if_pos n]; exact e
    rcases ctrl_cases cap E np named a x with y | ⟨c, -, y⟩ | ⟨U, j, y⟩ <;> rw [y]
    · exact e
    · intro v; cases v <;> first | exact All.fail _ | exact e
    · exact (all_up (kg_ctrl e np named x fun P rid d => r P rid (d.late n))).bind fun _ h => h
  | corrupt p =>
    unfold rctrlA; dsimp only
    split
    · rcases free_cases a p with y | ⟨-, y⟩ <;> rw [y] <;> exact e
    · split
      · intro v; cases v <;> first | exact All.fail _ | exact e
      · exact e
theorem Stays.more {U U' : Setup} (h : Stays U m) (l : More U U') : Stays U' m := by obtain ⟨_, _, rfl, -⟩ := l; exact h
theorem full_late {c : Cx} {x b U z q P rid} (J : En.Joint c a x b U z) (h : Stays a.U m) (d : DueA a q P rid) : Full m a.s rid := by
  obtain ⟨_, -, ⟨⟨_, _, _, _, -, hP⟩, d1, d2, d3, d4, d5, d6⟩, n⟩ := d
  obtain ⟨Q, _, ρ, co, rfl, -, -, rfl | ⟨⟨-, -, -, -, _, -, -, e⟩, -⟩⟩ := (J.inv.procs P (List.mem_of_getElem? hP) n).live rid d2 d1 d5
  · have r := co.pr.round
    rw [csOf_none d3, List.length_map] at r
    exact full_of h co.static.ok d4 co.static.admit (J.inv.inv.toInv0.opens co (by omega))
  · rw [e] at d3; cases d3
theorem many (c : Cx) (fin : EndA K α) (T) (x : SB K) (d : ¬ Few g a.s) : En.valL c (fewA g fin c.E) T a x ≤ 0 :=
  E_le_const _ Rat.le_refl fun r hr => by
    rw [fewA, if_neg (c := Few g _) fun b => d (b.back (En.all_supp (via_later c.cap c.E c.np c.named a T) hr).2), ite_self, En.E_false]
    exact Rat.le_refl
def cut (c : Cx) (m : Nat) : Cx := { c with cap := { c.cap with kg := c.cap.kg / m } }
attribute [local irreducible] rctrlA in
theorem fewA_le {c : Cx} (hm : 0 < m) (fin : EndA K α) (T : Prog (RCmdA K) (RAnsA K) α) : ∀ a x b U z, En.Joint (cut c m) a x b U z → Stays a.U m →
    Each (Full m a.s) a.s.kgs → En.valL c (fewA c.cap.kg fin c.E) T a x ≤ En.valL (cut c m) (fin c.E) T a x := by
  have low := fun T a x d => Rat.le_trans (many (a := a) (g := c.cap.kg) c fin T x d) (En.valL_nonneg (cut c m) (fin c.E) T a x)
  induction T with
  | ret o =>
    intro a x b U z _ _ _
    by_cases f : Few c.cap.kg a.s
    · simp only [En.valL, via, run, E_pure, fewA, if_pos f]; exact Rat.le_refl
    · exact low _ _ _ f
  | coin d _ ih => intro a x b U z J h e; simp only [En.valL, via, run, E_bind]; exact E_mono _ fun v => ih v a x b U z J h e
  | ask q f ih =>
    intro a x b U z J h e
    by_cases w : Few c.cap.kg a.s
    case neg => exact low _ _ _ w
    rw [En.valL_ask, En.valL_ask, same_late (Nat.div_le_self _ m) q fun _ _ d => w.room hm J.inv.inv.kgs.2.1 e (full_late J h d)]
    refine sub_le _ (Rat.le_trans (le_of_eq' (En.on_supp (p := fun r => Each (Full m a.s) r.1.2.s.kgs ∧ Later a r.1.2) (fun r hr =>
      ⟨En.all_supp (kg_late e q fun _ _ d => full_late J h d) hr, En.all_supp (rctrlA_later _ _ _ _ a q) hr⟩) _))
      (Rat.le_trans (En.step_le (steps K) J q _ (fun _ => 0) (fun r r' _ _ p => En.ite_le (fun y => ?_) Rat.le_refl)
        (fun r d => En.ite_le (fun _ => ?_) Rat.le_refl) (fun _ => Rat.le_refl) fun _ _ _ => En.stable_const 0) (le_of_eq' (E_zero _))))
    · have := ih r.1.1 _ _ _ _ _ p (h.more y.2.1) fun v u => (y.1 v u).mono y.2.2
      grind
    · have := En.lost c (fewA c.cap.kg fin c.E) (f r.1.1) _ r.2 d; have := En.valL_nonneg (cut c m) (fin c.E) (f r.1.1) r.1.2 r.2
      grind
/-- **If few places have run key generations, fewer key generations have passed.** -/
theorem fewerA (cd : Codec) {U : Setup} {nk cm : Nat} (sm : np ≤ 2 ^ 120) (hm : 0 < m) (h : Stays U m) (A : RAdvA K α) (fin : EndA K α) :
    rplayA U cap np named BorneA A (fewA cap.kg fin) (boxLE K cd nk cm) ≤
      rplayA U { cap with kg := cap.kg / m } np named BorneA A fin (boxLE K cd nk cm) := by
  rw [En.rplayA_eq cd U _ np nk cm named sm, En.rplayA_eq cd U _ np nk cm named sm]
  exact E_mono _ fun E => fewA_le (c := ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) hm fin (A E) _ _ _ _ _ (En.joint0 _ U) h nofun

end E2E.SG
