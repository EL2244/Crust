import Model.AM.UHit
import Model.AM.UStatic
import Model.PE.LawGen
set_option synthInstance.maxSize 512
namespace E2E.AD.UB
open MM Fields Classical Skel Skel.Dist
attribute [local irreducible] Par.step unifT

def complete {β : Type} (d : Dist β) : Dist (Option β) where
  atoms := d.atoms.map (fun p => (some p.1, p.2)) ++ [(none, 1 - d.mass)]
  nn p hp := by
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact d.nn q hq
    · rw [List.mem_singleton.1 h]; have := d.mass_le_one; grind
  le1 := by
    have : Skel.lsum d.atoms (fun p => p.2) = d.mass := by unfold mass E; simp
    rw [Skel.lsum_append, Skel.lsum_map, this]; simp only [Skel.lsum_cons, Skel.lsum_nil]; grind
theorem E_complete {β : Type} (d : Dist β) (f : Option β → Rat) :
    (complete d).E f = d.E (fun b => f (some b)) + (1 - d.mass) * f none := by
  unfold complete E; rw [Skel.lsum_append, Skel.lsum_map]; simp

def BadC (D : Id → Bool) (s : ES) (x : RunIn) : Prop :=
  PE.IsPass (s.1.step s.2.1 s.2.2 x).1 ∧ (Sub s.1.C D ∧ (withC s.1 D).Ok) ∧ D (Par.actor x) = false ∧ BadAt (projTo D s) x
noncomputable def after (R : Par) (t : RunSt) (x : RunIn) (o : RunOut) : RunSt :=
  if h : ∃ ω, (R.step ω t x).1 = o then (R.step (choose h) t x).2 else t
theorem after_step (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : after R t x (R.step ω t x).1 = (R.step ω t x).2 := by
  have h : ∃ ω', (R.step ω' t x).1 = (R.step ω t x).1 := ⟨ω, rfl⟩
  unfold after; rw [dif_pos h]; exact PE.step_state x (choose_spec h)
noncomputable def em (D : Id → Bool) {α : Type} : Prog EQ EA α → ES → Prog RunIn RunOut Unit
  | .ret _, _ => .ret ()
  | .coin d k, s => .coin (complete d) fun o => match o with | some b => em D (k b) s | none => .ret ()
  | .ask (.run (.init _)) _, _ => .ret ()
  | .ask (.run (.act x)) k, s =>
    if D (Par.actor x) then em D (k (.out (s.1.step s.2.1 s.2.2 x).1)) (nxt s x)
    else .ask (trTo D s.1 s.2.1 s.2.2 x) fun o => em D (k (.out o)) (s.1, s.2.1, after s.1 s.2.2 x o)
  | .ask (.expose i) k, s => if D i then em D (k (.opened (slice s.1.C i s.2.1))) (expo s i) else .ret ()
variable {D : Id → Bool} {α : Type}

theorem em_mass (R' : Par) (T : Prog EQ EA α) (s : ES) (u : Om × RunSt) :
    ((em D T s).run (engAt R').step u).E (fun _ => 1) = 1 := by
  induction T generalizing s u with
  | ret x => simp [em, Prog.run]
  | coin d k ih =>
    simp only [em, Prog.run, E_bind, E_complete, ih, E_pure]
    show d.mass + _ = _; grind
  | ask q k ih =>
    match q with
    | .run (.init _) => simp [em, Prog.run]
    | .run (.act x) =>
      simp only [em]; split
      · exact ih _ _ _
      · simp only [Prog.run, E_bind, engAt, E_pure]; exact ih _ _ _
    | .expose i =>
      simp only [em]; split
      · exact ih _ _ _
      · simp [Prog.run]
theorem keeps_out (i : Id) : Keeps fun s => s.1.C i = true := ⟨fun _ _ h => h, fun _ _ h => sub_upd i h⟩
theorem agree_wipe {ω ω' : Om} (h : Agree D ω ω') (C : Id → Bool) : Agree D (wipe C ω) (wipe C ω') :=
  ⟨fun x hx => by simp only [wipe, (h.1 x hx).1, (h.1 x hx).2, and_self], fun b hb => by simp only [wipe, h.2 b hb]⟩

theorem em_key (ωl : Om) (R' : Par) (T : Prog EQ EA α) (R : Par) (ω ωe : Om) (t : RunSt) (hs : Sub R.C D) (ha : Agree D ωe ω)
    (hw : wipe D ωl = wipe D ω) (hR : withC R D = R') :
    hit (BadC D) T (R, ω, t) + ((em D T (R, ωe, t)).run (gstep R') (ωl, pT D R ω t)).E (fun _ => 1) ≤ 1 := by
  induction T generalizing R ω ωe t with
  | ret x => simp [em, Prog.run, hit]
  | coin d k ih =>
    simp only [em, Prog.run, E_bind, E_complete, E_pure, hit]
    have : d.E (fun b => hit (BadC D) (k b) (R, ω, t) +
        ((em D (k b) (R, ωe, t)).run (gstep R') (ωl, pT D R ω t)).E fun _ => 1) ≤ d.mass :=
      E_mono _ fun b => ih b R ω ωe t hs ha hw hR
    rw [E_add] at this; grind
  | ask q k ih =>
    match q with
    | .run (.init _) => simp [em, Prog.run, hit]
    | .run (.act x) =>
      simp only [em, hit]
      cases d : D (Par.actor x)
      · have sv : SameV (withC R D).C (wipe D ω) ωl := hw ▸ sameV_wipe D ωl
        simp only [Bool.false_eq_true, if_false, Prog.run, E_bind, trTo_agree ha, gstep]
        subst hR
        by_cases b : BadAt (withC R D, ωl, pT D R ω t) (trTo D R ω t x)
        · rw [if_pos b, E_zero_dist, Rat.add_zero]; split
          · exact Rat.le_refl
          · exact (hit_test _ _).2
        · have nb : ¬ BadC D (R, ω, t) x := fun z => b (by rw [trTo_pass z.1]; exact bad_same sv hon_pT x z.2.2.2)
          rw [if_neg b, if_neg nb, E_pure, ← step_same sv hon_pT, step_proj hs x d]
          dsimp only
          rw [after_step]
          exact ih _ R ω ωe _ hs ha hw rfl
      · have nb : ¬ BadC D (R, ω, t) x := fun z => by have := z.2.2.1; rw [d] at this; cases this
        have e : R.step ωe t x = R.step ω t x := step_view x fun J => ha.vw R.C d J
        rw [if_neg nb, if_pos rfl]
        simp only [nxt, e]
        rw [← own_proj (ω := ω) x d ω]
        exact ih _ R ω ωe _ hs ha hw hR
    | .expose i =>
      simp only [em, hit]
      cases d : D i
      · have := hit_never (Bd := BadC D) (keeps_out i) (fun s x a z => by have := z.2.1.1 i a; rw [d] at this; cases this)
          (k (.opened (slice R.C i ω))) (expo (R, ω, t) i) (by simp [expo, Par.addC, upd])
        simp only [Bool.false_eq_true, if_false, Prog.run, E_pure]; grind
      · rw [if_pos rfl, slice_agree ha d, ← pT_expo hs d]
        simp only [expo, release_agree ha d]
        exact ih _ (R.addC i) _ _ _ (upd_sub hs d) (agree_wipe ha _) (hw.trans (wipe_wipe (upd_sub hs d)).symm) hR

def merge (D : Id → Bool) (a b : Om) : Om :=
  (fun x => if D x.2.2.1 || D x.2.2.2.1 then a.1 x else b.1 x, fun x => if D x.2.2.1 || D x.2.2.2.1 then a.2.1 x else b.2.1 x,
   fun y => if D y.1 then a.2.2 y else b.2.2 y)
theorem merge_inv (a b : Om) : merge D (merge D a b) (merge D b a) = a := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [merge] <;> split <;> rfl
theorem E_merge (f : Om → Rat) : (unifT Om).E f = (unifT Om).E fun a => (unifT Om).E fun b => f (merge D a b) := by
  have h := PE.unifT_bij (fun p : Om × Om => (merge D p.1 p.2, merge D p.2 p.1)) (fun p => (merge D p.1 p.2, merge D p.2 p.1))
    (fun p => Prod.ext (merge_inv _ _) (merge_inv _ _)) (fun p => Prod.ext (merge_inv _ _) (merge_inv _ _)) fun p => f p.1
  have h1 := PE.unifT_prod (α := Om) (β := Om) fun p => f (merge D p.1 p.2)
  have h2 := PE.unifT_prod (α := Om) (β := Om) fun p => f p.1
  refine Eq.trans ?_ ((h2.symm.trans h.symm).trans h1)
  exact E_congr _ fun a => by dsimp only; rw [E_const, PE.unifT_mass, Rat.one_mul]
theorem pT_init (R : Par) (ω : Om) : pT D R ω .init = .init :=
  st_ext (funext fun k => by rw [pT_join]; split <;> rfl) (funext fun k => by rw [pT_tr]; split <;> rfl)
    (funext fun k => by rw [pT_dead]; simp [RunSt.init]) rfl

theorem ar {x m o d : Rat} (a : x + m ≤ o) (b : o ≤ m + d) : x ≤ d := by grind
theorem one_set (R : Par) (hs : Sub R.C D) (ok : (withC R D).Ok) (T : Prog EQ EA α) :
    (unifT Om).E (fun ω => hit (BadC D) T (R, wipe R.C ω, .init)) ≤ dl R := by
  have d0 : 0 ≤ dl R := by unfold dl; split <;> decide +kernel
  rw [E_merge (D := D)]
  refine E_le_const _ d0 fun a _ => ?_
  have st := static ok _ (em D T (R, wipe R.C a, .init)) (fun _ => 1) test_one
  simp only [Prog.out, engAt, gsys, E_map, E_bind] at st
  have m1 := em_mass (D := D) (withC R D) T (R, wipe R.C a, .init)
  simp only [engAt] at m1
  simp only [m1] at st
  have key : (unifT Om).E (fun b => hit (BadC D) T (R, wipe R.C (merge D a b), .init) +
      ((em D T (R, wipe R.C a, .init)).run (gstep (withC R D)) (b, .init)).E fun _ => 1) ≤ (unifT Om).E fun _ => 1 :=
    E_mono _ fun b => by
      have := em_key b (withC R D) T R (wipe R.C (merge D a b)) (wipe R.C a) .init hs
        (agree_wipe ⟨fun x hx => by simp only [merge, hx, if_true, and_self], fun y hy => by simp only [merge, hy, if_true]⟩ _)
        (by
          rw [wipe_wipe hs]
          refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;>
            simp only [merge, wipe] <;> split <;> rfl) rfl
      rwa [pT_init] at this
  rw [E_add] at key
  have e : dl (withC R D) = dl R := rfl
  rw [e] at st
  exact ar key st

end E2E.AD.UB
