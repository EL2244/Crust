import Model.TR.PhK
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop}
attribute [local irreducible] unifT

theorem ph_run_liftB {α : Type} (T : Prog Bytes Y α) (G : α × SB K → Rat) :
    ((liftB T).run (c.st K) x).E G = (T.run (lazy (univ Y)) x.1.τ).E fun r => G (r.1, ({ x.1 with τ := r.2 }, x.2)) := by
  induction T generalizing x with
  | ret a => simp [liftB, Prog.run]
  | ask b k ih =>
    have e : ∀ F : BA K × SB K → Rat, (c.st K x (.hash b)).E F =
        (lazy (univ Y) x.1.τ b).E fun r => F (.y r.1, ({ x.1 with τ := r.2 }, x.2)) := fun F => by
      show (Prog.wrap (boxI c.cd true) _ x (.hash b)).E F = _
      simp only [Prog.wrap, boxI, Prog.run, E_map, E_bind, E_pure]
    simp only [liftB, getY, Prog.bind, Prog.run, E_bind, e]; exact E_congr _ fun r => ih r.1
  | coin d k ih => simp only [liftB, Prog.run, E_bind]; exact E_congr _ fun b => ih b
theorem ph_run_loc {α : Type} (T : Prog Bytes Y α) (G : α × RW K → Rat) :
    (runR c (loc c.cd c.nk c.cm σ (liftB T)) z).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun r => G (r.1, { z with w := (z.w.1, z.w.2.1, r.2, z.w.2.2.2) }) := by
  induction T generalizing z with
  | ret a => exact (Fr.runR_ret a z G).trans (by simp [Prog.run])
  | ask b k ih =>
    have e : loc c.cd c.nk c.cm σ (liftB (K := K) (.ask b k)) = M.bind (fun x => locImpl c.cd c.nk c.cm σ.shown x (.hash b)) fun a =>
        loc c.cd c.nk c.cm σ ((match a with | .y y => Prog.ret y | _ => Prog.fail : BP K Y).bind fun y => liftB (k y)) := rfl
    rw [e]; refine (Fr.runR_bind (β := BA K) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.hash b)) _ z G).trans ((runR_hash _ _ _ _ _ _).trans ?_)
    simp only [Prog.run, E_bind]
    exact E_congr _ fun r => ih r.1
  | coin d k ih =>
    simp only [Prog.run, E_bind, ← ih, Fr.E_runR]
    simp only [loc, liftB, Prog.via, Prog.run, E_bind]
theorem tri_encResp {α : Type} {T : Prog Bytes Y α} {q : Cmd} {A : α → Ans} {W' : World}
    (hq : ∀ d G, ((ctrl (wide c.U c.cap) c.cap c.E false z.w.1 q).run (vst c.E c.cap d) z.w.2).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun a => G ((A a.1, W'), (z.w.2.1, a.2, z.w.2.2.2)))
    {R : α → SB K → RW K → Prop} (H : Tri c No (liftB T) (loc c.cd c.nk c.cm σ (liftB T)) x z fun a y b z' => b = a ∧ R a y z') :
    Tri c No (liftB T) (idlP [] q) x z fun a y b z'' => ∃ z', R a y z' ∧ b = (A a, []) ∧ z'' = z'.pw W' := fun f g h1 h2 h3 h4 => by
  refine Rat.le_trans (H f (fun r => g ((A r.1, []), r.2.pw W')) (fun r r' q => h1 r _ ⟨r'.2, q.2, by rw [q.1], rfl⟩) h2 (fun _ => h3 _)
    fun b z => h4 (A b, []) (z.pw W')) (le_of_eq' ?_)
  rw [ph_run_loc, Fr.E_runR]
  have e : ∀ (G : Ans × IW → Rat) (ω : Om), (ist c.U c.cap c.E (.pure ω) z.w q).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun a => G (A a.1, (W', z.w.2.1, a.2, z.w.2.2.2)) := fun G ω => by
    simp only [ist, Prog.wrap, E_map]; rw [hq (.pure ω)]
  simp only [idlP, Prog.via, implG, fresh, List.filter_nil, List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
    and_self, not_true_eq_false, if_false, asks, Prog.bind, Prog.run, E_bind, E_pure, e, List.zip_nil_left, List.nil_append]
  rw [PF.E_one Fr.mass_om]; rfl

theorem shut_tri {t φ} (A : InPh s h t P rid cs k φ) (H : RInv c s x σ z) {J : List Nat} {a : Shut}
    (ok : ShutOk (fun j w v => (rid, j, w, v) ∈ σ.said) P.i J a) :
    Tri c No (liftB (shut P.out P.share.sec J a)) (sShut σ rid P.i J a) x z fun a y b z' => b = a ∧ RInv c s y σ z' ∧ Grow x y := by
  have I := H.inv
  obtain ⟨Q, m, ρ, P', cm, He, -⟩ := A.here H
  obtain ⟨u1, u2, u3, u4, u5, u6, -⟩ := He.up I
  obtain ⟨q1, -, -, -, q7, q8⟩ := He.eqs
  have eo := He.partySlot.out
  rw [He.hrid, q1, q7, q8] at eo
  have hq := pdoes_shut (u := z.w.2) u1 u2 u3 u4 (a := a) (I := J) (by rw [said_eq I u6, u5]; exact ok)
  rw [u5, eo.1, eo.2] at hq
  have e : ∀ T : BP K Bytes, T = T.bind .ret := fun T => by
    induction T with
    | ret => rfl
    | ask _ _ ih => exact congrArg _ (funext ih)
    | coin _ _ ih => exact congrArg _ (funext ih)
  rw [e (liftB _)]; unfold sShut idlMsg; rw [Ph.bind_assoc]
  refine Tri.bind ((tri_encResp (σ := σ) (A := fun lk => .out (.msg { encResps := [lk] })) (R := fun _ y z' => Both x z y z' ∧ y.1.priv = x.1.priv) hq
    ((Tri.dry (D := No) (AllQ.liftB (fun _ => trivial) _) (AllQ.liftB (fun _ => trivial) _) I.same I.sound).mono
      (fun _ _ _ _ q => ⟨q.1, q.2.1, q.2.2.2⟩) fun _ _ d => d)).mono (fun _ _ _ _ q => q) nofun) fun lk y b' z'' q => ?_
  obtain ⟨z', ⟨B, ep⟩, e1, e2⟩ := q
  have ew : z'.pw z.w.1 = z' := by rw [show z.w.1 = z'.w.1 by rw [B.w]]; rfl
  rw [e1, e2, ew]
  exact Tri.ret ⟨rfl, H.both B (NewP.of_eq ep _), B.grow⟩
theorem shuts_tri {t φ} (A : InPh s h t P rid cs k φ) {J : List Nat} (f : Shut → Bytes → Bytes) : ∀ (l : List Shut) (x : SB K) (z : RW K),
    RInv c s x σ z → (∀ a ∈ l, ShutOk (fun j w v => (rid, j, w, v) ∈ σ.said) P.i J a) →
    Tri c No (each (fun a => (liftB (shut P.out P.share.sec J a)).map (f a)) l)
      (eachM (fun a => (sShut σ rid P.i J a).bind fun b => .ret (f a b)) l) x z fun a y b z' => b = a ∧ RInv c s y σ z' ∧ Grow x y
  | [], x, _, H, _ => Tri.ret ⟨rfl, H, .refl x⟩
  | a :: l, x, z, H, ok => by
    refine Tri.bind (Q := fun a y b z' => b = a ∧ RInv c s y σ z' ∧ Grow x y)
      (Tri.bind ((shut_tri A H (ok a List.mem_cons_self)).mono (fun _ _ _ _ q => q) nofun) fun _ _ _ _ q => Tri.ret ⟨by rw [q.1], q.2⟩)
      fun b y b' z' ⟨e, H', g⟩ => ?_
    exact Tri.bind ((shuts_tri A f l y z' H' fun u q => ok u (List.mem_cons_of_mem _ q)).mono (fun _ _ _ _ q => q) nofun)
      fun _ _ _ _ q => Tri.ret ⟨by rw [e, q.1], q.2.1, g.trans q.2.2⟩

end E2E.TR
