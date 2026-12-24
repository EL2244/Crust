import Frm.PreOpen
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY}
  {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {P : Pol Pt} {d n : Nat} {x0 : X}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat}
  {e : ESt Pt Pb In Nat X O} {s : PSt Pt Pp X} {τ : Table HX HY} {t : MSt Pt Pb In O} {u : GSt Pt Pp In X HX HY}

theorem cost_nonneg (hε : 0 ≤ ε) (U : List Nat) : 0 ≤ (left n U : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε

theorem opn_step (hε : 0 ≤ ε) (hs : Shape Γ d) (hF : FinSim Γ F mk d uY sim ε) (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (g m')
    (f : _ → Rat) (f' : _ → Rat) (hG : ∀ a e s, Std.Stable uY fun τ => f (a, (e, (s, τ)))) (hT : Test f')
    (hf : ∀ a l r, Inv Γ F mk P d n l r → f (a, l) ≤ f' (a, r) + left n r.2.used * ε) :
    (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inl (.opn g m'))).E f ≤
      (rAdv Γ F mk P n uY sim (t, u) (.inl (.opn g m'))).E f' + left n u.used * ε := by
  have hp : t.ph g = e.ph (g, none) := h.ph g
  rw [r_net]
  cases he : e.ph (g, none) with
  | none =>
    have hn : (exec Γ P x0).net e (.opn g m') = .ret (.val none, e) := by
      show (match e.ph (Γ.name g m'), pubs e.c (Γ.G g) with | some (m', vs), some p => _ | _, _ => _) = _
      rw [name_eq hs, he]; cases pubs e.c (Γ.G g) <;> rfl
    rw [l_net, hn]; refine Rat.le_trans (le_of_eq' (E_ret _ _ _ _)) ?_
    simp only [simE, hp, he]; rw [E_ret]; exact hf _ _ _ h
  | some x =>
    obtain ⟨m, vs⟩ := x
    have r := h.run g m vs he
    obtain ⟨w, z1, z2, z3⟩ := h.both r.2.1 r.2.2
    rw [E_opn hs he (pubs_eq hs z2 z3)]
    cases ht : t.tr g with
    | some l =>
      obtain ⟨m2, vs2, w2, a, b, c⟩ := h.tr g l ht
      cases he.symm.trans a; cases z1.symm.trans b
      obtain ⟨o, o1, o2, o3⟩ := replay_step (x0 := x0) hs h he z1 u.used (fun _ _ => id) c
      simp only [simE, hp, he, ht]; rw [E_ret, run_ev o1, o2]
      exact hf _ _ _ o3
    | none =>
      obtain ⟨nu, v0⟩ := h.fresh g ht
      cases v0 m vs he
      have wt : t.ws g = some (w.1, mk w.1 w.2.1) := by have := h.ws g; dsimp only at this; rw [this, z1]; rfl
      have us : u.slot g = some w.2 := by have := h.slot g; dsimp only at this; rw [this, z1]; rfl
      have k' : u.k = s.k := h.k
      have hτ : u.τ = τ := h.τ
      have sg : P.Signed true u.appr m := by have : u.appr = e.appr := h.appr; rw [this]; exact r.1
      simp only [simE, hp, he, ht, wt]
      rw [E_getPub, E_ask, ga_fin u g m w.2 us ⟨nu, sg⟩, E_map, k', hτ,
        eager (v := two s.k w.2.2) (fun r => f (.inl (ans x0 e g m [] r.1).1, ((ans x0 e g m [] r.1).2, (s, r.2))))
          (fun o => hG (.inl (ans x0 e g m [] o).1) (ans x0 e g m [] o).2 s) d []]
      let G : List O × Table HX HY → Rat := fun r =>
        f' (.inl (replay t g m [] r.1).1, ((replay t g m [] r.1).2, { u with τ := r.2, used := g :: u.used }))
      have sp := h.supp g w z1
      have cl := hF s.k w.2 g w.1 m τ h.gen sp.2 G fun r => hT _
      rw [E_run_bind] at cl
      have a1 := avg (cost_nonneg (n := n) hε (g :: u.used)) ((trace Γ g [F.pub s.k, mk w.1 w.2.1] m (two s.k w.2.2) d []).prog.run
        (lazy uY) τ) (fun r => ((Γ.next g [F.pub s.k, mk w.1 w.2.1] m []).prog.run (lazy uY) r.2).E fun r =>
          f (.inl (ans x0 e g m [] r.1).1, ((ans x0 e g m [] r.1).2, (s, r.2)))) G fun y hy => by
        obtain ⟨o, o1, o2, o3⟩ := replay_step (x0 := x0) hs (h.table (Std.run_ext _ hy)) he z1 (g :: u.used)
          (fun b c z => by simp only [List.mem_cons, not_or]; exact ⟨c, z⟩) (ev_supp _ hy)
        rw [run_ev o1, o2]; exact hf _ _ _ o3
      refine Rat.le_trans a1 ?_
      have e2 : (((F.fin s.k w.2.1 w.2.2 m).run (lazy uY) τ).E fun r =>
          (((liftH (sim g [F.pub s.k, mk w.1 w.2.1] m r.1)).map fun l => replay t g m [] l).run (ga F P uY)
            { u with τ := r.2, used := g :: u.used }).E fun r => f' (.inl r.1.1, (r.1.2, r.2))) =
          ((F.fin s.k w.2.1 w.2.2 m).run (lazy uY) τ).E fun r =>
            ((sim g [F.pub s.k, mk w.1 w.2.1] m r.1).run (lazy uY) r.2).E G :=
        E_congr _ fun r => (E_run_map _ _ _ _ _).trans (E_liftH _ _ _)
      rw [← k'] at e2 cl ⊢
      rw [left_cons sp.1 nu, Rat.natCast_add]
      refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (le_of_eq' e2.symm))
      generalize Dist.E _ G = A at cl ⊢
      generalize Dist.E _ _ = B at cl ⊢
      generalize (left n (g :: u.used) : Rat) = C
      have : ((1 : Nat) : Rat) = 1 := rfl
      grind

/-- **A program whose values follow from the output of fin realizes the scheme with presignatures up to error `n * ε`, given a simulator `sim` for fin with error `ε` per presignature.** -/
theorem pre_realizes {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
    {uY : List HY} {sim} {ε : Rat} (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ d)
    (h : FinSim Γ F mk d uY sim ε) :
    Realizes (n * ε) (ideal Γ P x0 uY (preSrc F mk n)) (simPre Γ P mk n sim) (preRes F P uY) := by
  refine le_ghost (M := LS Pt Pb Pp In X O HX HY) (fun l => .pure l)
    (fun l (r : RS Pt Pb Pp In X O HX HY) c => Inv Γ F mk P d n l r ∧ c = left n r.2.used * ε) _
    (fun f : LS Pt Pb Pp In X O HX HY → Rat => ∀ e s, Std.Stable uY fun τ => f (e, (s, τ)))
    (fun _ _ _ z => z.2 ▸ cost_nonneg hε _) (fun α T g e s => Std.stable_on (preSrc F mk n) (exec Γ P x0) hY T g e s) ?_ ?_
  · intro f f' _ hf
    have a : (ideal Γ P x0 uY (preSrc F mk n)).init.E f = F.gen.E fun k => f ({}, ({ k := k }, [])) := by
      refine (E_map _ _ _).trans ?_
      show ((F.gen.map fun k => ({ k := k } : PSt Pt Pp X)).bind fun s => (Dist.pure ([] : Table HX HY)).map (Prod.mk s)).E
        (fun x : PSt Pt Pp X × Table HX HY => f ({}, x)) = _
      simp only [E_bind, E_map, E_pure]; rfl
    have b : ((simPre Γ P mk n sim).on (preRes F P uY)).init.E f' = F.gen.E fun k => f' ({}, { k := k }) :=
      (E_map _ _ _).trans (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen fun x => f' ({}, x))
    rw [a, b]
    refine avg (Rat.mul_nonneg Rat.natCast_nonneg hε) _ _ _ fun k hk => ?_
    have := hf ({}, ({ k := k }, [])) ({}, { k := k }) _ ⟨⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ z => (by cases z), fun _ z => (by cases z), fun _ _ z => (by cases z), fun _ _ z => (by cases z), fun _ => rfl,
      fun _ _ _ z => (by cases z), fun _ _ => ⟨by simp, fun _ _ z => by cases z⟩, fun _ _ z => by cases z⟩, rfl⟩
    exact Rat.le_trans (Rat.le_trans (le_of_eq' (E_pure _ _).symm) this) (le_of_eq' (by rw [show left n (({ k := k } : GSt Pt Pp In X HX HY).used) = n from left_nil n]))
  · rintro ⟨e, s, τ⟩ ⟨t, u⟩ c q ⟨hI, rfl⟩ f f' hG hT hf
    have hf' : ∀ a l r, Inv Γ F mk P d n l r → f (a, l) ≤ f' (a, r) + left n r.2.used * ε := fun a l r z =>
      Rat.le_trans (le_of_eq' (E_pure l fun u => f (a, u)).symm) (hf a l r _ ⟨z, rfl⟩)
    refine Rat.le_trans (le_of_eq' (E_pure _ _)) ?_
    have nn := cost_nonneg (n := n) hε u.used
    rcases q with q | q
    · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (Rat.add_le_add_right.2 (le_of_eq' (E_map _ _ _).symm)))
      exact hon_step hI q _ _ _ nn fun a l r z w => w ▸ hf' (.inl a) l r z
    · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (Rat.add_le_add_right.2 (le_of_eq' (E_map _ _ _).symm)))
      rcases q with (_ | ⟨i, g⟩ | ⟨g, m⟩ | ⟨g, m⟩) | q
      · refine Rat.le_trans (le_of_eq' ((l_net _ _ _ _ _).trans (E_ret _ _ _ _))) (Rat.le_trans ?_
          (Rat.add_le_add_right.2 (le_of_eq' ((r_net _ _ _ _).trans ((E_getAppr u (fun l => .ret (EC.appr l, t)) _).trans (E_ret _ _ _ _))).symm)))
        have : u.appr = e.appr := hI.appr
        rw [this]; exact hf' _ _ _ hI
      · exact hold_step hI i g _ _ _ fun a l r z w => w ▸ hf' (.inr a) l r z
      · exact bind_step hs hI g m _ _ _ fun a l r z w => w ▸ hf' (.inr a) l r z
      · exact opn_step hε hs h hI g m _ _ (fun a => hG (.inr a)) (fun r => hT _) fun a l r z => hf' (.inr a) l r z
      · exact src_step hI q _ _ _ nn fun a l r z w => w ▸ hf' (.inr a) l r z

end Frm.Pre
