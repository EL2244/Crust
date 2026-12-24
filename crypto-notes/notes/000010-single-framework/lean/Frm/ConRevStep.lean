import Frm.ConRevLate
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Shr Pt K)
  (uY : List HY)

abbrev An (Pt In X Y HY : Type) := SB (Pub Pt Y) HY ⊕ (RC Pt In X Y ⊕ (Empty ⊕ HY))
section
variable (e : Bool) (u : CrSt Pt In X Y HX HY) (G : An Pt In X Y HY × CrSt Pt In X Y HX HY → Rat)
theorem d_hash (x) : ((crD S P Z uY e).sys.step u (.inl (.hash x))).E G =
    (lazy uY u.2.2 x).E fun r => G (.inl (.y r.1), (u.1, u.2.1, r.2)) := by
  refine (E_map _ _ _).trans ?_; dsimp only [crD]; exact E_map _ _ _
theorem d_appr (a) : ((crD S P Z uY e).sys.step u (.inl (.approve a))).E G =
    G (.inl .unit, ({ u.1 with appr := a :: u.1.appr }, u.2)) := by
  refine (E_map _ _ _).trans ?_; dsimp only [crD]; exact E_pure _ _
theorem d_key (i) : ((crD S P Z uY e).sys.step u (.inl (.key i))).E G =
    G (.inl (.key (if i ∈ u.1.given then u.1.x.map fun x => .key (S.φ x) else none)), u) := by
  refine (E_map _ _ _).trans ?_; dsimp only [crD]; exact E_pure _ _
theorem d_net (q) : ((crD S P Z uY e).sys.step u (.inr (.inl q))).E G =
    (stp S P Z uY e u q).E fun r => G (.inr (.inl r.1), r.2) := by
  refine (E_map _ _ _).trans ?_; dsimp only [crD]; exact E_map _ _ _
theorem dr_adv (x) : ((crD S P Z uY e).sys.step u (.inr (.inr (.inr x)))).E G =
    (lazy uY u.2.2 x).E fun r => G (.inr (.inr (.inr r.1)), (u.1, u.2.1, r.2)) := by
  refine (E_map _ _ _).trans ?_; dsimp only [crD]; exact E_map _ _ _
end

theorem late_step (u : CrSt Pt In X Y HX HY) (l) (h : Inv u.1 l) (q) (f f' : An Pt In X Y HY × CrSt Pt In X Y HX HY → Rat)
    (good : ∀ a, Stab uY fun t => f (a, t))
    (hf : ∀ a t l, Inv t.1 l → (pend S P t.1.k l).E (fun kk => f (a, fill kk t)) ≤ f' (a, t)) :
    (pend S P u.1.k l).E (fun kk => ((crD S P Z uY true).sys.step (fill kk u) q).E f) ≤ ((crD S P Z uY false).sys.step u q).E f' := by
  rcases q with (x | a | i) | q | z | x
  · refine Rat.le_trans (le_of_eq' (E_congr _ fun kk => d_hash S P Z uY _ _ _ x)) ?_
    rw [d_hash]
    exact Rat.le_trans (le_of_eq' (E_comm _ (lazy uY u.2.2 x) _)) (E_mono _ fun r => hf _ (u.1, u.2.1, r.2) l h)
  · refine Rat.le_trans (le_of_eq' (E_congr _ fun kk => d_appr S P Z uY _ _ _ a)) ?_
    rw [d_appr]
    exact hf _ ({ u.1 with appr := a :: u.1.appr }, u.2) l ⟨h.nd, h.st, h.k, h.op⟩
  · refine Rat.le_trans (le_of_eq' (E_congr _ fun kk => d_key S P Z uY _ _ _ i)) ?_
    rw [d_key]
    exact hf _ u l h
  · refine Rat.le_trans (le_of_eq' (E_congr _ fun kk => d_net S P Z uY _ _ _ q)) ?_
    rw [d_net]
    exact late_net S P Z uY u l h q (fun r => f (.inr (.inl r.1), r.2)) (fun r => f' (.inr (.inl r.1), r.2)) (fun a => good (.inr (.inl a)))
      fun a t l i => hf (.inr (.inl a)) t l i
  · exact z.elim
  · refine Rat.le_trans (le_of_eq' (E_congr _ fun kk => dr_adv S P Z uY _ _ _ x)) ?_
    rw [dr_adv]
    exact Rat.le_trans (le_of_eq' (E_comm _ (lazy uY u.2.2 x) _)) (E_mono _ fun r => hf _ (u.1, u.2.1, r.2) l h)

noncomputable def kap (m : CrSt Pt In X Y HX HY × List (Sess Pt In)) : Dist (CrSt Pt In X Y HX HY) :=
  (pend S P m.1.1.k m.2).map fun kk => fill kk m.1
theorem E_kap (t : CrSt Pt In X Y HX HY) (l) (G : CrSt Pt In X Y HX HY → Rat) :
    (kap S P (t, l)).E G = (pend S P t.1.k l).E fun kk => G (fill kk t) := E_map _ _ _
theorem init_cr (G : CrSt Pt In X Y HX HY → Rat) : (cr S P Z uY).init.E G = S.gen.E fun x => G ({ a := fun _ => 0 }, x, []) := by
  unfold cr
  refine (E_map _ _ _).trans ?_
  dsimp only [Res.par, keyR, oracle, crP]
  simp only [E_bind, E_map, E_pure]
theorem init_d (G : CrSt Pt In X Y HX HY → Rat) : (crD S P Z uY false).init.E G = S.gen.E fun x => G ({ a := fun _ => 0 }, x, []) := by
  dsimp only [crD]; exact E_map _ _ _

theorem cr_late (hY : uY ≠ []) : Le 0 (cr S P Z uY) (crD S P Z uY false) := by
  refine le_late (M := CrSt Pt In X Y HX HY × List (Sess Pt In)) (kap S P)
    (fun m (s : CrSt Pt In X Y HX HY) => m.1 = s ∧ Inv m.1.1 m.2) (Stab uY)
    (fun α T g t x0 τ z => ghost (crP S P Z) (keyR S) uY hY T t x0 τ g z) (fun f f' hf => ?_) fun m s q h f f' good hf => ?_
  · refine Rat.le_trans (le_of_eq' (init_cr S P Z uY f)) (Rat.le_trans (E_mono _ fun x => ?_) (le_of_eq' (init_d S P Z uY f').symm))
    have := hf ((({ a := fun _ => 0 }, x, []), [])) _ ⟨rfl, List.nodup_nil, fun _ _ c => absurd rfl c, fun _ c => absurd rfl c,
      fun _ _ _ c => by cases c⟩
    refine Rat.le_trans (le_of_eq' (Eq.symm ?_)) this
    refine (E_kap S P _ [] f).trans ?_
    simp only [pend, prodF, E_pure, fill]
  · obtain ⟨u, l⟩ := m
    obtain ⟨e, h⟩ := h
    cases e
    refine Rat.le_trans (le_of_eq' ((E_kap S P u l _).trans (E_congr _ fun kk => sys_eq S P Z uY _ q f))) ?_
    exact late_step S P Z uY u l h q f f' good fun a t l i =>
      Rat.le_trans (le_of_eq' (E_kap S P t l fun u => f (a, u)).symm) (hf a (t, l) t ⟨rfl, i⟩)

end Frm.Con
