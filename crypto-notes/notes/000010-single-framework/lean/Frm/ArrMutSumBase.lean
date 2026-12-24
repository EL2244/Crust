import Frm.ArrMutBase
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
section steps
variable {Pt Pb In Sl X O A C σ α : Type}
noncomputable def rH (Γ : Prg Pt Pb In Sl X O Empty Empty) (kind : Nat → Sum.Kind) (P : Pol Pt) : (Pt → Sum.PS Pt Pb In Sl X O) →
    SH Pt In Empty → Sum.SP' Pt Pb In Sl X O Empty Empty (SB Pb Empty × (Pt → Sum.PS Pt Pb In Sl X O)) := (Sum.runS Γ kind P).hon
noncomputable def rN (Γ : Prg Pt Pb In Sl X O Empty Empty) (kind : Nat → Sum.Kind) (P : Pol Pt) : (Pt → Sum.PS Pt Pb In Sl X O) →
    Pt × Sum.Act Sl In O → Sum.SP' Pt Pb In Sl X O Empty Empty (Unit × (Pt → Sum.PS Pt Pb In Sl X O)) := (Sum.runS Γ kind P).net
noncomputable def lz : Step (Table Empty Empty) Empty Empty := (oracle []).hon
/-- The steps of the scheme with sums on a layer with the steps hon and adv. -/
noncomputable def stS (Γ : Prg Pt Pb In Sl X O Empty Empty) (kind : Nat → Sum.Kind) (P : Pol Pt)
    (hon : Step σ (Sum.GH Pt (Lab Sl In) X O) (BB Pb O)) (adv : Step σ A C) :
    Step ((Pt → Sum.PS Pt Pb In Sl X O) × (σ × Table Empty Empty)) (SH Pt In Empty ⊕ ((Pt × Sum.Act Sl In O) ⊕ (A ⊕ Empty)))
      (SB Pb Empty ⊕ (Unit ⊕ (C ⊕ Empty))) :=
  Lss.two (wrap (rH Γ kind P) (Lss.both hon lz)) (Lss.onAdv (rN Γ kind P) (Lss.both hon lz) (Lss.both adv lz))
variable (Γ : Prg Pt Pb In Sl X O Empty Empty) (kind : Nat → Sum.Kind) (P : Pol Pt)
theorem out_S (R : Res (Sum.GH Pt (Lab Sl In) X O) (BB Pb O) A C) (T : Prog _ _ α) (g) :
    (T.out (Sum.schemeS Γ kind P [] R).sys).E g =
      R.init.E fun s => (T.run (stS Γ kind P R.hon R.adv) (fun _ => {}, s, [])).E fun r => g r.1 := by
  have e : (Sum.schemeS Γ kind P [] R).sys.step = stS Γ kind P R.hon R.adv := by
    funext s q; rcases q with q | q | q | q <;> first | rfl | (unfold stS; rw [show Lss.both R.hon lz = _ from (Lss.par_hon R (oracle [])).symm]; rfl)
  rw [E_out, e]; exact (E_map _ _ _).trans (ora_init R [] _)
variable (hon : Step σ (Sum.GH Pt (Lab Sl In) X O) (BB Pb O)) (adv : Step σ A C) (ps : Pt → Sum.PS Pt Pb In Sl X O) (s : σ) (τ : Table Empty Empty)
theorem both_l {Q B Q₂ B₂ ρ : Type} (a : Step σ Q B) (b : Step ρ Q₂ B₂) (t : ρ) (q F) :
    (Lss.both a b (s, t) (.inl q)).E F = (a s q).E fun r => F (.inl r.1, (r.2, t)) := E_map _ _ _
theorem onAdv_l {Q B N D ρ : Type} (net : ρ → N → Prog Q B (D × ρ)) (st : Step σ Q B) (t : ρ) (q F) :
    (Lss.onAdv net st adv (t, s) (.inl q)).E F = ((net t q).run st s).E fun r => F (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem onAdv_r {Q B N D ρ : Type} (net : ρ → N → Prog Q B (D × ρ)) (st : Step σ Q B) (t : ρ) (q F) :
    (Lss.onAdv net st adv (t, s) (.inr q)).E F = (adv s q).E fun r => F (.inr r.1, (t, r.2)) := E_map _ _ _
theorem s_appr (a F) : (stS Γ kind P hon adv (ps, s, τ) (.inl (.approve a))).E F =
    F (.inl .unit, (put ps a.1 { ps a.1 with appr := a :: (ps a.1).appr }, s, τ)) := by
  simp only [stS, Lss.two, E_map, E_wrap, rH, Sum.runS, E_ret]
theorem s_key (i F) : (stS Γ kind P hon adv (ps, s, τ) (.inl (.key i))).E F =
    (hon s (.inl (.info i 0))).E fun r => F (.inl (.key (match r.1 with | .pub o => o | _ => none)), (ps, r.2, τ)) := by
  simp only [stS, Lss.two, E_map, E_wrap, rH, Sum.runS, E_ret, E_ask, both_l]
  exact E_congr _ fun r => by rcases r with ⟨_ | _ | _, _⟩ <;> rfl
theorem s_act (i x F) (h : P.cor i = false) : (stS Γ kind P hon adv (ps, s, τ) (.inr (.inl (i, x)))).E F =
    ((Sum.party Γ kind P.ok i (ps i) x).run (Lss.both hon lz) (s, τ)).E fun r => F (.inr (.inl ()), (put ps i r.1, r.2)) := by
  simp only [stS, Lss.two, E_map, onAdv_l, rN, Sum.runS, h, Bool.false_eq_true, if_false, E_run_map]
theorem s_adv (a F) : (stS Γ kind P hon adv (ps, s, τ) (.inr (.inr (.inl a)))).E F =
    (adv s a).E fun r => F (.inr (.inr (.inl r.1)), (ps, r.2, τ)) := by
  simp only [stS, Lss.two, E_map, onAdv_r, both_l]
end steps
section vault
variable {Pt X Z : Type}
noncomputable def vH (val : Z → Nat → X) : Step (Z × Option Z) (Pt × Nat) (Option (Unit × X)) := fun s q => .pure (rd val s q.2, s)
noncomputable def vA : Step (Z × Option Z) Z Unit := fun s v => .pure ((), (s.1, s.2.or (some v)))
end vault
variable {K : Type} [CommRing K]
section pads
variable {Pt L : Type} (S : Lss.Par Pt Pt K) (co) (B : BoxPar Pt K K) (Q' : Sum.GReq Pt L K K → Prop) (pad d : Dist K) (val : K → Nat → K)
noncomputable def low := Lss.both (Lss.both (wrap (Lss.dlH S B.cor B.x0) (vH (Pt := Pt) val)) (Lss.tgH (Z := Lss.Msg Pt Pt L K K) B.cor))
  (Sum.paAll (L := L) (X := K) K B.cor pad)
noncomputable def padH := wrap (Sum.sumH (Pb := Unit) S B Q') (low S B pad val)
noncomputable def padA := Lss.onAdv (Sum.sumN (Pb := Unit) (L := L) S co B) (low S B pad val)
  (Lss.both (Lss.both (Lss.onAdv (Lss.dlN Unit S B.cor B.x0) (vH val) vA) Lss.tgA) Sum.adAll)
theorem pad_out {In Sl α : Type} (Γ : Prg Pt Unit In Sl K K Empty Empty) (kind P) (Q' : Sum.GReq Pt (Lab Sl In) K K → Prop) (T : Prog _ _ α) (g) :
    (T.out (Sum.schemeS Γ kind P [] (Sum.padEngineAll S co B Q' pad ((Lss.deal S B.cor B.x0).on (vault Pt d val)))).sys).E g =
      d.E fun x => (T.run (stS Γ kind P (padH S B Q' pad val) (padA S co B pad val)) (fun _ => {},
        ((fun _ => {}, fun _ => {}), (((fun _ => none, fun _ => none), (x, none)), []), (fun _ _ => 0, fun _ => [])), [])).E fun r => g r.1 := by
  have e1 : (Sum.padEngineAll S co B Q' pad ((Lss.deal S B.cor B.x0).on (vault Pt d val))).hon = padH S B Q' pad val := by
    show wrap _ (Res.par _ _).hon = _
    rw [Lss.par_hon, Lss.par_hon]; rfl
  have e2 : (Sum.padEngineAll S co B Q' pad ((Lss.deal S B.cor B.x0).on (vault Pt d val))).adv = padA S co B pad val := by
    refine (Lss.on_adv _ _).trans ?_
    rw [Lss.par_hon, Lss.par_hon, Lss.par_adv, Lss.par_adv, Lss.on_adv]; rfl
  rw [out_S, e1, e2]
  exact (E_map _ _ _).trans ((par_init _ _ _).trans (((par_init _ _ _).trans ((E_map _ _ _).trans
    ((E_map (fun z => ((z, none) : K × Option K)) d _).trans (E_congr _ fun x => (E_pure _ _).trans (E_pure _ _)))))))
end pads

end Frm.Arr.Mut
