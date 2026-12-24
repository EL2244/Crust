import Frm.PadsPairInv
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev RealP (Pt L X O τ σ : Type) := (τ × (Pt → Mark Pt L X O)) × (σ × Tab Pt L X O)
abbrev IdealP (Pt L X O τ σ : Type) := Tab Pt L X O × ((τ × (Pt → Mark Pt L X O)) × (σ × Msgs Pt L X O))
def LinkP (K : Type) [CommRing K] [Mod K O] {τ σ : Type} (cor : Pt → Bool) (s : RealP Pt L X O τ σ) (s' : IdealP Pt L X O τ σ) : Prop :=
  s'.2.1 = s.1 ∧ s'.2.2.1 = s.2.1 ∧ Paired K cor s.1.2 s.2.2 s'.2.2.2 s'.1
theorem linkP_init {τ σ : Type} {cor : Pt → Bool} (ini : Dist σ) (t : τ) (f : RealP Pt L X O τ σ → Rat) (f' : IdealP Pt L X O τ σ → Rat)
    (hf : ∀ s s', LinkP K cor s s' → f s ≤ f' s') :
    ((ini.bind fun s => (Dist.pure ((fun _ => none) : Tab Pt L X O)).map fun u => (s, u)).map fun s => ((t, fun _ => {}), s)).E f ≤
    (((ini.bind fun s => (Dist.pure ((fun _ => []) : Msgs Pt L X O)).map fun u => (s, u)).map
      fun s => ((t, fun _ => {}), s)).map fun s => (((fun _ => none) : Tab Pt L X O), s)).E f' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun s => hf _ _ ⟨rfl, rfl, Paired.start⟩

section sum
variable {σ : Type} {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} {d : Dist O}
  (st : Step σ (LH Pt R L X O) (LB Pb R X)) (ad : Step σ A C)
theorem padPair_hon (hn : ∀ x, Q' x → x.r.W.Nodup) (s : RealP Pt L X O (Pt → St Pt R Pb L X O) σ)
    (s' : IdealP Pt L X O (Pt → St Pt R Pb L X O) σ) (q) (h : LinkP K B.cor s s') (f : _ → Rat) (f' : _ × IdealP Pt L X O _ σ → Rat)
    (hf : ∀ a t t', LinkP K B.cor t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (sumH S B Q') (both st (ppH K B.cor d)) s q).E f ≤
      ((wrap (sumH S B Q') (both st (pdH K B.cor d)) s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨sh, mk⟩, y, T⟩ := s
  obtain ⟨V, _, _, pd⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, h⟩ := h
  rcases q with q | ⟨i, x⟩
  · simp only [wrap, sumH, E_map, E_run_map, E_bothL]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [wrap, sumH, E_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, ?_⟩
      show Paired K B.cor (if _ then _ else _) _ _ _
      split
      · exact h.ask ⟨ok.1, ok.2.1, hn x ok.2.2.1⟩
      · exact h
    · simp only [E_ret]; exact hf _ _ _ ⟨rfl, rfl, h⟩
theorem padPair_adv (hd : Flat K d) (s : RealP Pt L X O (Pt → St Pt R Pb L X O) σ) (s' : IdealP Pt L X O (Pt → St Pt R Pb L X O) σ) (q)
    (h : LinkP K B.cor s s') (f : _ → Rat) (f' : _ × IdealP Pt L X O _ σ → Rat)
    (hf : ∀ a t t', LinkP K B.cor t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (sumN S co B) (both st (ppH K B.cor d)) (both ad (readPair B.cor d)) s q).E f ≤
      (wrap (padPairStep K B.cor d _ _ A C) (onAdv (sumN S co B) (both st (pdH K B.cor d)) (both ad pdA)) s' q).E f' := by
  obtain ⟨⟨sh, mk⟩, y, T⟩ := s
  obtain ⟨V, _, _, pd⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, h⟩ := h
  rw [E_wrap]
  rcases q with (n | ⟨i, x⟩) | a | k
  · simp only [padPairStep, E_run_map, inL, call, E_ask]
    simp only [onAdv, wrap, sumN, E_map, E_run_map, E_bothL]
    simp only [inL, E_ret]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [padPairStep, E_run_bind, inL, inR, call, E_ask]
    simp only [onAdv, wrap, sumN, E_map, E_ret]
    split
    · rename_i a
      simp only [E_run_map, E_bothR, E_call]
      simp only [inL, inR, E_ret, E_coin, addKnown, E_map]
      refine h.message hd a _ _ (fun _ _ => h0 _) fun p T' pd' V' k => ?_
      simp only [Mod.add_assoc (K := K)]; exact hf _ _ _ ⟨rfl, rfl, k⟩
    · simp only [inL, inR, E_ret, E_coin, addKnown, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [padPairStep, E_run_map, E_onAdvR, E_bothL, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [padPairStep, E_coin, E_ret, onAdv, both, E_map]
    exact h.read k _ _ fun a T' V' k => hf _ _ _ ⟨rfl, rfl, k⟩
theorem summers_pair (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) {d : Dist O}
    (hd : Flat K d) (hn : ∀ x, Q' x → x.r.W.Nodup) (U : Res (LH Pt R L X O) (LB Pb R X) A C) :
    Realizes 0 ((summers S co B Q').on (U.par (pairPads K B.cor d))) (padPair K B.cor d _ _ A C)
      ((summers S co B Q').on (U.par (pads K B.cor d))) :=
  Le.of_sim (LinkP K (σ := U.σ) B.cor) (fun f f' hf _ => linkP_init U.init _ f f' hf)
    (fun s s' q h f f' hf _ => padPair_hon U.hon hn s s' q h f f' hf) fun s s' q h f f' hf h0 => by
      have e1 : ((summers S co B Q').on (U.par (pairPads K B.cor d))).adv =
          onAdv (sumN S co B) (both U.hon (ppH K B.cor d)) (both U.adv (readPair B.cor d)) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      have e2 : ((summers S co B Q').on (U.par (pads K B.cor d))).adv =
          onAdv (sumN S co B) (both U.hon (pdH K B.cor d)) (both U.adv pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      show (((summers S co B Q').on (U.par (pairPads K B.cor d))).adv s q).E f ≤
        (wrap (padPairStep K B.cor d _ _ A C) ((summers S co B Q').on (U.par (pads K B.cor d))).adv s' q).E f'
      rw [e1, e2]
      exact padPair_adv U.hon U.adv hd s s' q h f f' hf h0
/-- **Weighted shares under pairwise pads realize weighted shares under pads over the honest members**, on any source of shares. -/
theorem padPair_realizes_pad (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    {d : Dist O} (hd : Flat K d) (hn : ∀ x, Q' x → x.r.W.Nodup) (Y : Src Pt Pb (R → X) A C) :
    Realizes 0 (padEnginePair S co B Q' d Y) (padPair K B.cor d _ _ _ _) (padEngine S co B Q' d Y) :=
  summers_pair S co B Q' hd hn _
end sum

/-- **Pairwise pads do not stop.** -/
theorem pairPads_live (cor : Pt → Bool) {d : Dist O} (hd : d.mass = 1) (n : Nat) :
    Comp.Live (pairPads (L := L) (X := X) K cor d) any anyA any (fun _ => 0) n :=
  Live.plain (mass_pure _) (fun T q => (Unif.map_mass _ _).trans (fill_mass hd _ T)) (fun T k => by
    show (readPair cor d T k).mass = 1
    unfold readPair draw; split
    · rw [Unif.map_mass]; split
      · exact (Unif.map_mass _ _).trans hd
      · exact mass_pure _
    · exact mass_pure _) n

end Frm.Sum
