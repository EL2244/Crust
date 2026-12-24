import Frm.GatInv
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C σ α : Type} [CommRing K] [Mod K X] [Mod K O]
  {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} {d : Dist O}

abbrev GL (Pt L X O : Type) := List (Pt × GReq Pt L X O)
abbrev RS2 (Pt R Pb L X O σ : Type) :=
  PSt2 Pt R Pb L X O × ((((Cache Pb X × Vis X) × σ) × List (Pt × Msg Pt R L X O)) × Msgs Pt L X O)
abbrev IS2 (Pt Pb L X O σ : Type) := (Vis X × Msgs Pt L X O) × ((BSt Pt Pb L X O × GL Pt L X O) × σ)
def Rel2 (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (s : RS2 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ) : Prop :=
  Rel S B (s.1.1, s.2.1) (s'.1.1, (s'.2.1.1, s'.2.2)) ∧ Ex S co B Q' s.1.1 s.1.2 s.2.2 s'.1.2 s'.2.1.2
noncomputable def gxH (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) : BSt Pt Pb L X O × GL Pt L X O → GH Pt L X O →
    SP Pt Pb X (BB Pb O × (BSt Pt Pb L X O × GL Pt L X O)) := (gbox B Q').hon
noncomputable def gxN (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) : BSt Pt Pb L X O × GL Pt L X O → BN Pt L X O ⊕ GN Pt L X O →
    SP Pt Pb X ((BD Pt L X O ⊕ GD Pt L X O) × (BSt Pt Pb L X O × GL Pt L X O)) := (gbox B Q').net
noncomputable def pdH (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) :
    Step (Msgs Pt L X O) (Pt × GReq Pt L X O) O := (pads K cor d).hon
def pdA : Step (Msgs Pt L X O) Empty Empty := fun _ q => q.elim
section eqs
variable (b : BSt Pt Pb L X O) (gl : GL Pt L X O)
theorem gxH_l (q) : gxH B Q' (b, gl) (.inl q) = (bxH B b q).map fun r => (r.1, (r.2, gl)) := rfl
theorem gxH_r (i x) : gxH B Q' (b, gl) (.inr (i, x)) = if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then
    (readAll i x.r.G b.c).map fun y => (.bit y.1, ({ b with c := y.2 }, if y.1 then (i, x) :: gl else gl))
    else .ret (.bit false, (b, gl)) := rfl
theorem gxN_l (q) : gxN B Q' (b, gl) (.inl q) = (bxN B b q).map fun r => (.inl r.1, (r.2, gl)) := rfl
theorem gxN_log : gxN B Q' (b, gl) (.inr .log) = .ret (.inr (.log gl), (b, gl)) := rfl
theorem gxN_look (x) : gxN B Q' (b, gl) (.inr (.look x)) = .ret (.inr (.val (if AllAsked B.cor gl x ∧
    (x.gate = true → Holds x.chk (b.c.val B.x0)) then some (x.r.fn (b.c.val B.x0)) else none)), (b, gl)) := rfl
theorem pdH_new {cor : Pt → Bool} {s : Msgs Pt L X O} {i x} (n : i ∉ keys (s x)) : pdH K cor d s (i, x) =
    (if Last cor (s x) x.r.W i then Dist.pure (neg K (msum K (s x) (·.2))) else d).map fun p => (p, put s x ((i, p) :: s x)) := by
  have : lookup (s x) i = none := by
    simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
    exact fun e he z => n (List.mem_map.2 ⟨e, he, z⟩)
  simp only [pdH, pads, this]
end eqs
variable (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem E_up (P : Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) α) (b : BSt Pt Pb L X O) (gl : GL Pt L X O) (t : σ) (G) :
    ((up P).run (onAdv (gxN B Q') st ad) ((b, gl), t)).E G =
      (P.run (onAdv (bxN B) st ad) (b, t)).E fun r => G (r.1, ((r.2.1, gl), r.2.2)) := by
  induction P generalizing b t with
  | ret x => simp only [up, Prog.run, E_pure]
  | coin e k ih => simp only [up, Prog.run, E_bind]; exact E_congr _ fun y => ih y b t
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [up, Prog.run, E_bind, onAdv, wrap, gxN_l, E_map, E_run_map]
      exact E_congr _ fun r => ih _ _ _
    | inr q =>
      simp only [up, Prog.run, E_bind, onAdv, E_map]
      exact E_congr _ fun r => ih _ _ _

noncomputable abbrev low1 (S : Par Pt R K) (B : BoxPar Pt X O) (st : SS σ Pt Pb X) (L : Type) :=
  both (wrap (dlH S B.cor B.x0) st) (tgH (Z := Msg Pt R L X O) B.cor)
theorem pad_hon (hL : Linear K B) (s : RS2 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ) (q : GH Pt L X O) (h : Rel2 S co B Q' s s')
    (f : BB Pb O × RS2 Pt R Pb L X O σ → Rat) (f' : BB Pb O × IS2 Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel2 S co B Q' t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (sumH S B Q') (both (low1 S B st L) (pdH K B.cor d)) s q).E f ≤
      ((wrap (gxH B Q') st s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨ps, mk⟩, z, pd⟩ := s
  obtain ⟨⟨sv, ms⟩, ⟨b, gl⟩, t'⟩ := s'
  obtain ⟨h, hx⟩ := h
  simp only at h hx
  rcases q with q | ⟨i, x⟩
  · have := sim_hon st hL _ _ q h (fun r => if Grows ps r.2.1 then f (r.1, ((r.2.1, mk), (r.2.2, pd))) else 0)
      (fun r => f' (r.1, ((r.2.1, ms), ((r.2.2.1, gl), r.2.2.2)))) fun a t t' k => by
        split
        · next g => exact hf _ _ _ ⟨k, hx.grow g⟩
        · exact h0 _
    simp only [wrap, sumH, gxH_l, E_map, E_run_map, E_bothL] at this ⊢
    exact Rat.le_trans ((always_paH S B ps q).mono_run _ _ fun r g => by rw [if_pos g]; exact Rat.le_refl) this
  · obtain ⟨⟨⟨c, v⟩, t⟩, T⟩ := z
    obtain ⟨e, h⟩ := h
    simp only at e h
    subst e
    have hc := h.cache
    subst hc
    simp only [wrap, sumH, gxH_r, E_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine readAll_sim B.cor st i x.r.G h.core t _ _ fun y a c' v' s' hc e1 e3 hy => ?_
      have hx' := hx.grow (grows_put ps i (t := { ps i with sh := a }) e3)
      cases y with
      | false => exact hf _ _ _ ⟨⟨rfl, h.grow hc e1 e3⟩, hx'⟩
      | true => exact hf _ _ _ ⟨⟨rfl, h.grow hc e1 e3⟩,
          hx'.ask ⟨ok.1, ok.2.1, ok.2.2.1, hL _ _ ok.2.2.2.1, by rw [put_self]; exact hy rfl⟩⟩
    · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨⟨rfl, h⟩, hx⟩

theorem pad_adv (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hQ' : SumSets S co Q') (hd : Flat K d)
    (s : RS2 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ) (q : GA Pt R L X O (DN Pt X ⊕ A)) (h : Rel2 S co B Q' s s')
    (f : GC Pt R L X O (Option (R → X) ⊕ C) × RS2 Pt R Pb L X O σ → Rat)
    (f' : GC Pt R L X O (Option (R → X) ⊕ C) × IS2 Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel2 S co B Q' t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (sumN S co B) (both (low1 S B st L) (pdH K B.cor d))
      (both (both (onAdv (dlN Pb S B.cor B.x0) st ad) tgA) pdA) s q).E f ≤
      (wrap (padStep S co B.cor d A C) (onAdv (gxN B Q') st ad) s' q).E f' := by
  obtain ⟨⟨ps, mk⟩, z, pd⟩ := s
  obtain ⟨⟨sv, ms⟩, ⟨b, gl⟩, t'⟩ := s'
  obtain ⟨h, hx⟩ := h
  simp only at h hx
  have old := fun q => sim_adv st ad hS hQ _ _ q h
    (fun r => if Grows ps r.2.1 then f (lift1 r.1, ((r.2.1, mk), (r.2.2, pd))) else 0)
    (fun r => f' (lift1 r.1, ((r.2.1, ms), ((r.2.2.1, gl), r.2.2.2)))) (fun a t t' k => by
      split
      · next g => exact hf _ _ _ ⟨k, hx.grow g⟩
      · exact h0 _) fun _ => h0 _
  rcases q with (q | ⟨i, x⟩) | q | e
  · have := old (.inl q)
    rw [E_wrap] at this
    rw [E_wrap]; simp only [padStep, E_run_map, E_up]
    refine Rat.le_trans ?_ this
    simp only [onAdv, wrap, sumN, E_map, E_run_map, E_bothL]
    exact (always_paN S B ps q).mono_run _ _ fun r g => by rw [if_pos g]; exact Rat.le_refl
  · obtain ⟨⟨⟨c, v⟩, t⟩, T⟩ := z
    obtain ⟨e, h⟩ := h
    simp only at e h
    subst e
    have hc := h.cache
    subst hc
    rw [E_wrap]
    simp only [padStep, E_ask]
    simp only [onAdv, wrap, gxN_log, sumN, E_map, E_ret, hx.keys_ms]
    by_cases a : (i, x) ∈ gl ∧ i ∉ keys (pd x)
    · have a' : (mk i).asked x = true ∧ (mk i).sent x = false :=
        ⟨(hx.asked i x).2 a.1, Bool.eq_false_iff.2 fun z => a.2 ((hx.sent i x).1 z)⟩
      rw [if_pos a, if_pos a']
      simp only [E_run_map, E_bothR, E_call, pdH_new a.2, E_map]
      have lst : Last B.cor (ms x) x.r.W i ↔ Last B.cor (pd x) x.r.W i := by simp only [Last, hx.keys_ms]
      by_cases l : Last B.cor (pd x) x.r.W i
      · have all : AllAsked B.cor gl x ∧ (x.gate = true → Holds x.chk (b.c.val B.x0)) :=
          ⟨⟨⟨i, a.1⟩, fun j m o => if e : j = i then e ▸ a.1 else hx.sub x j (l j m o e)⟩,
           fun g => by rw [(hQ' x (hx.ok i x a.1).2.2.1).1] at g; cases g⟩
        rw [if_pos l, if_pos (lst.2 l), E_pure, E_ask]
        simp only [onAdv, wrap, gxN_look, if_pos all, E_map, E_ret]
        have k := hx.send a.1 a.2 (neg K (msum K (pd x) (·.2)))
        have eq : pc S co ps x i + neg K (msum K (pd x) (·.2)) = x.r.fn (b.c.val B.x0) + neg K (known S co B.cor sv x.r) +
            neg K (msum K (ms x) (·.2)) := by
          rw [hx.ms x, msum_map, msum_add]; exact last_eq _ _ _ _ _ (hx.total hS hQ' h.core a.1 a.2 l)
        rw [← eq]; exact hf _ _ _ ⟨⟨rfl, h⟩, k⟩
      · rw [if_neg l, if_neg fun z => l (lst.1 z), E_coin]
        simp only [E_ret]
        rw [← hd.shift (pc S co ps x i) fun u => f' (_, ((sv, put ms x ((i, u) :: ms x)), ((b, gl), t)))]
        exact E_mono _ fun u => hf _ _ _ ⟨⟨rfl, h⟩, hx.send a.1 a.2 u⟩
    · have a' : ¬ ((mk i).asked x = true ∧ (mk i).sent x = false) := fun z =>
        a ⟨(hx.asked i x).1 z.1, fun m => by rw [(hx.sent i x).2 m] at z; cases z.2⟩
      rw [if_neg a, if_neg a']
      simp only [E_ret]; exact hf _ _ _ ⟨⟨rfl, h⟩, hx⟩
  · have := old (.inr q)
    rw [E_wrap] at this
    rw [E_wrap]; simp only [padStep, E_run_map, E_up]
    refine Rat.le_trans ?_ this
    have g : Grows ps ps := fun _ => Ext.refl _
    generalize both (onAdv (dlN Pb S B.cor B.x0) st ad) tgA = A1
    simp only [onAdv, both, E_map, if_pos g]
    exact Rat.le_refl
  · exact e.elim

theorem pad_init (ini : Dist σ) (f : RS2 Pt R Pb L X O σ → Rat) (f' : IS2 Pt Pb L X O σ → Rat)
    (hf : ∀ s s', Rel2 S co B Q' s s' → f s ≤ f' s') :
    ((((ini.map fun s => (((fun _ => none, fun _ => none) : Cache Pb X × Vis X), s)).bind fun s =>
      (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).bind fun s =>
        (Dist.pure ((fun _ => []) : Msgs Pt L X O)).map fun t => (s, t)).map
        fun s => (((fun _ => {}, fun _ => {}) : PSt2 Pt R Pb L X O), s)).E f ≤
    ((ini.map fun s => (((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), ([] : GL Pt L X O)), s)).map
      fun s => ((((fun _ => none) : Vis X), ((fun _ => []) : Msgs Pt L X O)), s)).E f' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun s => hf _ _ ⟨⟨rfl, Inv.start _⟩, ⟨fun _ _ => by simp, fun _ _ m => (by cases m), fun _ _ => by simp [keys],
    fun _ _ m => (by cases m), fun _ => List.nodup_nil, fun _ => rfl⟩⟩
/-- **Weighted shares under zero-sum pads realize sums**, beside verified openings, on any source. -/
theorem pads_realizes (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (d : Dist O)
    (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (hQ' : SumSets S co Q') (hd : Flat K d) (Z : Src Pt Pb X A C) :
    Realizes 0 (padEngine S co B Q' d ((deal S B.cor B.x0).on Z)) (padSim S co B.cor d A C) ((gbox B Q').on Z) :=
  Le.of_sim (Rel2 (σ := Z.σ) S co B Q')
    (fun f f' hf _ => pad_init Z.init f f' hf)
    (fun s s' q h f f' hf h0 => pad_hon Z.hon hL s s' q h f f' hf h0)
    fun s s' q h f f' hf h0 => by
      have e1 : (padEngine S co B Q' d ((deal S B.cor B.x0).on Z)).adv = onAdv (sumN S co B)
          (both (low1 S B Z.hon L) (pdH K B.cor d)) (both (both (onAdv (dlN Pb S B.cor B.x0) Z.hon Z.adv) tgA) pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_hon, par_adv, par_adv, on_adv]; rfl
      have e2 := on_adv (gbox (Pb := Pb) B Q') Z
      show ((padEngine S co B Q' d ((deal S B.cor B.x0).on Z)).adv s q).E f ≤
        (wrap (padStep S co B.cor d A C) ((gbox B Q').on Z).adv s' q).E f'
      rw [e1, e2]
      exact pad_adv Z.hon Z.adv hS hQ hQ' hd s s' q h f f' hf h0
/-- Weighted shares under zero-sum pads realize sums on any source of shares that realizes the dealt source, with the same error `δ`. -/
theorem pads_of {δ : Rat} {A' C' : Type} (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O)
    (Q' : GReq Pt L X O → Prop) (d : Dist O) (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B)
    (hQ' : SumSets S co Q') (hd : Flat K d) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (padEngine S co B Q' d Y) ((((τ.left _ _).left _ _).right _ _).comp (padSim S co B.cor d A C)) ((gbox B Q').on Z) :=
  Le.mono (Realizes.serial (summers S co B Q') ((h.parL _).parL _) (pads_realizes S co B Q' d hS hQ hL hQ' hd Z))
    (le_of_eq' (Rat.add_zero δ))

end Frm.Sum
