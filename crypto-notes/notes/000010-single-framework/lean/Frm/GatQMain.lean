import Frm.GatQ
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {loc : Loc Pt R L X O} {cor : Pt → Bool}
  {Q' : GReq Pt L X O → Prop} {d : Dist O} {x0 : X}
abbrev RS3 (Pt R Pb L X O σ : Type) := QSt Pt R Pb L X O × (((Cache Pb X × Vis X) × σ) × Msgs Pt L X O)
def Rel3 (S : Par Pt R K) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (x0 : X)
    (s : RS3 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ) : Prop :=
  s'.2 = ((⟨s.2.1.1.1, [], []⟩, s'.2.1.2), s.2.1.2) ∧ Core S x0 s.1.1 s.2.1.1.1 s.2.1.1.2 s'.1.1 ∧
    Ey (K := K) loc cor Q' s.1.1 s.1.2 s.2.2 s'.1.2 s'.2.1.2
abbrev bq (cor : Pt → Bool) (x0 : X) : BoxPar Pt X O := ⟨cor, fun _ => False, fun _ _ => True, x0⟩
theorem core_vis {sh : Pt → Cache Pb (R → X)} {c : Cache Pb X} {v v' sv sv' : Vis X} (h : Core S x0 sh c v sv) (e : Ext v v')
    (hl : ∀ k, v'.at K k = sv'.at K k) (hu : ∀ k, v' k = none → sv' k = none) : Core S x0 sh c v' sv' :=
  ⟨hl, hu, fun i g hg => by
    obtain ⟨h1, h2, h3⟩ := h.held i g hg
    exact ⟨h1, e.some h2, by rw [h3]; simp only [Vis.at, e _ h2]⟩⟩
variable (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem quad_hon (hA : Adds S loc Q') (s : RS3 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ) (q : GH Pt L X O)
    (h : Rel3 S loc cor Q' x0 s s') (f : BB Pb O × RS3 Pt R Pb L X O σ → Rat) (f' : BB Pb O × IS2 Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel3 S loc cor Q' x0 t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (quadH cor Q') (both (wrap (dlH S cor x0) st) (pdH K cor d)) s q).E f ≤
      ((wrap (gxH (bq cor x0) Q') st s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨sh, mk⟩, ⟨⟨c, v⟩, t⟩, pd⟩ := s
  obtain ⟨⟨sv, ms⟩, ⟨b, gl⟩, t'⟩ := s'
  obtain ⟨e, h, hx⟩ := h
  simp only at e h hx
  cases e
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [wrap, quadH, gxH_l, bxH_info, E_map, E_run_map, E_bothL]
    exact read_sim cor st h t i g _ _ fun o a c' v' s' hc e1 e3 _ => hf _ _ _ ⟨rfl, hc, hx.grow hA e3⟩
  · simp only [wrap, quadH, gxH_l, bxH_opn, false_and, and_false, if_false, E_map, E_run_map, E_ret]; exact hf _ _ _ ⟨rfl, h, hx⟩
  · simp only [wrap, quadH, gxH_l, bxH_get, List.not_mem_nil, if_false, E_map, E_run_map, E_ret]; exact hf _ _ _ ⟨rfl, h, hx⟩
  · simp only [wrap, quadH, gxH_r, E_map, GReq.Ok, implies_true, and_true]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine readAll_sim cor st i x.r.G h t _ _ fun y a c' v' s' hc e1 e3 hy => ?_
      cases y with
      | false => exact hf _ _ _ ⟨rfl, hc, hx.grow hA e3⟩
      | true => exact hf _ _ _ ⟨rfl, hc, (hx.grow hA e3).ask ⟨ok.1, ok.2.1, ok.2.2, by rw [put_self]; exact hy rfl⟩⟩
    · simp only [E_ret]; exact hf _ _ _ ⟨rfl, h, hx⟩
theorem quad_adv (hS : S.Hides cor) (hA : Adds S loc Q') (hd : Flat K d) (s : RS3 Pt R Pb L X O σ) (s' : IS2 Pt Pb L X O σ)
    (q : QA Pt L X O A) (h : Rel3 S loc cor Q' x0 s s') (f : QC R X O C × RS3 Pt R Pb L X O σ → Rat)
    (f' : QC R X O C × IS2 Pt Pb L X O σ → Rat) (hf : ∀ a t t', Rel3 S loc cor Q' x0 t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (quadN (K := K) loc) (both (wrap (dlH S cor x0) st) (pdH K cor d)) (both (onAdv (dlN Pb S cor x0) st ad) pdA) s q).E f ≤
      (wrap (quadStep S loc cor d A C) (onAdv (gxN (bq cor x0) Q') st ad) s' q).E f' := by
  obtain ⟨⟨sh, mk⟩, ⟨⟨c, v⟩, t⟩, pd⟩ := s
  obtain ⟨⟨sv, ms⟩, ⟨b, gl⟩, t'⟩ := s'
  obtain ⟨e, h, hx⟩ := h
  simp only at e h hx
  cases e
  rcases q with ⟨i, x⟩ | ((⟨g, k, u⟩ | ⟨g, j⟩) | a) | e
  · rw [E_wrap]
    simp only [quadStep, gLog, E_run_bind, E_ask]
    simp only [onAdv, wrap, gxN_log, quadN, E_map, E_ret, hx.keys_ms]
    by_cases a : (i, x) ∈ gl ∧ i ∉ keys (pd x)
    · have a' : (mk i).asked x = true ∧ (mk i).sent x = false :=
        ⟨(hx.asked i x).2 a.1, Bool.eq_false_iff.2 fun z => a.2 ((hx.sent i x).1 z)⟩
      rw [if_pos a, if_pos a']
      simp only [E_run_map, E_bothR, E_call, pdH_new a.2, E_map]
      have lst : Last cor (ms x) x.r.W i ↔ Last cor (pd x) x.r.W i := by simp only [Last, hx.keys_ms]
      by_cases l : Last cor (pd x) x.r.W i
      · have all : AllAsked cor gl x ∧ (x.gate = true → Holds x.chk (c.val x0)) :=
          ⟨⟨⟨i, a.1⟩, fun j m o => if e : j = i then e ▸ a.1 else hx.sub x j (l j m o e)⟩,
           fun g => by rw [(hA x (hx.ok i x a.1).2.2.1).1] at g; cases g⟩
        rw [if_pos l, if_pos (lst.2 l), E_pure, E_ask]
        simp only [onAdv, wrap, gxN_look, if_pos all, E_map, E_ret]
        have eq : loc x i ((sh i).val fun _ => 0) + neg K (msum K (pd x) (·.2)) =
            x.r.fn (c.val x0) + neg K (knownQ S loc cor sv x) + neg K (msum K (ms x) (·.2)) := by
          rw [hx.ms x, msum_map]
          exact (last_eq _ _ _ _ _ (hx.total hS hA h a.1 a.2 l)).trans (congrArg (fun z => _ + neg K z) (msum_add _ _ _).symm)
        rw [← eq]; exact hf _ _ _ ⟨rfl, h, hx.send a.1 a.2 _⟩
      · rw [if_neg l, if_neg fun z => l (lst.1 z), E_coin]
        simp only [E_ret]
        rw [← hd.shift (loc x i ((sh i).val fun _ => 0)) fun u => f' (_, ((sv, put ms x ((i, u) :: ms x)), ((_, gl), t)))]
        exact E_mono _ fun u => hf _ _ _ ⟨rfl, h, hx.send a.1 a.2 u⟩
    · have a' : ¬ ((mk i).asked x = true ∧ (mk i).sent x = false) := fun z =>
        a ⟨(hx.asked i x).1 z.1, fun m => by rw [(hx.sent i x).2 m] at z; cases z.2⟩
      rw [if_neg a, if_neg a']
      simp only [E_ret]; exact hf _ _ _ ⟨rfl, h, hx⟩
  · simp only [onAdv, both, wrap, quadStep, dlN_set, E_map]
    by_cases hv : v (g, k) = none
    · simp only [hv, h.unset _ hv, if_true, E_ret]
      refine hf _ _ _ ⟨rfl, core_vis h (fun k' h' => put_ne _ _ fun e => by rw [e, hv] at h'; contradiction) (fun k' => ?_) fun k' hw => ?_, hx⟩
      · by_cases e : k' = (g, k)
        · subst e; simp only [Vis.at, put_self]
        · simp only [Vis.at, put_ne _ _ e]; exact h.link k'
      · by_cases e : k' = (g, k)
        · subst e; simp only [put_self] at hw; cases hw
        · simp only [put_ne _ _ e] at hw ⊢; exact h.unset _ hw
    · simp only [hv, if_false, E_run_fail]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, quadStep, dlN_peek, E_map]
    by_cases hj : cor j = true
    · simp only [hj, if_true, E_ret, hS.peek hj, h.link]
      exact hf _ _ _ ⟨rfl, core_vis h (v.fix_ext _) (fun k' => by simp only [Vis.fix_at]; exact h.link k') fun k' hk => by
        simp only [Vis.fix, put_ne _ _ (Vis.fix_none hk).1]; exact h.unset _ (Vis.fix_none hk).2, hx⟩
    · simp only [hj, if_false, Bool.false_eq_true, E_ret]; exact hf _ _ _ ⟨rfl, h, hx⟩
  · simp only [wrap, quadStep, E_map, E_run_map, E_onAdvR, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, h, hx⟩
  · exact e.elim
theorem quad_init (ini : Dist σ) (f : RS3 Pt R Pb L X O σ → Rat) (f' : IS2 Pt Pb L X O σ → Rat)
    (hf : ∀ s s', Rel3 S loc cor Q' x0 s s' → f s ≤ f' s') :
    (((ini.map fun s => (((fun _ => none, fun _ => none) : Cache Pb X × Vis X), s)).bind fun s =>
        (Dist.pure ((fun _ => []) : Msgs Pt L X O)).map fun t => (s, t)).map
        fun s => (((fun _ _ => none, fun _ => {}) : QSt Pt R Pb L X O), s)).E f ≤
    ((ini.map fun s => (((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), ([] : GL Pt L X O)), s)).map
      fun s => ((((fun _ => none) : Vis X), ((fun _ => []) : Msgs Pt L X O)), s)).E f' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun s => hf _ _ ⟨rfl, ⟨fun _ => rfl, fun _ h => h, fun _ _ h => (by cases h)⟩, ⟨fun _ _ => by simp,
    fun _ _ m => (by cases m), fun _ _ => by simp [keys], fun _ _ m => (by cases m), fun _ => List.nodup_nil, fun _ => rfl⟩⟩
/-- **Local pieces under zero-sum pads realize sums** of any maps that split into such pieces. -/
theorem quad_realizes (S : Par Pt R K) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (d : Dist O) (x0 : X)
    (hS : S.Hides cor) (hA : Adds S loc Q') (hd : Flat K d) (Z : Src Pt Pb X A C) :
    Realizes 0 (quadEngine K loc cor Q' d ((deal S cor x0).on Z)) (quadSim S loc cor d A C) ((qbox cor x0 Q').on Z) :=
  Le.of_sim (Rel3 (σ := Z.σ) S loc cor Q' x0) (fun f f' hf _ => quad_init Z.init f f' hf)
    (fun s s' q h f f' hf _ => quad_hon Z.hon hA s s' q h f f' hf)
    fun s s' q h f f' hf h0 => by
      have e1 : (quadEngine K loc cor Q' d ((deal S cor x0).on Z)).adv = onAdv (quadN (K := K) loc)
          (both (wrap (dlH S cor x0) Z.hon) (pdH K cor d)) (both (onAdv (dlN Pb S cor x0) Z.hon Z.adv) pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv, on_adv]; rfl
      have e2 := on_adv (qbox (Pb := Pb) cor x0 Q') Z
      show ((quadEngine K loc cor Q' d ((deal S cor x0).on Z)).adv s q).E f ≤
        (wrap (quadStep S loc cor d A C) ((qbox cor x0 Q').on Z).adv s' q).E f'
      rw [e1, e2]
      exact quad_adv Z.hon Z.adv hS hA hd s s' q h f f' hf h0

end Frm.Sum
