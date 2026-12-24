import Frm.LssInv
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}

noncomputable def dlN (Pb : Type) (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) :
    Cache Pb X × Vis X → DN Pt X → SP Pt Pb X (Option (R → X) × (Cache Pb X × Vis X)) := (deal S cor x0).net
theorem dlN_set (cor) (x0 : X) (c : Cache Pb X) (v : Vis X) (g k : Nat) (u) : dlN Pb S cor x0 (c, v) (.set g k u) =
    if v (g, k) = none then .ret (none, (c, put v (g, k) (some u))) else Prog.fail := rfl
theorem dlN_peek (cor) (x0 : X) (c : Cache Pb X) (v : Vis X) (g : Nat) (j : Pt) : dlN Pb S cor x0 (c, v) (.peek g j) =
    if cor j then .ret (some (S.share (v.at K (g, S.com j)) (c.val x0 g) j), (c, v.fix K (g, S.com j))) else .ret (none, (c, v)) := rfl
abbrev RS (Pt R Pb L X O σ : Type) := (Pt → St Pt R Pb L X O) × (((Cache Pb X × Vis X) × σ) × List (Pt × Msg Pt R L X O))
abbrev IS (Pt Pb L X O σ : Type) := Vis X × (BSt Pt Pb L X O × σ)
def Rel (S : Par Pt R K) (B : BoxPar Pt X O) (s : RS Pt R Pb L X O σ) (s' : IS Pt Pb L X O σ) : Prop :=
  s.2.1.2 = s'.2.2 ∧ Inv S B s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 s'.1 s'.2.1
noncomputable def paH (S : Par Pt R K) (B : BoxPar Pt X O) (s : Pt → St Pt R Pb L X O) (q : BH Pt L X O) :
    Prog (LH Pt R L X O) (LB Pb R X) (BB Pb O × (Pt → St Pt R Pb L X O)) :=
  (onCall S B (s (who q)) q).map fun x => (x.1, put s (who q) x.2)
noncomputable def paN (S : Par Pt R K) (B : BoxPar Pt X O) (s : Pt → St Pt R Pb L X O) (q : Dlv Pt R L X O) :
    Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O)) :=
  if B.cor q.1 then .ret (false, s) else (onList S q.1 (s q.1) q.2.1 q.2.2).map fun x => (x.1, put s q.1 x.2)

variable (st : SS σ Pt Pb X) (ad : Step σ A C)

theorem sim_hon (hL : Linear K B) (s : RS Pt R Pb L X O σ) (s' : IS Pt Pb L X O σ) (q : BH Pt L X O) (h : Rel S B s s')
    (f : BB Pb O × RS Pt R Pb L X O σ → Rat) (f' : BB Pb O × IS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel S B t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (paH S B) (both (wrap (dlH S B.cor B.x0) st) (tgH B.cor)) s q).E f ≤
      ((wrap (bxH B) st s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨ps, ⟨⟨c, v⟩, t⟩, T⟩ := s
  obtain ⟨sv, b, t'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  have hc := h.cache
  subst hc
  cases q with
  | info i g =>
    simp only [wrap, paH, onCall, who, bxH_info, E_map, E_run_map, E_bothL]
    exact read_sim B.cor st h.core t i g _ _ fun o a c' v' s' hc e1 e3 _ => hf _ _ _ ⟨rfl, h.grow hc e1 e3⟩
  | opn i r =>
    simp only [wrap, paH, onCall, who, bxH_opn, E_map, E_run_map]
    split
    · rename_i ok
      simp only [E_run_bind, E_run_map, E_bothL]
      refine readAll_sim B.cor st i r.G h.core t _ _ fun x a c' v' s' hc e1 e3 hx => ?_
      have h' := h.grow hc e1 e3
      cases x with
      | false => simp only [Bool.false_eq_true, if_false, run, E_pure]; exact hf _ _ _ ⟨rfl, h'⟩
      | true =>
        simp only [if_true, E_run_map, E_bothR, call, run, tgH_send, E_bind, E_pure]
        have := h'.send (hL _ _ ok.2.2.2) ok.2.1 ok.2.2.1 (by rw [put_self]; exact hx rfl)
        rw [put_twice, put_self] at this
        exact hf _ _ _ ⟨rfl, this⟩
    · simp only [run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, h⟩
  | get i r =>
    simp only [wrap, paH, onCall, who, bxH_get, E_map, E_run_map, run, E_pure, put_id, h.got]
    exact hf _ _ _ ⟨rfl, h⟩

theorem sim_adv (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (s : RS Pt R Pb L X O σ) (s' : IS Pt Pb L X O σ)
    (q : EA Pt R L X O (DN Pt X ⊕ A)) (h : Rel S B s s') (f : EC Pt R L X O (Option (R → X) ⊕ C) × RS Pt R Pb L X O σ → Rat)
    (f' : EC Pt R L X O (Option (R → X) ⊕ C) × IS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel S B t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (paN S B) (both (wrap (dlH S B.cor B.x0) st) (tgH B.cor)) (both (onAdv (dlN Pb S B.cor B.x0) st ad) tgA) s q).E f ≤
      (wrap (step S B.cor A C) (onAdv (bxN B) st ad) s' q).E f' := by
  obtain ⟨ps, ⟨⟨c, v⟩, t⟩, T⟩ := s
  obtain ⟨sv, b, t'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  rcases q with ⟨i, r, e⟩ | ((⟨g, k, u⟩ | ⟨g, j⟩) | a) | _
  · simp only [onAdv, wrap, paN, step, E_map]
    by_cases hi : B.cor i = true
    · simp only [hi, if_true, run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    · simp only [hi, if_false, Bool.false_eq_true, E_run_map, E_run_bind, E_getLog, onList, h.own, ← h.tags]
      by_cases h1 : (i, r, e i) ∈ T ∧ ∃ x, S.Code (S.com i) r.W e x
      · simp only [eq_true h1, true_and, if_true, E_run_map, E_bothR, E_checkEach]
        by_cases h2 : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T
        · obtain ⟨p1, p2⟩ := h.passes hQ h1.1 h1.2 h2
          simp only [eq_true h2, decide_true, if_true, run, onAdv, wrap, bxN_allow, if_pos p1, E_bind, E_map, E_pure, p2]
          exact hf _ _ _ ⟨rfl, h.take p1.1⟩
        · simp only [eq_false h2, decide_false, Bool.false_eq_true, if_false, run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, h⟩
      · simp only [eq_false h1, false_and, if_false, run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [onAdv, both, wrap, step, dlN_set, E_map]
    by_cases hv : v (g, k) = none
    · simp only [hv, h.core.unset _ hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, h.set (k := (g, k)) u hv⟩
    · simp only [hv, if_false, E_run_fail]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dlN_peek, E_map]
    by_cases hj : B.cor j = true
    · simp only [hj, if_true, run, E_pure, hS.peek hj, h.core.link]
      exact hf _ _ _ ⟨rfl, h.fix _⟩
    · simp only [hj, if_false, Bool.false_eq_true, run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_onAdvR, call, run, E_bind, E_pure]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_getLog, ← h.tags]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ ⟨rfl, h⟩

theorem sim_init (ini : Dist σ) (f : RS Pt R Pb L X O σ → Rat) (f' : IS Pt Pb L X O σ → Rat)
    (hf : ∀ s s', Rel S B s s' → f s ≤ f' s') :
    (((ini.map fun s => (((fun _ => none, fun _ => none) : Cache Pb X × Vis X), s)).bind fun s =>
      (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).map
        fun s => ((fun _ => ({} : St Pt R Pb L X O)), s)).E f ≤
    ((ini.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (((fun _ => none) : Vis X), s)).E f' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun s => hf _ _ ⟨rfl, Inv.start _⟩

theorem eng_adv (S : Par Pt R K) (B : BoxPar Pt X O) (Z : Src Pt Pb X A C) :
    (engine (L := L) S B ((deal S B.cor B.x0).on Z)).adv = onAdv (paN S B) (both (wrap (dlH S B.cor B.x0) Z.hon) (tgH B.cor))
      (both (onAdv (dlN Pb S B.cor B.x0) Z.hon Z.adv) tgA) := by
  refine (on_adv _ _).trans ?_
  rw [par_hon, par_adv, on_adv]; rfl
/-- **Openings on a linear secret sharing scheme realize F_open**, on any source, for linear maps into any module. -/
theorem lss_realizes (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B)
    (Z : Src Pt Pb X A C) :
    Realizes 0 (engine (L := L) S B ((deal S B.cor B.x0).on Z)) (sim S B.cor A C) ((box B).on Z) :=
  Le.of_sim (Rel (σ := Z.σ) S B) (fun f f' hf _ => sim_init Z.init f f' hf)
    (fun s s' q h f f' hf _ => sim_hon Z.hon hL s s' q h f f' hf)
    fun s s' q h f f' hf h0 => by
      have e1 := eng_adv (L := L) S B Z
      have e2 := on_adv (box (L := L) (Pb := Pb) B) Z
      show ((engine S B ((deal S B.cor B.x0).on Z)).adv s q).E f ≤ (wrap (step S B.cor A C) ((box B).on Z).adv s' q).E f'
      rw [e1, e2]
      exact sim_adv Z.hon Z.adv hS hQ s s' q h f f' hf h0
/-- The same on any source of shares that realizes the dealt source. -/
theorem lss_of {δ : Rat} {A' C' : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q)
    (hL : Linear K B) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ} (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (engine (L := L) S B Y) (((τ.left _ _).right _ _).comp (sim S B.cor A C)) ((box B).on Z) :=
  Le.mono (Realizes.serial (parties S B) (h.parL _) (lss_realizes S B hS hQ hL Z)) (le_of_eq' (Rat.add_zero δ))

end Frm.Lss
