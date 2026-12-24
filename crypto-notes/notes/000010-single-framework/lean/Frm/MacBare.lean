import Frm.MacInst
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O} {lam : Nat}

noncomputable def paV (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat) (V : Req Pt L X O → Prop) (s : Nat × (Pt → St Pt R Pb L X O))
    (q : Dlv Pt R L X O) : Prog (MH Pt R L X O) (MB Pt R K Pb X) (Bool × (Nat × (Pt → St Pt R Pb L X O))) :=
  if V q.2.1 then paN S B lam s q else .ret (false, s)
noncomputable def partiesV (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat) (V : Req Pt L X O → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (Dlv Pt R L X O) Bool (MH Pt R L X O) (MB Pt R K Pb X) :=
  ⟨Nat × (Pt → St Pt R Pb L X O), (n, fun _ => {}), paH S B, paV S B lam V⟩
/-- **The mixed MPC layer.** A list is taken only for a request that passes V. -/
noncomputable def engineV (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat) (V : Req Pt L X O → Prop)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (partiesV S B lam n V).on (Y.par (tags B.cor (Msg Pt R L X O)))
noncomputable def stepV (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (V : Req Pt L X O → Prop) (A C : Type) (s : Nat × Fix Pt R K X)
    (q : EA Pt R L X O (DN Pt R K X ⊕ A)) :
    Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (EC Pt R L X O (View Pt R K X ⊕ C) × (Nat × Fix Pt R K X)) := match q with
  | .inl q => if V q.2.1 then step S cor lam A C s (.inl q) else .ret (.inl false, s)
  | .inr q => step S cor lam A C s (.inr q)
noncomputable def simV (S : Par Pt R K) (cor : Pt → Bool) (lam n : Nat) (V : Req Pt L X O → Prop) (v0 : Fix Pt R K X) (A C : Type) :
    Simu (EA Pt R L X O (DN Pt R K X ⊕ A)) (EC Pt R L X O (View Pt R K X ⊕ C)) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Nat × Fix Pt R K X, (n, v0), stepV S cor lam V A C⟩
def badV {σ : Type} (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (V : Req Pt L X O → Prop) (s : IS Pt R K Pb L X O σ)
    (q : EA Pt R L X O (DN Pt R K X ⊕ A)) (ω : Keys Pt K) : Prop := match q with
  | .inl q => V q.2.1 ∧ bad (A := A) S cor lam s (.inl q) ω
  | _ => False

variable {ω : Keys Pt K} (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C) {V : Req Pt L X O → Prop}
theorem sim_dlv (hS : S.Hides B.cor) (s : RS Pt R K Pb L X O Z.σ) (s' : IS Pt R K Pb L X O Z.σ) (q : Dlv Pt R L X O)
    (hQ : S.Quorum (fun _ => false) (· = q.2.1.W)) (h : Rel S B ω s s') (hb : ¬ bad (A := A) S B.cor lam s' (.inl q) ω)
    (f : EC Pt R L X O (View Pt R K X ⊕ C) × RS Pt R K Pb L X O Z.σ → Rat)
    (f' : EC Pt R L X O (View Pt R K X ⊕ C) × IS Pt R K Pb L X O Z.σ → Rat) (hf : ∀ a t t', Rel S B ω t t' → f (a, t) ≤ f' (a, t')) :
    ((wrap (paN S B lam) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) s q).map fun r => (.inl r.1, r.2)).E f ≤
      (wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) s' (.inl q)).E f' := by
  obtain ⟨⟨n, ps⟩, ⟨⟨ω', c, v⟩, t⟩, T⟩ := s
  obtain ⟨⟨n', sv⟩, b, t'⟩ := s'
  obtain ⟨e, e1, e2, h⟩ := h
  simp only at e e1 e2 h
  subst e e1 e2
  · simp only [wrap, paN, step, E_map]
    by_cases hn : n = 0
    · simp only [hn, if_true, E_run_fail]; exact Rat.le_refl
    by_cases hi : B.cor q.1 = true
    · simp only [hn, hi, if_true, if_false, run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
    have acc := h.accept (q := q) hS (fun _ => hQ) fun x => hb ⟨hn, x⟩
    simp only [hn, hi, if_false, Bool.false_eq_true, E_run_map, E_run_bind, E_getLog, onList, E_bothL, E_dK, ← h.tags]
    by_cases h1 : SimOk S B.cor lam sv T q
    · obtain ⟨p1, p2⟩ := h.passes hS (fun _ => hQ) h1
      obtain ⟨r1, r2⟩ := acc.2 h1
      simp only [eq_true h1, eq_true r1, if_true, E_run_map, E_bothR, E_checkEach, eq_true r2, decide_true, run, onAdv, wrap,
        bxN_allow, if_pos p1, E_bind, E_map, E_pure, p2]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.take p1.1⟩
    · simp only [eq_false h1, if_false, run, E_pure]
      split
      · rename_i r1
        have r2 : ¬ ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1, q.2.2.1 j, none) ∈ T := fun x => h1 (acc.1 ⟨r1, x⟩)
        simp only [E_run_map, E_bothR, E_checkEach, eq_false r2, decide_false, Bool.false_eq_true, if_false, put_id]
        exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
      · simp only [run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
theorem sim_rest (s : RS Pt R K Pb L X O Z.σ) (s' : IS Pt R K Pb L X O Z.σ) (q : (DN Pt R K X ⊕ A) ⊕ Unit) (h : Rel S B ω s s')
    (f : EC Pt R L X O (View Pt R K X ⊕ C) × RS Pt R K Pb L X O Z.σ → Rat)
    (f' : EC Pt R L X O (View Pt R K X ⊕ C) × IS Pt R K Pb L X O Z.σ → Rat) (hf : ∀ a t t', Rel S B ω t t' → f (a, t) ≤ f' (a, t'))
    (h0 : ∀ r, 0 ≤ f' r) :
    ((both (dA S B.cor B.x0 Ω v0 Z) tgA s.2 q).map fun r => (.inr r.1, (s.1, r.2))).E f ≤
      (wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) s' (.inr q)).E f' := by
  obtain ⟨⟨n, ps⟩, ⟨⟨ω', c, v⟩, t⟩, T⟩ := s
  obtain ⟨⟨n', sv⟩, b, t'⟩ := s'
  obtain ⟨e, e1, e2, h⟩ := h
  simp only at e e1 e2 h
  subst e e1 e2
  rcases q with ((⟨g, k, u⟩ | a | _) | a) | _
  · simp only [onAdv, both, wrap, step, dA_set, E_map]
    by_cases hv : v.1 (g, k) = none
    · simp only [hv, h.core.unset _ hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.set (k := (g, k)) u hv⟩
    · simp only [hv, if_false, E_zero_dist]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dA_keys, E_map]
    by_cases hv : v.2 = none
    · simp only [hv, h.core.unsetK hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.keys a hv⟩
    · simp only [hv, if_false, E_zero_dist]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dA_look, E_map, run, E_pure, funext h.core.link, h.core.linkK]
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_onAdvR, call, run, E_bind, E_pure]
    simp only [onAdv, both, dA_pass, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_getLog, ← h.tags]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
theorem engV_adv (n : Nat) : (engineV S B lam n V (dealM S B.cor B.x0 Ω v0 Z)).adv =
    onAdv (paV S B lam V) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) (both (dA S B.cor B.x0 Ω v0 Z) tgA) := by
  refine (on_adv _ _).trans ?_
  rw [par_hon, par_adv]; rfl
theorem wrapV_yes {σ : Type} {st : Step σ (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C)} {q : Dlv Pt R L X O} (h : V q.2.1) (x) :
    wrap (stepV S B.cor lam V A C) st x (.inl q) = wrap (step S B.cor lam A C) st x (.inl q) := by simp only [wrap, stepV, h, if_true]
theorem advV (hS : S.Hides B.cor) (hQ : ∀ r, V r → S.Quorum (fun _ => false) (· = r.W)) (s : RS Pt R K Pb L X O Z.σ)
    (s' : IS Pt R K Pb L X O Z.σ) (q) (h : Rel S B ω s s') (hb : ¬ badV S B.cor lam V s' q ω)
    (f : EC Pt R L X O (View Pt R K X ⊕ C) × RS Pt R K Pb L X O Z.σ → Rat)
    (f' : EC Pt R L X O (View Pt R K X ⊕ C) × IS Pt R K Pb L X O Z.σ → Rat) (hf : ∀ a t t', Rel S B ω t t' → f (a, t) ≤ f' (a, t'))
    (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (paV S B lam V) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) (both (dA S B.cor B.x0 Ω v0 Z) tgA) s q).E f ≤
      (wrap (stepV S B.cor lam V A C) (onAdv (bxN B) Z.hon Z.adv) s' q).E f' := by
  cases q with
  | inr q => exact sim_rest Ω v0 Z s s' q h f f' hf h0
  | inl q =>
    by_cases hv : V q.2.1
    · rw [wrapV_yes hv]
      have := sim_dlv Ω v0 Z hS s s' q (hQ _ hv) h (fun x => hb ⟨hv, x⟩) f f' hf
      simpa only [onAdv, wrap, paV, hv, if_true] using this
    · simp only [onAdv, wrap, paV, stepV, hv, if_false, E_map, run, E_pure]; exact hf _ _ _ h
theorem countV {ε : Rat} (hB : ∀ (v : Fix Pt R K X) (q : Dlv Pt R L X O), Ω.Pr (fun ω => decide (Forged S B.cor lam v q ω)) ≤ ε)
    (hε : 0 ≤ ε) (x : IS Pt R K Pb L X O Z.σ) (q : EA Pt R L X O (DN Pt R K X ⊕ A)) :
    Ω.Pr (fun ω => decide (badV S B.cor lam V x q ω)) ≤ x.1.1 * ε ∧
    ∀ r, (wrap (stepV S B.cor lam V A C) (onAdv (bxN B) Z.hon Z.adv) x q).Supp r →
      Ω.Pr (fun ω => decide (badV S B.cor lam V x q ω)) + r.2.1.1 * ε ≤ x.1.1 * ε := by
  cases q with
  | inr q => exact count Ω Z hB hε x (.inr q)
  | inl q =>
    by_cases hv : V q.2.1
    · rw [wrapV_yes hv, show (fun ω => decide (badV (A := A) S B.cor lam V x (.inl q) ω)) =
        fun ω => decide (bad (A := A) S B.cor lam x (.inl q) ω) from funext fun ω => decide_eq_decide.2 ⟨fun y => y.2, fun y => ⟨hv, y⟩⟩]
      exact count Ω Z hB hε x (.inl q)
    · have z : Ω.Pr (fun ω => decide (badV (A := A) S B.cor lam V x (.inl q) ω)) = 0 :=
        (E_congr _ fun ω => by show ind (decide _) = 0; rw [decide_eq_false fun y : badV (A := A) S B.cor lam V x (.inl q) ω => hv y.1, ind_false]).trans (E_zero _)
      rw [z]
      refine ⟨Rat.mul_nonneg Rat.natCast_nonneg hε, fun r hr => ?_⟩
      simp only [wrap, stepV, hv, if_false, run] at hr
      obtain ⟨y, hy, rfl⟩ := supp_map hr
      obtain rfl := supp_pure hy
      exact le_of_eq' (Rat.zero_add _)

/-- **MAC openings that deliver only the requests that pass V.** The rows of the set recover for each request in V. -/
theorem mixed_realizes (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (hS : S.Hides B.cor)
    (hQ : ∀ r, V r → S.Quorum (fun _ => false) (· = r.W)) (hL : Linear K B) (hF : Free K O) {Ω : Dist (Keys Pt K)} {lam : Nat}
    {ε : Rat} (hG : Guess Ω lam ε) (hε : 0 ≤ ε) (n : Nat) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engineV S B lam n V (dealM S B.cor B.x0 Ω v0 Z)) (simV S B.cor lam n V v0 A C) ((box B).on Z) := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have e2 : ((simV S B.cor lam n V v0 A C).on ((box B).on Z)).adv =
      wrap (stepV S B.cor lam V A C) (onAdv (bxN B) Z.hon Z.adv) := congrArg (wrap (stepV S B.cor lam V A C)) (on_adv (box B) Z)
  refine Comp.Mac.le_until_bad (R := engineV S B lam n V (dealM S B.cor B.x0 Ω v0 Z))
    (I := (simV S B.cor lam n V v0 A C).on ((box B).on Z)) Ω (Rel (σ := Z.σ) S B) (badV (σ := Z.σ) S B.cor lam V)
    (fun x : IS Pt R K Pb L X O Z.σ => x.1.1 * ε) (hΦ n) (fun _ => hΦ _) (fun f f' hf => init_le Ω v0 Z Z.init n f f' hf)
    (fun x hx => ?_) (fun ω s x q h f f' hf _ => sim_hon Ω v0 Z hL s x q h f f' hf) (fun ω s x q h hb f f' hf h0 => ?_)
    (fun x q r hr => ?_) fun x q => ?_
  · obtain ⟨y, _, rfl⟩ := supp_map hx
    exact Rat.le_refl
  · rw [engV_adv, e2]; exact advV Ω v0 Z hS hQ s x q h hb f f' hf h0
  · obtain ⟨y, _, rfl⟩ := supp_map hr
    exact Rat.le_refl
  · rw [e2]; exact countV Ω Z (forged_le hF hG B.cor) hε x q

end Frm.Mac
