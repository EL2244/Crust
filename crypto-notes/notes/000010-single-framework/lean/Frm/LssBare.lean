import Frm.LssCom
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O]

noncomputable def paV (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (s : Pt → St Pt R Pb L X O) (q : Dlv Pt R L X O) :
    Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O)) := if V q.2.1 then paN S B s q else .ret (false, s)
noncomputable def partiesV (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (Dlv Pt R L X O) Bool (LH Pt R L X O) (LB Pb R X) :=
  ⟨Pt → St Pt R Pb L X O, fun _ => {}, paH S B, paV S B V⟩
/-- **The mixed MPC layer** on a source of shares Y. -/
noncomputable def engineV (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) := (partiesV S B V).on (Y.par (tags B.cor (Msg Pt R L X O)))
noncomputable def stepV (S : Par Pt R K) (cor : Pt → Bool) (V : Req Pt L X O → Prop) (A C : Type) (v : Vis X)
    (q : EA Pt R L X O (DN Pt X ⊕ A)) : Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (EC Pt R L X O (Option (R → X) ⊕ C) × Vis X) :=
  match q with
  | .inl q => if V q.2.1 then step S cor A C v (.inl q) else .ret (.inl false, v)
  | .inr q => step S cor A C v (.inr q)
noncomputable def simV (S : Par Pt R K) (cor : Pt → Bool) (V : Req Pt L X O → Prop) (A C : Type) :
    Simu (EA Pt R L X O (DN Pt X ⊕ A)) (EC Pt R L X O (Option (R → X) ⊕ C)) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Vis X, fun _ => none, stepV S cor V A C⟩

variable {S : Par Pt R K} {B : BoxPar Pt X O} {V : Req Pt L X O → Prop} (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem Inv.passesV {ps : Pt → St Pt R Pb L X O} {c : Cache Pb X} {v sv : Vis X} {T : List (Pt × Msg Pt R L X O)}
    {b : BSt Pt Pb L X O} {i : Pt} {r : Req Pt L X O} {e : Pt → R → O} (hQ : S.Quorum B.cor (· = r.W)) (h : Inv S B ps c v T sv b)
    (hi : (i, r, e i) ∈ T) (hf : ∃ x, S.Code (S.com i) r.W e x) (ht : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T) :
    (b.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → b.Asked j r) ∧ S.value (S.com i) r.W e = r.fn (c.val B.x0) := by
  have all : ∀ j ∈ r.W, B.cor j = false → (j, r, e j) ∈ T := fun j hj hc => by
    by_cases e' : j = i
    · subst e'; exact hi
    · rcases ht j (List.mem_filter.2 ⟨hj, by simpa using e'⟩) with h' | h'
      · rw [hc] at h'; cases h'
      · exact h'
  refine ⟨⟨⟨_, (h.of_tag hi).1⟩, fun j hj hc => ⟨_, (h.of_tag (all j hj hc)).1⟩⟩, ?_⟩
  obtain ⟨hr, hW, -, _, _⟩ := h.log _ (h.of_tag hi).1
  simp only at hr hW
  obtain ⟨k, hk, Bs, a, hB, ha⟩ := hQ _ rfl
  rw [hk i hW] at hf ⊢
  refine value_true hr (fun x hx => ⟨(hB x hx).1, (hB x hx).2.2⟩) ha (ρ := fun g => v.at K (g, k)) (fun x hx => ?_) hf
  obtain ⟨a1, a2⟩ := h.of_tag (all x.1 (hB x hx).1 (hB x hx).2.1)
  rw [a2, Par.ent, if_pos (hB x hx).2.2, h.core.row hr (h.log _ a1).2.2.2.1 (hB x hx).2.2, hk x.1 (hB x hx).1]
theorem sim_advV (hQ : ∀ r, V r → S.Quorum B.cor (· = r.W)) (s : RS Pt R Pb L X O σ) (s' : IS Pt Pb L X O σ) (q : Dlv Pt R L X O)
    (h : Rel S B s s') (f : EC Pt R L X O (Option (R → X) ⊕ C) × RS Pt R Pb L X O σ → Rat)
    (f' : EC Pt R L X O (Option (R → X) ⊕ C) × IS Pt Pb L X O σ → Rat) (hf : ∀ a t t', Rel S B t t' → f (a, t) ≤ f' (a, t')) :
    ((wrap (paV S B V) (both (wrap (dlH S B.cor B.x0) st) (tgH B.cor)) s q).map fun r => (.inl r.1, r.2)).E f ≤
      (wrap (stepV S B.cor V A C) (onAdv (bxN B) st ad) s' (.inl q)).E f' := by
  obtain ⟨ps, ⟨⟨c, v⟩, t⟩, T⟩ := s
  obtain ⟨sv, b, t'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  obtain ⟨i, r, e⟩ := q
  simp only [wrap, paV, stepV, E_map]
  by_cases hv : V r
  · simp only [hv, if_true, paN, step]
    by_cases hi : B.cor i = true
    · simp only [hi, if_true, run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    · simp only [hi, if_false, Bool.false_eq_true, E_run_map, E_run_bind, E_getLog, onList, h.own, ← h.tags]
      by_cases h1 : (i, r, e i) ∈ T ∧ ∃ x, S.Code (S.com i) r.W e x
      · simp only [eq_true h1, true_and, if_true, E_run_map, E_bothR, E_checkEach]
        by_cases h2 : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T
        · obtain ⟨p1, p2⟩ := h.passesV (hQ r hv) h1.1 h1.2 h2
          simp only [eq_true h2, decide_true, if_true, run, onAdv, wrap, bxN_allow, if_pos p1, E_bind, E_map, E_pure, p2]
          exact hf _ _ _ ⟨rfl, h.take p1.1⟩
        · simp only [eq_false h2, decide_false, Bool.false_eq_true, if_false, run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, h⟩
      · simp only [eq_false h1, false_and, if_false, run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [hv, if_false, run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
theorem engV_adv (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (Z : Src Pt Pb X A C) :
    (engineV S B V ((deal S B.cor B.x0).on Z)).adv = onAdv (paV S B V) (both (wrap (dlH S B.cor B.x0) Z.hon) (tgH B.cor))
      (both (onAdv (dlN Pb S B.cor B.x0) Z.hon Z.adv) tgA) := by
  refine (on_adv _ _).trans ?_
  rw [par_hon, par_adv, on_adv]; rfl

/-- **The mixed MPC layer realizes F_open**, if the honest rows of the set recover for each request that passes V. -/
theorem mixed_realizes (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (hS : S.Hides B.cor)
    (hQ : ∀ r, V r → S.Quorum B.cor (· = r.W)) (hL : Linear K B) (Z : Src Pt Pb X A C) :
    Realizes 0 (engineV S B V ((deal S B.cor B.x0).on Z)) (simV S B.cor V A C) ((box B).on Z) :=
  Le.of_sim (Rel (σ := Z.σ) S B) (fun f f' hf _ => sim_init Z.init f f' hf)
    (fun s s' q h f f' hf _ => sim_hon Z.hon hL s s' q h f f' hf)
    fun s s' q h f f' hf h0 => by
      have e1 := engV_adv S B V Z
      have e2 := on_adv (box (L := L) (Pb := Pb) B) Z
      show ((engineV S B V ((deal S B.cor B.x0).on Z)).adv s q).E f ≤ (wrap (stepV S B.cor V A C) ((box B).on Z).adv s' q).E f'
      rw [e1, e2]
      cases q with
      | inl q => exact sim_advV Z.hon Z.adv hQ s s' q h f f' hf
      | inr q => exact sim_pass Z.hon Z.adv hS s s' q h f f' hf h0
theorem mixed_of {δ : Rat} {A' C' : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (hS : S.Hides B.cor)
    (hQ : ∀ r, V r → S.Quorum B.cor (· = r.W)) (hL : Linear K B) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (engineV S B V Y) (((τ.left _ _).right _ _).comp (simV S B.cor V A C)) ((box B).on Z) :=
  Le.mono (Realizes.serial (partiesV S B V) (h.parL _) (mixed_realizes S B V hS hQ hL Z)) (le_of_eq' (Rat.add_zero δ))
/-- Requests whose label is marked last are opened with unchecked opening shares, and the others are verified among the sets Q₂. -/
theorem last_bare (S : Par Pt R K) (B : BoxPar Pt X O) (last : L → Prop) (Q₂ : List Pt → Prop) (hS : S.Hides B.cor)
    (hQ : S.Quorum B.cor Q₂) (hL : Linear K B) (Z : Src Pt Pb X A C) :
    Realizes 0 (engineV S B (fun r => ¬ last r.lab ∧ Q₂ r.W) ((deal S B.cor B.x0).on Z))
      (simV S B.cor (fun r => ¬ last r.lab ∧ Q₂ r.W) A C) ((box B).on Z) :=
  mixed_realizes S B _ hS (fun _ x _ e => hQ _ (e ▸ x.2)) hL Z
/-- **Anyone combines unchecked opening shares**: true opening shares on rows that recover give the value. -/
theorem bare_combine (S : Par Pt R K) {r : Req Pt L X O} (hr : Lin K r.G r.fn) {c : Nat} {Bs : List (Pt × R)} {a}
    (hB : ∀ b ∈ Bs, S.com b.1 = c ∧ b.2 ∈ S.rows b.1) (ha : S.Recovers c Bs a) (ρ : Nat → Nat → X) (x : Nat → X) :
    msum K Bs (fun b => Mod.smul (a b) (S.ent b.1 r (fun g => S.share (ρ g) (x g) b.1) b.2)) = r.fn x := by
  rw [← ha.row (r.fn x) fun j => r.fn fun g => ρ g j + Mod.smul (S.κ c j) (x g)]
  exact msum_congr fun b hb => by
    simp only [Par.ent, Par.share, (hB b hb).1, (hB b hb).2, if_true, row_ell]; rw [lin_row hr c x _ b.2]

end Frm.Lss
