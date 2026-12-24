import Frm.PadsPairAll
import Frm.GatServeTop
import Frm.DlLayers
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss Frm.Arr
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X M U O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}

/-- The MPC layer for pieces, on a source of shares Y and pairwise pads. -/
noncomputable def quadEnginePair (K : Type) [CommRing K] [Mod K X] [Mod K O] (loc : Loc Pt R L X O) (cor : Pt → Bool)
    (Q' : GReq Pt L X O → Prop) (d : Dist O) (Y : Src Pt Pb (R → X) A C) :=
  (quads (K := K) loc cor Q').on (Y.par (pairPads K cor d))
noncomputable def quadPairStep (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (A C : Type) (V : Tab Pt L X O) :
    (Pt × GReq Pt L X O) ⊕ (A ⊕ PKey Pt L X O) →
      Prog ((Pt × GReq Pt L X O) ⊕ (A ⊕ Empty)) (Option O ⊕ (C ⊕ Empty)) ((Option O ⊕ (C ⊕ Option O)) × Tab Pt L X O)
  | .inl q => (inL (call q)).bind fun m => .coin (addKnown K cor d V q m) fun r => .ret (.inl r.1, r.2)
  | .inr (.inl a) => (inR (inL (call a))).map fun c => (.inr (.inl c), V)
  | .inr (.inr k) => .coin (readPair cor d V k) fun r => .ret (.inr (.inr r.1), r.2)
/-- The simulator keeps the values of pairs with a corrupt party. -/
noncomputable def quadPair (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (A C : Type) :
    Simu ((Pt × GReq Pt L X O) ⊕ (A ⊕ PKey Pt L X O)) (Option O ⊕ (C ⊕ Option O))
      ((Pt × GReq Pt L X O) ⊕ (A ⊕ Empty)) (Option O ⊕ (C ⊕ Empty)) :=
  ⟨Tab Pt L X O, fun _ => none, quadPairStep K cor d A C⟩

section quad
variable {σ : Type} {loc : Loc Pt R L X O} {cor : Pt → Bool} {Q' : GReq Pt L X O → Prop} {d : Dist O}
  (st : SS σ Pt Pb (R → X)) (ad : Step σ A C)
theorem quadPair_hon (hn : ∀ x, Q' x → x.r.W.Nodup) (s : RealP Pt L X O (Pt → Cache Pb (R → X)) σ)
    (s' : IdealP Pt L X O (Pt → Cache Pb (R → X)) σ) (q) (h : LinkP K cor s s') (f : _ → Rat) (f' : _ × IdealP Pt L X O _ σ → Rat)
    (hf : ∀ a t t', LinkP K cor t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (quadH cor Q') (both st (ppH K cor d)) s q).E f ≤
      ((wrap (quadH cor Q') (both st (pdH K cor d)) s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨sh, mk⟩, y, T⟩ := s
  obtain ⟨V, _, _, pd⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, h⟩ := h
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [wrap, quadH, E_map, E_run_map, E_bothL]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map, E_ret]; exact hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map, E_ret]; exact hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, ?_⟩
      show Paired K cor (if _ then _ else _) _ _ _
      split
      · exact h.ask ⟨ok.1, ok.2.1, hn x ok.2.2⟩
      · exact h
    · simp only [E_ret]; exact hf _ _ _ ⟨rfl, rfl, h⟩
theorem quadPair_adv (hd : Flat K d) (s : RealP Pt L X O (Pt → Cache Pb (R → X)) σ) (s' : IdealP Pt L X O (Pt → Cache Pb (R → X)) σ)
    (q) (h : LinkP K cor s s') (f : _ → Rat) (f' : _ × IdealP Pt L X O _ σ → Rat)
    (hf : ∀ a t t', LinkP K cor t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (quadN (K := K) loc) (both st (ppH K cor d)) (both ad (readPair cor d)) s q).E f ≤
      (wrap (quadPairStep K cor d A C) (onAdv (quadN (K := K) loc) (both st (pdH K cor d)) (both ad pdA)) s' q).E f' := by
  obtain ⟨⟨sh, mk⟩, y, T⟩ := s
  obtain ⟨V, _, _, pd⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, h⟩ := h
  rw [E_wrap]
  rcases q with ⟨i, x⟩ | a | k
  · simp only [quadPairStep, E_run_bind, inL, call, E_ask]
    simp only [onAdv, wrap, quadN, E_map, E_ret]
    split
    · rename_i a
      simp only [E_run_map, E_bothR, E_call]
      simp only [inL, inR, E_ret, E_coin, addKnown, E_map]
      refine h.message hd a _ _ (fun _ _ => h0 _) fun p T' pd' V' k => ?_
      simp only [Mod.add_assoc (K := K)]; exact hf _ _ _ ⟨rfl, rfl, k⟩
    · simp only [inL, inR, E_ret, E_coin, addKnown, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [quadPairStep, E_run_map, E_onAdvR, E_bothL, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, h⟩
  · simp only [quadPairStep, E_coin, E_ret, onAdv, both, E_map]
    exact h.read k _ _ fun a T' V' k => hf _ _ _ ⟨rfl, rfl, k⟩
variable (loc cor Q') (hd : Flat K d) (hn : ∀ x, Q' x → x.r.W.Nodup) (Y : Src Pt Pb (R → X) A C)
include hd hn
theorem quadPair_realizes_quad : Realizes 0 (quadEnginePair K loc cor Q' d Y) (quadPair K cor d A C) (quadEngine K loc cor Q' d Y) :=
  Le.of_sim (LinkP K (σ := Y.σ) cor) (fun f f' hf _ => linkP_init Y.init _ f f' hf)
    (fun s s' q h f f' hf _ => quadPair_hon Y.hon hn s s' q h f f' hf) fun s s' q h f f' hf h0 => by
      have e1 : (quadEnginePair K loc cor Q' d Y).adv =
          onAdv (quadN (K := K) loc) (both Y.hon (ppH K cor d)) (both Y.adv (readPair cor d)) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      have e2 : (quadEngine K loc cor Q' d Y).adv = onAdv (quadN (K := K) loc) (both Y.hon (pdH K cor d)) (both Y.adv pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      show ((quadEnginePair K loc cor Q' d Y).adv s q).E f ≤ (wrap (quadPairStep K cor d A C) (quadEngine K loc cor Q' d Y).adv s' q).E f'
      rw [e1, e2]
      exact quadPair_adv Y.hon Y.adv hd s s' q h f f' hf h0
/-- The simulator for pairwise pads over pads over all of W. -/
noncomputable def quadPairAll (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (A C : Type) :=
  (quadPair (L := L) (X := X) K cor d A C).comp (((noName (Naming Pt L X O)).right _ _).right _ _)
/-- **Pieces under pairwise pads realize pieces under pads over all of W**, on any source of shares. -/
theorem quadPair_realizes_all :
    Realizes 0 (quadEnginePair K loc cor Q' d Y) (quadPairAll K cor d A C) (quadEngineAll K loc cor Q' d Y) :=
  ((quadPair_realizes_quad loc cor Q' hd hn Y).trans (((pads_all cor d).parR _).under _)).mono (le_of_eq' (Rat.add_zero 0))
end quad

section gate
variable [Mod K M] {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (S : Par Pt R K)
  (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
/-- The parties with masks, over pieces under pairwise pads, on a source Y of shares of values and masks. -/
noncomputable def gateEnginePair (Y : Src Pt Pb (R → X × M) A C) :=
  (gater V γ B Q').on (quadEnginePair K (locP S co) B.cor (Below V γ B Q') d Y)
/-- **Conditional sums under pairwise pads realize conditional sums under pads over all of W**, on any source of shares. -/
theorem gatePair_realizes_all (hd : Flat K d) (hn : ∀ x, Q' x → x.r.W.Nodup) (Y : Src Pt Pb (R → X × M) A C) :
    Realizes 0 (gateEnginePair V γ S co B Q' Y) ((quadPairAll K B.cor d A C).right _ _) (gateEngineAll V γ S co B Q' Y) :=
  (quadPair_realizes_all _ _ _ hd (fun _ ⟨x, _, e, q, _⟩ => e ▸ hn x q) Y).under _
/-- **Conditional sums under pairwise pads**, on any source of shares that realizes the dealt values and masks. -/
theorem gatePair_of (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor)
    (hV : Bilinear (X := X) V) (hC : Covered V γ Q') (hM : MultSets S co Q') {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X × M) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S B.cor (B.x0, V.m0)).on (covered V Z))) :
    Realizes δ (gateEnginePair V γ S co B Q' Y) (((quadPairAll K B.cor d _ _).right _ _).comp
      ((((τ.left _ _).right _ _).right _ _).comp (gateSimAll V γ S co B.cor A C))) ((gbox B Q').on Z) :=
  ((gatePair_realizes_all V γ S co B Q' hd (fun x q => (hM x q).1) Y).trans
    (gateAll_of V γ S co B Q' hD hd hQ hL hS hV hC hM h)).mono (le_of_eq' (Rat.zero_add δ))
end gate

section ordinary
open Frm.Dl
variable {f : Nat} {pt inv : Pt → K} {bad : List Pt} {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) {d : Dist O} (hd : Flat K d)
include hd
/-- **Plain sums among f + 1 parties, beside openings among 2f + 1**, on the ordinary dealer and pairwise pads. -/
theorem sumsPair_ordinary {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear K B)
    (hQ' : ∀ x, Q' x → x.gate = false ∧ Big (f + 1) x.r.W) :
    Realizes 0 (padEnginePair (sham f pt inv []) (coOf (sham f pt inv [])) B Q' d (ordinary f pt inv B.cor u Z))
      (((padPair K B.cor d _ _ _ _).comp (((noName _).right _ _).right _ _)).comp ((padShift K B.cor _ _ _ _).comp
        (((((simO K f B.cor u Z.born).left _ _).left _ _).right _ _).comp
          (padSim (sham f pt inv bad) (coOf (sham f pt inv [])) B.cor d A C)))) ((gbox B Q').on Y) :=
  ((padPair_realizes_all _ _ B Q' hd (fun x q => (hQ' x q).2.1) _).trans (sums_ordinary hn hm Z B Q' h hQ hL hQ' hd)).mono
    (le_of_eq' (Rat.add_zero 0))
/-- **Sums of a linear map plus a product among 2f + 1 parties**, on the ordinary dealer and pairwise pads. -/
theorem quadPair_ordinary {cor : Pt → Bool} {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (Q' : GReq Pt L X O → Prop)
    (h : Few f pt inv bad cor) (x0 : X) (hQ' : ∀ x, Q' x → x.gate = false ∧ Quad K x.r.G x.r.fn ∧ Big (2 * f + 1) x.r.W) :
    Realizes 0 (quadEnginePair K (locP (sham f pt inv []) (coM (sham f pt inv []))) cor Q' d (ordinary f pt inv cor u Z))
      ((quadPairAll K cor d _ _).comp ((((simO K f cor u Z.born).left _ _).right _ _).comp ((quadShift K cor _ _).comp
        (quadSim (sham f pt inv bad) (locP (sham f pt inv []) (coM (sham f pt inv []))) cor d A C)))) ((qbox cor x0 Q').on Y) :=
  ((quadPair_realizes_all _ _ _ hd (fun x q => (hQ' x q).2.2.1) _).trans (quad_ordinary hn hm Z Q' h x0 hQ' hd)).mono
    (le_of_eq' (Rat.add_zero 0))
/-- **Conditional sums among 2f + 1 parties**, on the ordinary dealer of values and masks and pairwise pads. -/
theorem gatePair_ordinary [Mod K M] {D : Dist U} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (B : BoxPar Pt X O)
    (Q' : GReq Pt L X O → Prop) (h : Few f pt inv bad B.cor) (hD : D.mass = 1) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B)
    (hV : Bilinear (X := X) V) (hC : Covered V γ Q') (hQ' : ∀ x, Q' x → Big (2 * f + 1) x.r.W) {w : List (X × M)} (hn : w.Nodup)
    (hm : ∀ x, x ∈ w) :
    Realizes 0 (gateEnginePair V γ (sham f pt inv []) (coM (sham f pt inv [])) B Q'
        (ordinary f pt inv B.cor w (Y := covered V Y) (maskBorn Y Z D fun a g x => (x, V.cov a g))))
      (((quadPairAll K B.cor d _ _).right _ _).comp (((((simO K f B.cor w Z.born).left _ _).right _ _).right _ _).comp
        (gateSimAll V γ (sham f pt inv bad) (coM (sham f pt inv [])) B.cor A C))) ((gbox B Q').on Y) :=
  gatePair_of V γ (sham f pt inv bad) (coM (sham f pt inv bad)) B Q' hD hd hQ hL h.hides hV hC
    (shamir_mult (fun i j e _ => h.dif i j e) fun x q => ⟨(hQ' x q).1, 0, fun _ _ => rfl, (hQ' x q).2⟩)
    (ordinary_realizes hn hm (Y := covered V Y) (maskBorn Y Z D fun a g x => (x, V.cov a g)) h _)
end ordinary

section serve
variable {cor : Pt → Bool} {d : Dist O}
/-- Read the listed values. -/
noncomputable def readKeys : List (PKey Pt L X O) → Prog (PKey Pt L X O) (Option O) (Tab Pt L X O)
  | [] => .ret fun _ => none
  | k :: l => .ask k fun a => (readKeys l).map fun V => put V k a
theorem run_readKeys (T : Tab Pt L X O) : ∀ l : List (PKey Pt L X O), (∀ k ∈ l, Seen cor k ∧ (T k).isSome) →
    ∃ V, (∀ k ∈ l, V k = T k) ∧ ∀ G, ((readKeys l).run (readPair cor d) T).E G = G (V, T)
  | [], _ => ⟨_, nofun, fun _ => E_ret ..⟩
  | k :: l, h => by
    obtain ⟨V, a, e⟩ := run_readKeys T l fun j m => h j (List.mem_cons_of_mem _ m)
    have hk := h k List.mem_cons_self
    refine ⟨put V k (T k), fun j m => ?_, fun G => ?_⟩
    · by_cases c : j = k
      · rw [c, put_self]
      · rw [put_ne _ _ c]; exact a j ((List.mem_cons.1 m).resolve_left c)
    · rw [readKeys, E_ask, readPair]
      refine (congrArg (Dist.E · _) (if_pos hk.1)).trans ?_
      rw [E_map, E_draw_some (Option.isSome_iff_ne_none.1 hk.2), E_run_map, e]
/-- The pads of the corrupt members, from the values that they share with honest members. The other values cancel. -/
noncomputable def corPads (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (x : GReq Pt L X O) : Prog (PKey Pt L X O) (Option O) O :=
  (readKeys ((honest cor x.r.W).flatMap fun i => pairs x i (x.r.W.filter cor))).map fun V =>
    neg K (msum K (honest cor x.r.W) fun i => part K V x i (x.r.W.filter cor))
theorem part_split (T : Tab Pt L X O) (x : GReq Pt L X O) (i : Pt) (W : List Pt) :
    part K T x i W = part K T x i (honest cor W) + part K T x i (W.filter cor) := by
  unfold part honest
  rw [← msum_append]
  exact msum_perm ((List.filter_append_perm cor W).symm.trans List.perm_append_comm) _
/-- **Pairwise pads add up to zero.** -/
noncomputable def pairZero (cor : Pt → Bool) {d : Dist O} (hd : d.mass = 1) : Zeros K cor (pairPads (L := L) (X := X) K cor d) where
  I T pd := ∀ x, ∀ e ∈ pd x, e.2 = part K T x e.1 x.r.W ∧ ∀ k ∈ pairs x e.1 x.r.W, (T k).isSome
  rest := corPads K cor
  init c f h := Rat.le_trans (h _ fun _ => nofun) (le_of_eq' (E_pure _ f).symm)
  step T pd i x hI n c f h := by
    refine Rat.le_trans ?_ (le_of_eq' (E_map ..).symm)
    have := E_mono_supp (d := fill d (pairs x i x.r.W) T) (f := fun _ => c) (g := fun T' => f (part K T' x i x.r.W, T')) fun T' s => by
      have F := fill_supp _ s
      have old : ∀ y, ∀ e ∈ pd y, e.2 = part K T' y e.1 y.r.W ∧ ∀ k ∈ pairs y e.1 y.r.W, (T' k).isSome := fun y e m =>
        ⟨(hI y e m).1.trans (part_congr fun k a => (F.1 k ((hI y e m).2 k a)).symm),
          fun k a => by rw [F.1 k ((hI y e m).2 k a)]; exact (hI y e m).2 k a⟩
      refine h _ _ fun y e m => ?_
      by_cases w : y = x
      · subst w; rw [put_self] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨rfl, F.2.1⟩
        · exact old y e m
      · rw [put_ne _ _ w] at m; exact old y e m
    rwa [E_const, fill_mass hd (pairs x i x.r.W) T, Rat.one_mul] at this
  last T pd x hI _ all c f h := by
    have mem : ∀ i ∈ honest cor x.r.W, ∀ k ∈ pairs x i x.r.W, (T k).isSome := fun i m => by
      obtain ⟨e, a, rfl⟩ := List.mem_map.1 (all.mem_iff.2 m); exact (hI x e a).2
    obtain ⟨V, a, e⟩ := run_readKeys (cor := cor) (d := d) T ((honest cor x.r.W).flatMap fun i => pairs x i (x.r.W.filter cor)) fun k m => by
      obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
      obtain ⟨j, hj, m⟩ := mem_pairs.1 m
      have := List.mem_filter.1 hj
      refine ⟨?_, mem i hi k (mem_pairs.2 ⟨j, this.1, m⟩)⟩
      rcases m with rfl | rfl
      · exact .inr this.2
      · exact .inl this.2
    refine Rat.le_trans (h _ T hI ?_) (le_of_eq' ((E_run_map ..).trans (e _)).symm)
    have s : msum K (pd x) (·.2) = msum K (honest cor x.r.W) fun i => part K V x i (x.r.W.filter cor) := by
      rw [msum_congr (g := fun e => part K T x e.1 x.r.W) fun e m => (hI x e m).1, ← msum_map (pd x) (·.1) fun i => part K T x i x.r.W]
      refine (msum_perm all _).trans ?_
      simp only [part_split (cor := cor) T x _ x.r.W]
      rw [msum_add, part_sum (K := K) T x (honest cor x.r.W), Mod.zero_add (K := K)]
      exact msum_congr fun i m => part_congr fun k b => (a k (List.mem_flatMap.2 ⟨i, m, b⟩)).symm
    rw [s]; exact add_neg _
variable {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} (hd : d.mass = 1)
  (hL : Linear K B) {Z : Src Pt Pb X A C} (T : Dl.Born Z.init Z.hon Z.adv) (hc : ∀ i, S.com i = 0)
include hd hL hc
/-- **Plain sums on the ordinary dealer give their values**, with pairwise pads. -/
theorem padPair_serves_dealer (hQ' : SumSets S co Q') (γ : GReq Pt L X O → Nat) {U₀ : Dist (Nat → X)} (hU : U₀.mass = 1) :
    Realizes 0 ((fairSum B Q' γ).on Z) (padAdder K S co B.cor (corPads K B.cor) A C)
      (padEnginePair S co B Q' d (Dl.dealerG S B.cor U₀ T)) :=
  summers_serve (Dl.dealerDeals B.cor B.x0 Z T hc hU) (pairZero B.cor hd) hL hQ'
/-- **Conditional sums on the ordinary dealer give their values** when the claims hold, with pairwise pads. -/
theorem gatePair_serves_dealer [Mod K M] {D : Dist U} {V : Cover K U M D d} {γ : GReq Pt L X O → Nat} (hD : D.mass = 1)
    (hQ : ∀ W, ¬ B.Q W) (hV : Bilinear (X := X) V) (hC : Covered V γ Q') (hM : MultSets S co Q') {U₁ : Dist (Nat → X × M)}
    (hU : U₁.mass = 1) :
    Realizes 0 ((fairSum B Q' γ).on Z) ((lower V γ A C).comp ((quadAdder K B.cor (locP S co) (corPads K B.cor) A C).right _ _))
      (gateEnginePair V γ S co B Q' (Dl.dealerG S B.cor U₁ (Dl.maskBorn Z T D fun w g x => (x, V.cov w g)))) :=
  gates_serve (Dl.dealerDeals B.cor _ (covered V Z) (Dl.maskBorn Z T D fun w g x => (x, V.cov w g)) hc hU) (pairZero B.cor hd)
    hD hQ hL hV hC hM
end serve
end Frm.Sum
