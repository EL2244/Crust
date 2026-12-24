import Frm.GatShamir
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- For each request, the pads that the adversary named and a list of values, one for each honest member so far. -/
abbrev PadSt (Pt L X O : Type) := (GReq Pt L X O → Pt → O) × Msgs Pt L X O
/-- The adversary names the pad of a member for a request. -/
abbrev Naming (Pt L X O : Type) := GReq Pt L X O × Pt × O
/-- A named pad is kept while no honest member has an entry for the request. A later choice is ignored. -/
noncomputable def name (s : PadSt Pt L X O) (q : Naming Pt L X O) : PadSt Pt L X O :=
  if s.2 q.1 = [] then (put s.1 q.1 (put (s.1 q.1) q.2.1 q.2.2), s.2) else s
/-- The sum of the pads of the corrupt members of W. -/
def corSum (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (p : GReq Pt L X O → Pt → O) (x : GReq Pt L X O) : O :=
  msum K (x.r.W.filter cor) (p x)
/-- **Ideal pads over all of W**: for each request the adversary names the pads of the corrupt members (0 by default) before the
first honest pad is drawn, and the pads of the honest members are uniform such that all pads of W add up to zero. -/
noncomputable def padsAll (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) :
    Res (Pt × GReq Pt L X O) O (Naming Pt L X O) Unit where
  σ := PadSt Pt L X O
  init := .pure (fun _ _ => 0, fun _ => [])
  hon s q := match lookup (s.2 q.2) q.1 with
    | some p => .pure (p, s)
    | none => (if Last cor (s.2 q.2) q.2.r.W q.1 then
          Dist.pure (neg K (msum K (s.2 q.2) (·.2)) + neg K (corSum K cor s.1 q.2)) else d).map fun p =>
        (p, (s.1, put s.2 q.2 ((q.1, p) :: s.2 q.2)))
  adv s q := .pure ((), name s q)

/-- The simulator records who has sent, and shifts the message of the last honest member by minus the sum of the named pads. -/
noncomputable def shift (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (s : PadSt Pt L X O) (q : Pt × GReq Pt L X O) :
    Option O → Option O × PadSt Pt L X O
  | none => (none, s)
  | some m => (some (if Last cor (s.2 q.2) q.2.r.W q.1 then m + neg K (corSum K cor s.1 q.2) else m),
      (s.1, put s.2 q.2 ((q.1, m) :: s.2 q.2)))

/-- The same members have entries in the three lists, and both pad lists agree until the last honest pad is drawn. -/
structure Same (cor : Pt → Bool) (mk : Pt → Mark Pt L X O) (pd pd' ms : Msgs Pt L X O) : Prop where
  ok : ∀ i x, (mk i).asked x = true → cor i = false ∧ i ∈ x.r.W
  sent : ∀ i x, i ∈ keys (pd x) → (mk i).sent x = true
  k1 : ∀ x, keys (pd' x) = keys (pd x)
  k2 : ∀ x, keys (ms x) = keys (pd x)
  eq : ∀ x, ∀ i ∈ x.r.W, cor i = false → i ∉ keys (pd x) → pd' x = pd x
noncomputable def paAll (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) :
    Step (PadSt Pt L X O) (Pt × GReq Pt L X O) O := (padsAll K cor d).hon
noncomputable def adAll : Step (PadSt Pt L X O) (Naming Pt L X O) Unit := fun s q => .pure ((), name s q)
section inv
variable {cor : Pt → Bool} {d : Dist O} {mk : Pt → Mark Pt L X O} {pd pd' ms : Msgs Pt L X O}
theorem Same.start : Same cor (fun _ => ({} : Mark Pt L X O)) (fun _ => []) (fun _ => []) (fun _ => []) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Same.ask (h : Same cor mk pd pd' ms) {i x} (o : cor i = false ∧ i ∈ x.r.W) :
    Same cor (put mk i { mk i with asked := put (mk i).asked x true }) pd pd' ms := by
  refine ⟨fun j y m => ?_, fun j y m => ?_, h.k1, h.k2, h.eq⟩
  · by_cases e : j = i
    · subst e; rw [put_self] at m
      by_cases e' : y = x
      · subst e'; exact o
      · simp only [put_ne _ _ e'] at m; exact h.ok j y m
    · rw [put_ne _ _ e] at m; exact h.ok j y m
  · rw [put_keep Mark.sent mk i ?_]
    · exact h.sent j y m
    · rfl
theorem Same.send (h : Same cor mk pd pd' ms) {i x} (a : (mk i).asked x = true) (n : i ∉ keys (pd x)) (p p' m : O)
    (e : ¬ Last cor (pd x) x.r.W i → p' = p) :
    Same cor (put mk i { mk i with sent := put (mk i).sent x true }) (put pd x ((i, p) :: pd x)) (put pd' x ((i, p') :: pd' x))
      (put ms x ((i, m) :: ms x)) := by
  refine ⟨fun j y => ?_, fun j y k => ?_, fun y => ?_, fun y => ?_, fun y j w o k => ?_⟩
  · rw [put_keep Mark.asked mk i ?_]
    · exact h.ok j y
    · rfl
  · by_cases e' : y = x
    · subst e'; rw [put_self] at k
      by_cases e : j = i
      · subst e; simp only [put_self]
      · rw [put_ne _ _ e]; exact h.sent j y ((List.mem_cons.1 k).resolve_left e)
    · rw [put_ne _ _ e'] at k
      by_cases e : j = i
      · subst e; simp only [put_self, put_ne _ _ e']; exact h.sent _ y k
      · rw [put_ne _ _ e]; exact h.sent j y k
  · by_cases e' : y = x
    · subst e'; rw [put_self, put_self]; exact congrArg (i :: ·) (h.k1 y)
    · rw [put_ne _ _ e', put_ne _ _ e']; exact h.k1 y
  · by_cases e' : y = x
    · subst e'; rw [put_self, put_self]; exact congrArg (i :: ·) (h.k2 y)
    · rw [put_ne _ _ e', put_ne _ _ e']; exact h.k2 y
  · by_cases e' : y = x
    · subst e'; rw [put_self] at k
      have k' : j ≠ i ∧ j ∉ keys (pd y) := not_or.1 fun z => k (List.mem_cons.2 z)
      rw [put_self, put_self, h.eq y j w o k'.2, e fun l => k'.2 (l j w o k'.1)]
    · rw [put_ne _ _ e'] at k; rw [put_ne _ _ e', put_ne _ _ e']; exact h.eq y j w o k
theorem Same.name (h : Same cor mk pd pd' ms) (c : GReq Pt L X O → Pt → O) (q : Naming Pt L X O) :
    ∃ c', name (c, pd) q = (c', pd) ∧ name (c, ms) q = (c', ms) := by
  have e : ms q.1 = [] ↔ pd q.1 = [] := by
    have := h.k2 q.1
    simp only [keys] at this
    rw [← List.map_eq_nil_iff (f := (·.1)), this, List.map_eq_nil_iff]
  simp only [Sum.name, e]
  split <;> exact ⟨_, rfl, rfl⟩
theorem paAll_new {c} {i x} (n : i ∉ keys (pd x)) : paAll K cor d (c, pd) (i, x) =
    (if Last cor (pd x) x.r.W i then Dist.pure (neg K (msum K (pd x) (·.2)) + neg K (corSum K cor c x)) else d).map fun p =>
      (p, (c, put pd x ((i, p) :: pd x))) := by
  have : lookup (pd x) i = none := by
    simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
    exact fun e he z => n (List.mem_map.2 ⟨e, he, z⟩)
  simp only [paAll, padsAll, this]
/-- One message v + pad: the shifted message over pads is distributed as the message over padsAll. -/
theorem Same.message (h : Same cor mk pd pd' ms) {c i x} (a : (mk i).asked x = true ∧ (mk i).sent x = false) (v : O)
    (F : O × PadSt Pt L X O → Rat) (F' : O × Msgs Pt L X O → Rat)
    (hF : ∀ p p' t t' u, shift K cor (c, ms) (i, x) (some (v + p')) = (some (v + p), (c, u)) →
      Same cor (put mk i { mk i with sent := put (mk i).sent x true }) t t' u → F (p, (c, t)) ≤ F' (p', t')) :
    (paAll K cor d (c, pd) (i, x)).E F ≤ (pdH K cor d pd' (i, x)).E F' := by
  have n : i ∉ keys (pd x) := fun m => by rw [h.sent i x m] at a; cases a.2
  have e := h.eq x i (h.ok i x a.1).2 (h.ok i x a.1).1 n
  have lst : Last cor (ms x) x.r.W i ↔ Last cor (pd x) x.r.W i := by simp only [Last, h.k2]
  rw [paAll_new n, pdH_new (by rw [e]; exact n), E_map, E_map]
  by_cases l : Last cor (pd x) x.r.W i
  · rw [if_pos l, if_pos (e ▸ l), E_pure, E_pure]
    refine hF _ _ _ _ _ ?_ (h.send a.1 n _ _ (v + neg K (msum K (pd x) (·.2))) fun z => absurd l z)
    simp only [shift, if_pos (lst.2 l), e, Mod.add_assoc (K := K)]
  · rw [if_neg l, if_neg (e ▸ l)]
    refine E_mono _ fun p => hF _ _ _ _ _ ?_ (h.send a.1 n _ _ (v + p) fun _ => rfl)
    simp only [shift, if_neg fun z => l (lst.1 z)]
end inv

abbrev RealSt (Pt L X O τ σ : Type) := (τ × (Pt → Mark Pt L X O)) × (σ × PadSt Pt L X O)
abbrev IdealSt (Pt L X O τ σ : Type) := PadSt Pt L X O × ((τ × (Pt → Mark Pt L X O)) × (σ × Msgs Pt L X O))
/-- Both worlds have the same parties, source and named pads. -/
def Link {τ σ : Type} (cor : Pt → Bool) (s : RealSt Pt L X O τ σ) (s' : IdealSt Pt L X O τ σ) : Prop :=
  s'.2.1 = s.1 ∧ s'.2.2.1 = s.2.1 ∧ s'.1.1 = s.2.2.1 ∧ Same cor s.1.2 s.2.2.2 s'.2.2.2 s'.1.2
theorem link_init {τ σ : Type} {cor : Pt → Bool} (ini : Dist σ) (t : τ) (f : RealSt Pt L X O τ σ → Rat) (f' : IdealSt Pt L X O τ σ → Rat)
    (hf : ∀ s s', Link cor s s' → f s ≤ f' s') :
    ((ini.bind fun s => (Dist.pure ((fun _ _ => 0, fun _ => []) : PadSt Pt L X O)).map fun u => (s, u)).map
      fun s => ((t, fun _ => {}), s)).E f ≤
    (((ini.bind fun s => (Dist.pure ((fun _ => []) : Msgs Pt L X O)).map fun u => (s, u)).map
      fun s => ((t, fun _ => {}), s)).map fun s => (((fun _ _ => 0, fun _ => []) : PadSt Pt L X O), s)).E f' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun s => hf _ _ ⟨rfl, rfl, rfl, Same.start⟩

section quad
/-- The MPC layer for pieces, on a source of shares Y and pads over all of W. -/
noncomputable def quadEngineAll (K : Type) [CommRing K] [Mod K X] [Mod K O] (loc : Loc Pt R L X O) (cor : Pt → Bool)
    (Q' : GReq Pt L X O → Prop) (d : Dist O) (Y : Src Pt Pb (R → X) A C) :=
  (quads (K := K) loc cor Q').on (Y.par (padsAll K cor d))
noncomputable def quadShiftStep (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (A C : Type) (s : PadSt Pt L X O) :
    (Pt × GReq Pt L X O) ⊕ (A ⊕ Naming Pt L X O) →
      Prog ((Pt × GReq Pt L X O) ⊕ (A ⊕ Empty)) (Option O ⊕ (C ⊕ Empty)) ((Option O ⊕ (C ⊕ Unit)) × PadSt Pt L X O)
  | .inl q => (inL (call q)).map fun m => (.inl (shift K cor s q m).1, (shift K cor s q m).2)
  | .inr (.inl a) => (inR (inL (call a))).map fun c => (.inr (.inl c), s)
  | .inr (.inr q) => .ret (.inr (.inr ()), name s q)
/-- The simulator keeps the named pads, shifts the last honest message, and passes all other calls on. -/
noncomputable def quadShift (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (A C : Type) :
    Simu ((Pt × GReq Pt L X O) ⊕ (A ⊕ Naming Pt L X O)) (Option O ⊕ (C ⊕ Unit))
      ((Pt × GReq Pt L X O) ⊕ (A ⊕ Empty)) (Option O ⊕ (C ⊕ Empty)) :=
  ⟨PadSt Pt L X O, (fun _ _ => 0, fun _ => []), quadShiftStep K cor A C⟩
variable {σ : Type} {loc : Loc Pt R L X O} {cor : Pt → Bool} {Q' : GReq Pt L X O → Prop} {d : Dist O}
  (st : SS σ Pt Pb (R → X)) (ad : Step σ A C)
theorem quadAll_hon (s : RealSt Pt L X O (Pt → Cache Pb (R → X)) σ) (s' : IdealSt Pt L X O (Pt → Cache Pb (R → X)) σ) (q)
    (h : Link cor s s') (f : _ → Rat) (f' : _ × IdealSt Pt L X O _ σ → Rat) (hf : ∀ a t t', Link cor t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (quadH cor Q') (both st (paAll K cor d)) s q).E f ≤
      ((wrap (quadH cor Q') (both st (pdH K cor d)) s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨sh, mk⟩, y, c, pd⟩ := s
  obtain ⟨⟨_, ms⟩, _, _, pd'⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩ := h
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [wrap, quadH, E_map, E_run_map, E_bothL]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, quadH, E_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, ?_⟩
      show Same cor (if _ then _ else _) _ _ _
      split
      · exact h.ask ⟨ok.1, ok.2.1⟩
      · exact h
    · simp only [E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
theorem quadAll_adv (s : RealSt Pt L X O (Pt → Cache Pb (R → X)) σ) (s' : IdealSt Pt L X O (Pt → Cache Pb (R → X)) σ) (q)
    (h : Link cor s s') (f : _ → Rat) (f' : _ × IdealSt Pt L X O _ σ → Rat) (hf : ∀ a t t', Link cor t t' → f (a, t) ≤ f' (a, t')) :
    (onAdv (quadN (K := K) loc) (both st (paAll K cor d)) (both ad adAll) s q).E f ≤
      (wrap (quadShiftStep K cor A C) (onAdv (quadN (K := K) loc) (both st (pdH K cor d)) (both ad pdA)) s' q).E f' := by
  obtain ⟨⟨sh, mk⟩, y, c, pd⟩ := s
  obtain ⟨⟨_, ms⟩, _, _, pd'⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩ := h
  rw [E_wrap]
  rcases q with ⟨i, x⟩ | a | q
  · simp only [quadShiftStep, E_run_map, inL, call, E_ask]
    simp only [onAdv, wrap, quadN, E_map, E_ret]
    split
    · rename_i a
      simp only [E_run_map, E_bothR, E_call]
      refine h.message a (loc x i ((sh i).val fun _ => 0)) _ _ fun p p' t t' u e k => ?_
      simp only [e]; exact hf _ _ _ ⟨rfl, rfl, rfl, k⟩
    · simp only [E_ret, shift]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [quadShiftStep, E_run_map, E_onAdvR, E_bothL, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · obtain ⟨c', e, e'⟩ := h.name c q
    simp only [quadShiftStep, E_ret, onAdv, both, adAll, E_map, E_pure, e, e']
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
/-- **Pieces under pads over all of W realize pieces under pads over the honest members**, on any source of shares. -/
theorem quadAll_realizes_quad (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (d : Dist O)
    (Y : Src Pt Pb (R → X) A C) :
    Realizes 0 (quadEngineAll K loc cor Q' d Y) (quadShift K cor A C) (quadEngine K loc cor Q' d Y) :=
  Le.of_sim (Link (σ := Y.σ) cor) (fun f f' hf _ => link_init Y.init _ f f' hf)
    (fun s s' q h f f' hf _ => quadAll_hon Y.hon s s' q h f f' hf) fun s s' q h f f' hf _ => by
      have e1 : (quadEngineAll K loc cor Q' d Y).adv = onAdv (quadN (K := K) loc) (both Y.hon (paAll K cor d)) (both Y.adv adAll) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      have e2 : (quadEngine K loc cor Q' d Y).adv = onAdv (quadN (K := K) loc) (both Y.hon (pdH K cor d)) (both Y.adv pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      show ((quadEngineAll K loc cor Q' d Y).adv s q).E f ≤ (wrap (quadShiftStep K cor A C) (quadEngine K loc cor Q' d Y).adv s' q).E f'
      rw [e1, e2]
      exact quadAll_adv Y.hon Y.adv s s' q h f f' hf
end quad

section sum
/-- The MPC layer for weighted shares, on a source of shares Y, tags and pads over all of W. -/
noncomputable def padEngineAll (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (d : Dist O) (Y : Src Pt Pb (R → X) A C) :=
  (summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par (padsAll K B.cor d))
noncomputable def padShiftStep (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (N D A C : Type) (s : PadSt Pt L X O) :
    (N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Naming Pt L X O) → Prog ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Empty))
      ((D ⊕ Option O) ⊕ (C ⊕ Empty)) (((D ⊕ Option O) ⊕ (C ⊕ Unit)) × PadSt Pt L X O)
  | .inl (.inl n) => (inL (inL (call n))).map fun b => (.inl (.inl b), s)
  | .inl (.inr q) => (inL (inR (call q))).map fun m => (.inl (.inr (shift K cor s q m).1), (shift K cor s q m).2)
  | .inr (.inl a) => (inR (inL (call a))).map fun c => (.inr (.inl c), s)
  | .inr (.inr q) => .ret (.inr (.inr ()), name s q)
/-- The simulator keeps the named pads, shifts the last honest message, and passes all other calls on. -/
noncomputable def padShift (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (N D A C : Type) :
    Simu ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Naming Pt L X O)) ((D ⊕ Option O) ⊕ (C ⊕ Unit))
      ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Empty)) ((D ⊕ Option O) ⊕ (C ⊕ Empty)) :=
  ⟨PadSt Pt L X O, (fun _ _ => 0, fun _ => []), padShiftStep K cor N D A C⟩
variable {σ : Type} {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} {d : Dist O}
  (st : Step σ (LH Pt R L X O) (LB Pb R X)) (ad : Step σ A C)
theorem padAll_hon (s : RealSt Pt L X O (Pt → St Pt R Pb L X O) σ) (s' : IdealSt Pt L X O (Pt → St Pt R Pb L X O) σ) (q)
    (h : Link B.cor s s') (f : _ → Rat) (f' : _ × IdealSt Pt L X O _ σ → Rat)
    (hf : ∀ a t t', Link B.cor t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (sumH S B Q') (both st (paAll K B.cor d)) s q).E f ≤
      ((wrap (sumH S B Q') (both st (pdH K B.cor d)) s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨sh, mk⟩, y, c, pd⟩ := s
  obtain ⟨⟨_, ms⟩, _, _, pd'⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩ := h
  rcases q with q | ⟨i, x⟩
  · simp only [wrap, sumH, E_map, E_run_map, E_bothL]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, sumH, E_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, ?_⟩
      show Same B.cor (if _ then _ else _) _ _ _
      split
      · exact h.ask ⟨ok.1, ok.2.1⟩
      · exact h
    · simp only [E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
theorem padAll_adv (s : RealSt Pt L X O (Pt → St Pt R Pb L X O) σ) (s' : IdealSt Pt L X O (Pt → St Pt R Pb L X O) σ) (q)
    (h : Link B.cor s s') (f : _ → Rat) (f' : _ × IdealSt Pt L X O _ σ → Rat)
    (hf : ∀ a t t', Link B.cor t t' → f (a, t) ≤ f' (a, t')) :
    (onAdv (sumN S co B) (both st (paAll K B.cor d)) (both ad adAll) s q).E f ≤
      (wrap (padShiftStep K B.cor _ _ A C) (onAdv (sumN S co B) (both st (pdH K B.cor d)) (both ad pdA)) s' q).E f' := by
  obtain ⟨⟨sh, mk⟩, y, c, pd⟩ := s
  obtain ⟨⟨_, ms⟩, _, _, pd'⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩ := h
  rw [E_wrap]
  rcases q with (n | ⟨i, x⟩) | a | q
  · simp only [padShiftStep, E_run_map, inL, call, E_ask]
    simp only [onAdv, wrap, sumN, E_map, E_run_map, E_bothL]
    simp only [inL, E_ret]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [padShiftStep, E_run_map, inL, inR, call, E_ask]
    simp only [onAdv, wrap, sumN, E_map, E_ret]
    split
    · rename_i a
      simp only [E_run_map, E_bothR, E_call]
      simp only [inL, inR, E_ret]
      refine h.message a (piece S co x.r.W i (S.ent i x.r ((sh i).sh.val fun _ => 0))) _ _ fun p p' t t' u e k => ?_
      simp only [e]; exact hf _ _ _ ⟨rfl, rfl, rfl, k⟩
    · simp only [inL, inR, E_ret, shift]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [padShiftStep, E_run_map, E_onAdvR, E_bothL, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · obtain ⟨c', e, e'⟩ := h.name c q
    simp only [padShiftStep, E_ret, onAdv, both, adAll, E_map, E_pure, e, e']
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
theorem summers_all (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (d : Dist O)
    (U : Res (LH Pt R L X O) (LB Pb R X) A C) :
    Realizes 0 ((summers S co B Q').on (U.par (padsAll K B.cor d))) (padShift K B.cor _ _ A C)
      ((summers S co B Q').on (U.par (pads K B.cor d))) :=
  Le.of_sim (Link (σ := U.σ) B.cor) (fun f f' hf _ => link_init U.init _ f f' hf)
    (fun s s' q h f f' hf _ => padAll_hon U.hon s s' q h f f' hf) fun s s' q h f f' hf _ => by
      have e1 : ((summers S co B Q').on (U.par (padsAll K B.cor d))).adv =
          onAdv (sumN S co B) (both U.hon (paAll K B.cor d)) (both U.adv adAll) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      have e2 : ((summers S co B Q').on (U.par (pads K B.cor d))).adv =
          onAdv (sumN S co B) (both U.hon (pdH K B.cor d)) (both U.adv pdA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv]; rfl
      show (((summers S co B Q').on (U.par (padsAll K B.cor d))).adv s q).E f ≤
        (wrap (padShiftStep K B.cor _ _ A C) ((summers S co B Q').on (U.par (pads K B.cor d))).adv s' q).E f'
      rw [e1, e2]
      exact padAll_adv U.hon U.adv s s' q h f f' hf
/-- **Weighted shares under pads over all of W realize weighted shares under pads over the honest members**, on any source of
shares. -/
theorem padAll_realizes_pad (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (d : Dist O) (Y : Src Pt Pb (R → X) A C) :
    Realizes 0 (padEngineAll S co B Q' d Y) (padShift K B.cor _ _ _ _) (padEngine S co B Q' d Y) :=
  summers_all S co B Q' d _
end sum

/-- **Weighted shares under pads over all of W realize sums**, beside verified openings, on any source. -/
theorem padsAll_realizes (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (d : Dist O)
    (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (hQ' : SumSets S co Q') (hd : Flat K d) (Z : Src Pt Pb X A C) :
    Realizes 0 (padEngineAll S co B Q' d ((deal S B.cor B.x0).on Z)) ((padShift K B.cor _ _ _ _).comp (padSim S co B.cor d A C))
      ((gbox B Q').on Z) :=
  ((padAll_realizes_pad S co B Q' d _).trans (pads_realizes S co B Q' d hS hQ hL hQ' hd Z)).mono (le_of_eq' (Rat.add_zero 0))
/-- **Local pieces under pads over all of W realize sums** of any maps that split into such pieces. -/
theorem quadAll_realizes (S : Par Pt R K) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (d : Dist O) (x0 : X)
    (hS : S.Hides cor) (hA : Adds S loc Q') (hd : Flat K d) (Z : Src Pt Pb X A C) :
    Realizes 0 (quadEngineAll K loc cor Q' d ((deal S cor x0).on Z)) ((quadShift K cor _ _).comp (quadSim S loc cor d A C))
      ((qbox cor x0 Q').on Z) :=
  ((quadAll_realizes_quad loc cor Q' d _).trans (quad_realizes S loc cor Q' d x0 hS hA hd Z)).mono (le_of_eq' (Rat.add_zero 0))

section gate
variable {M U A' C' : Type} [Mod K M] {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)
/-- The parties with masks, over pieces under pads over all of W, on a source Y of shares of values and masks. -/
noncomputable def gateEngineAll (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (Y : Src Pt Pb (R → X × M) A' C') := (gater V γ B Q').on (quadEngineAll K (locP S co) B.cor (Below V γ B Q') d Y)
/-- The simulator for conditional sums: the shift, then the simulators for pieces and for masks. -/
noncomputable def gateSimAll (S : Par Pt R K) (co : List Pt → Pt × R → K) (cor : Pt → Bool) (A C : Type) :=
  ((quadShift K cor _ _).right _ _).comp (((quadSim S (locP S co) cor d A C).right _ _).comp (covSim V γ cor A C))
/-- **An MPC layer for conditional sums** with pads over all of W. -/
theorem gateAll_realizes (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := X) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') (Z : Src Pt Pb X A C) :
    Realizes 0 (gateEngineAll V γ S co B Q' ((deal S B.cor (B.x0, V.m0)).on (covered V Z))) (gateSimAll V γ S co B.cor A C)
      ((gbox B Q').on Z) :=
  (((quadAll_realizes_quad _ _ _ d _).under _).trans (gate_realizes V γ S co B Q' hD hd hQ hL hS hV hC hM Z)).mono
    (le_of_eq' (Rat.add_zero 0))
/-- **Conditional sums on Shamir shares** with pads over all of W: at most deg c corrupt members in committee c, sets of
2 deg + 1, one message for each request. -/
theorem shamir_gateAll {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt} (Wof : Nat → List Pt)
    (B : BoxPar Pt X O) (hi : ∀ i, inv i * pt i = 1) (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
    (few : ∀ c, (bad c).length ≤ deg c) (hc : ∀ j, B.cor j = true → j ∈ bad (com j)) (hD : D.mass = 1) (hd : Flat K d)
    (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hV : Bilinear (X := X) V) (Z : Src Pt Pb X A C) :
    Realizes 0 (gateEngineAll V γ (shamir com deg pt inv bad) (coM (shamir com deg pt inv bad)) B (GateSets V γ com deg Wof)
        ((deal (shamir com deg pt inv bad) B.cor (B.x0, V.m0)).on (covered V Z)))
      (gateSimAll V γ (shamir com deg pt inv bad) (coM (shamir com deg pt inv bad)) B.cor A C)
      ((gbox B (GateSets V γ com deg Wof)).on Z) :=
  (((quadAll_realizes_quad _ _ _ d _).under _).trans (shamir_gate V γ Wof B hi hu few hc hD hd hQ hL hV Z)).mono
    (le_of_eq' (Rat.add_zero 0))
end gate
end Frm.Sum

namespace Frm.Mac.Vs
open Skel Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Realizes)
variable {Pt Rw K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat}
/-- The MPC layer below: dealt shares of values and MAC values, and pieces under pads over all of W. -/
noncomputable def belowAll (S : Par Pt Rw K) (co : List Pt → Pt × Rw → K) (B : BoxPar Pt X O) (d : Dist (Au Pt lam O))
    (Z : Src Pt Pb X A C) (α : Al Pt K) (β : Be Pt X lam) :=
  padEngineAll (L := Req Pt L X O) S co (lowB K lam B) (lowQ B) d ((deal S B.cor (lowB K lam B).x0).on (macSrc α β Z))
/-- **Shares, pads over all of W, tags and one MAC key for each receiver realize verified sums**, with all but one member of a
set corrupt. -/
theorem vsumAll_realizes (B : BoxPar Pt X O) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)}
    {ε : Rat} (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat) (a0 : Al Pt K)
    (Z : Src Pt Pb X A C) (S : Par Pt Rw K) (co : List Pt → Pt × Rw → K) (hS : S.Hides B.cor)
    (hQ : SumSets S co (lowQ (L := L) (lam := lam) B)) {d : Dist (Au Pt lam O)} (hd : Flat K d) :
    Realizes (0 + n * ε) (engine (L := L) B n a0 Ω D (belowAll S co B d Z))
      (((((padShift K B.cor _ _ _ _).comp (padSim S co B.cor d A C)).left _ _).right _ _).comp (sim B.cor n a0 D A C))
      ((Ad.vbox B).on Z) :=
  vsum_of B hL hN hG hε hD n a0 Z Rat.le_refl fun α β =>
    padsAll_realizes S co (lowB K lam B) (lowQ B) d hS (fun _ x => x.elim) (fun _ _ x => x) hQ hd (macSrc α β Z)
end Frm.Mac.Vs
