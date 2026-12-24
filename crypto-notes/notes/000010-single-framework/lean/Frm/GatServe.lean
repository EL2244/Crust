import Frm.GatServeBase
import Frm.SumProd
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Arr
variable {Pt R K Pb L X O A C A₂ C₂ : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev FS (Pt Pb L X O σ : Type) := ((BSt Pt Pb L X O × GL Pt L X O) × List (GReq Pt L X O)) × σ
noncomputable def fsH (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (s : (BSt Pt Pb L X O × GL Pt L X O) × List (GReq Pt L X O))
    (q : GH Pt L X O) : SP Pt Pb X (BB Pb O × ((BSt Pt Pb L X O × GL Pt L X O) × List (GReq Pt L X O))) :=
  (gxH B Q' s.1 q).map fun r => (r.1, (r.2, s.2))
noncomputable def fsN (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (γ : GReq Pt L X O → Nat) :
    (BSt Pt Pb L X O × GL Pt L X O) × List (GReq Pt L X O) → GReq Pt L X O →
      SP Pt Pb X (O × ((BSt Pt Pb L X O × GL Pt L X O) × List (GReq Pt L X O))) := (fairSum B Q' γ).net
theorem fsN_eq (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (γ) (b : BSt Pt Pb L X O) (gl done x) : fsN B Q' γ ((b, gl), done) x =
    if x ∉ done ∧ AllAsked B.cor gl x ∧ (x.gate = true → Holds x.chk (b.c.val B.x0)) ∧ Sole γ gl x then
      .ret (x.r.fn (b.c.val B.x0), ((b, gl), x :: done)) else Prog.fail := rfl
theorem fair_adv (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (γ) (Z : Src Pt Pb X A C) :
    ((fairSum B Q' γ).on Z).adv = onAdv (fsN B Q' γ) Z.hon Z.adv := on_adv _ _

variable {S : Par Pt R K} {B : BoxPar Pt X O} {Q' Q'' : GReq Pt L X O → Prop} {γ : GReq Pt L X O → Nat} {Z : Src Pt Pb X A C}
  {Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)} (D : Deals S B.cor B.x0 Z Y)
  {P : Res (Pt × GReq Pt L X O) O A₂ C₂} (Zs : Zeros K B.cor P)
def Serve (Q' : GReq Pt L X O → Prop) (s : FS Pt Pb L X O Z.σ) (sh : Pt → Cache Pb (R → X)) (m : Pt → Mark Pt L X O) (y : Y.σ)
    (p : P.σ) : Prop := ∃ v sv pd, D.J ((s.1.1.1.c, v), s.2) y ∧ Lss.Core S B.x0 sh s.1.1.1.c v sv ∧ s.1.1.1.allowed = [] ∧ Zs.I p pd ∧
      Pending B.cor Q' sh m pd s.1.1.2 s.1.2
theorem serve_init (f : FS Pt Pb L X O Z.σ → Rat) (f' : Y.σ → P.σ → Rat) (h0 : ∀ y p, 0 ≤ f' y p)
    (hf : ∀ s y p, Serve D Zs Q' s (fun _ _ => none) (fun _ => {}) y p → f s ≤ f' y p) :
    (Z.init.map fun s => (((⟨fun _ => none, [], []⟩, []), []), s)).E f ≤ Y.init.E fun y => P.init.E (f' y) := by
  rw [E_map]
  exact D.init _ _ (fun v s y j => Zs.init _ _ fun p hI => hf _ _ _
    ⟨v, v, _, j, ⟨fun _ => rfl, fun _ h => h, nofun⟩, rfl, hI, nofun, fun x _ => ⟨rfl, fun _ => rfl⟩⟩) fun y => E_nonneg _ (h0 y)
theorem serve_pass {s sh m y p} (h : Serve D Zs Q' s sh m y p) (a : A) (f : (O ⊕ C) × FS Pt Pb L X O Z.σ → Rat) (f')
    (hf : ∀ c t y, Serve D Zs Q' t sh m y p → f (.inr c, t) ≤ f' (c, y)) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (fsN B Q'' γ) Z.hon Z.adv s (.inr a)).E f ≤ ((inR (call a)).run Y.adv y).E f' := by
  obtain ⟨v, sv, pd, j, hc, h⟩ := h
  simp only [onAdv, E_map, call, inR, E_ask]
  refine D.adv _ v _ y a j _ _ (fun b v' s' y' e j' => ?_) fun r => E_nonneg _ h0
  simp only [E_ret]
  exact hf _ _ _ ⟨v', v', pd, j', core_vis hc e (fun _ => rfl) fun _ x => x, h⟩

section quad
variable (K) in
/-- The coordinator for pieces under pads. -/
noncomputable def quadAdder (cor : Pt → Bool) (loc : Loc Pt R L X O) (rest : GReq Pt L X O → Prog A₂ C₂ O) (A C : Type) :
    Simu (GReq Pt L X O ⊕ A) (O ⊕ C) ((Pt × GReq Pt L X O) ⊕ (((Nat × Pt) ⊕ A) ⊕ A₂)) (Option O ⊕ ((Option (R → X) ⊕ C) ⊕ C₂)) :=
  adder K cor loc .inl (fun | .inl o => o | _ => none) (fun q => .inr (.inl (.inl q))) (fun | .inr (.inl (.inl o)) => o | _ => none)
    (fun x => inR (inR (rest x))) fun a => inR (inL (inR (call a)))
variable {loc : Loc Pt R L X O}
abbrev RQ (Pt R Pb L X O σ τ : Type) := Unit × (QSt Pt R Pb L X O × (σ × τ))
theorem serveQ_hon (hQ : ∀ W, ¬ B.Q W) (hq : ∀ x, Q'' x ↔ Q' x ∧ x.Ok B) (s : FS Pt Pb L X O Z.σ) (t : RQ Pt R Pb L X O Y.σ P.σ) (q)
    (h : Serve D Zs Q'' s t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2) (f : _ × FS Pt Pb L X O Z.σ → Rat) (f' : _ × RQ Pt R Pb L X O Y.σ P.σ → Rat)
    (hf : ∀ a s (t : RQ Pt R Pb L X O Y.σ P.σ), Serve D Zs Q'' s t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 → f (a, s) ≤ f' (a, t)) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (fsH B Q') Z.hon s q).E f ≤ ((wrap (quadH B.cor Q'') (both Y.hon P.hon) t.2 q).map fun r => (r.1, (t.1, r.2))).E f' := by
  obtain ⟨⟨⟨b, gl⟩, done⟩, z⟩ := s
  obtain ⟨u, ⟨sh, m⟩, y, p⟩ := t
  have h' := h
  obtain ⟨v, sv, pd, j, hc, ha, hI, hp⟩ := h
  dsimp only at j hc ha hI hp
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [wrap, fsH, quadH, gxH_l, bxH_info, E_map, E_run_map, E_bothL]
    exact D.read j hc i g _ _ (fun o a c' v' s' y' j' hc' _ e => hf _ _ _ ⟨v', sv, pd, j', hc', ha, hI, hp.grow e⟩) fun _ => h0 _
  · simp only [wrap, fsH, quadH, gxH_l, bxH_opn, hQ, false_and, and_false, if_false, E_map, E_run_map, E_ret]; exact hf _ _ _ h'
  · simp only [wrap, fsH, quadH, gxH_l, bxH_get, ha, List.not_mem_nil, if_false, E_map, E_run_map, E_ret]; exact hf _ _ _ h'
  · simp only [wrap, fsH, quadH, gxH_r, E_map, E_run_map, ← hq]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine D.readAll j hc i x.r.G _ _ (fun o a c' v' s' y' j' hc' _ e k => ?_) fun _ => h0 _
      cases o with
      | false => exact hf _ _ _ ⟨v', sv, pd, j', hc', ha, hI, hp.grow e⟩
      | true => exact hf _ _ _ ⟨v', sv, pd, j', hc', ha, hI, (hp.grow e).ask ⟨ok.1, ok.2.1, ok.2.2, by rw [put_self]; exact k rfl⟩⟩
    · simp only [E_ret]; exact hf _ _ _ h'
theorem serveQ_adv (hA : Adds S loc Q'') (s : FS Pt Pb L X O Z.σ) (t : RQ Pt R Pb L X O Y.σ P.σ) (q)
    (h : Serve D Zs Q'' s t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2) (f : _ × FS Pt Pb L X O Z.σ → Rat) (f' : _ × RQ Pt R Pb L X O Y.σ P.σ → Rat)
    (hf : ∀ a s (t : RQ Pt R Pb L X O Y.σ P.σ), Serve D Zs Q'' s t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 → f (a, s) ≤ f' (a, t)) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (fsN B Q' γ) Z.hon Z.adv s q).E f ≤ (wrap (quadAdder K B.cor loc Zs.rest A C).step
      (onAdv (quadN (K := K) loc) (both Y.hon P.hon) (both Y.adv P.adv)) t q).E f' := by
  obtain ⟨⟨⟩, ⟨sh, m⟩, y, p⟩ := t
  cases q with
  | inr a =>
    refine Rat.le_trans ?_ (le_of_eq' (adder_r _ _ _ _).symm)
    simp only [E_onAdvR, E_bothL]
    exact serve_pass D Zs h a _ _ (fun c t y' k => hf _ _ ((), (sh, m), y', p) k) fun _ => h0 _
  | inl x =>
    obtain ⟨⟨⟨b, gl⟩, done⟩, z⟩ := s
    obtain ⟨v, sv, pd, j, hc, ha, hI, hp⟩ := h
    dsimp only at j hc ha hI hp
    refine Rat.le_trans ?_ (le_of_eq' (adder_l _ _ _).symm)
    rw [onAdv, E_map, E_wrap, fsN_eq]
    split
    · rename_i ok
      obtain ⟨q, new, ⟨i, hi⟩, all⟩ := hp.ready ok.1 ok.2.1
      rw [E_ret]
      refine le_addUp Zs (fun m p => (((sh, m), (y, p)) : QSt Pt R Pb L X O × (Y.σ × P.σ))) hA hc q
        (fun m p i a1 a2 => ⟨fun o => .inl (some o), fun _ => rfl, fun G => ?_⟩)
        (fun m p g i a1 a2 a3 => ⟨.inr (.inl (.inl (some _))), rfl, fun G => ?_⟩) (fun m p G => ?_) hI new hi all _ _
        fun m' p' pd' hI' fr => hf _ _ ((), (sh, m'), y, p') ⟨v, sv, pd', j, hc, ha, hI', hp.add fr⟩
      · simp only [onAdv, wrap, quadN, a1, a2, and_self, if_true, E_map, E_run_map, E_bothR, E_call]
      · simp only [onAdv, both, E_map, D.peek _ v z y g i j a1 a2 a3]
      · simp only [E_onAdvR, E_bothR]
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
include D in
/-- **Pieces under pads serve sums**: with corrupt members that follow the protocol, the coordinator obtains the value of each sum
that all honest members have asked for. -/
theorem quads_serve (hQ : ∀ W, ¬ B.Q W) (hq : ∀ x, Q'' x ↔ Q' x ∧ x.Ok B) (hA : Adds S loc Q'') :
    Realizes 0 ((fairSum B Q' γ).on Z) (quadAdder K B.cor loc Zs.rest A C) ((quads (K := K) loc B.cor Q'').on (Y.par P)) :=
  Le.of_sim (fun s (t : RQ Pt R Pb L X O Y.σ P.σ) => Serve D Zs Q'' s t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
    (fun f f' hf h0 => Rat.le_trans (serve_init D Zs f (fun y p => f' ((), (fun _ _ => none, fun _ => {}), y, p)) (fun _ _ => h0 _)
      fun _ _ _ k => hf _ _ k) (le_of_eq' ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
        (E_congr _ fun _ => E_map _ _ _)))).symm))
    (fun s t q h f f' hf h0 => by
      have := serveQ_hon D Zs hQ hq s t q h f f' hf h0
      rwa [← par_hon] at this)
    fun s t q h f f' hf h0 => by
      have := serveQ_adv (γ := γ) (Q' := Q') D Zs hA s t q h f f' hf h0
      rw [← par_hon, ← par_adv, ← fair_adv] at this
      exact Rat.le_trans this (le_of_eq' (congrArg (fun st => (wrap _ st t q).E f') (on_adv (quads (K := K) loc B.cor Q'') (Y.par P)).symm))
end quad

section pad
variable (K) in
/-- The coordinator for weighted shares under pads. -/
noncomputable def padAdder (S : Par Pt R K) (co : List Pt → Pt × R → K) (cor : Pt → Bool) (rest : GReq Pt L X O → Prog A₂ C₂ O)
    (A C : Type) : Simu (GReq Pt L X O ⊕ A) (O ⊕ C) ((Dlv Pt R L X O ⊕ (Pt × GReq Pt L X O)) ⊕ ((((Nat × Pt) ⊕ A) ⊕ Unit) ⊕ A₂))
      ((Bool ⊕ Option O) ⊕ (((Option (R → X) ⊕ C) ⊕ List (Pt × Msg Pt R L X O)) ⊕ C₂)) :=
  adder K cor (locP S co) (fun q => .inl (.inr q)) (fun | .inl (.inr o) => o | _ => none) (fun q => .inr (.inl (.inl (.inl q))))
    (fun | .inr (.inl (.inl (.inl o))) => o | _ => none) (fun x => inR (inR (rest x))) fun a => inR (inL (inL (inR (call a))))
variable {co : List Pt → Pt × R → K}
theorem adds_lin (hL : Linear K B) (hQ' : SumSets S co Q') : Adds S (locP S co) fun x => Q' x ∧ x.Ok B := fun x q => by
  obtain ⟨g0, nd, c, hc, rc⟩ := hQ' x q.1
  have lin := hL _ _ q.2.1
  refine ⟨g0, nd, ⟨c, hc⟩, fun j u v e => msum_congr fun k _ => ?_, fun val ρ => ?_⟩
  · dsimp only; rw [lin.reads (fun g => u g k) (fun g => v g k) fun a ha => by rw [e a ha]]
  · rw [← rc.row (x.r.fn val) fun j => x.r.fn fun g => ρ g j + Mod.smul (S.κ c j) (val g), allRows, msum_flat]
    refine msum_congr fun j m => ?_
    rw [msum_map]
    exact msum_congr fun k hk => by simp only [Par.share, hk, if_true, hc j m, row_ell, lin_row lin]
abbrev RP (Pt R Pb L X O σ τ : Type) := Unit × (PSt2 Pt R Pb L X O × ((σ × List (Pt × Msg Pt R L X O)) × τ))
def ServeP (Q' : GReq Pt L X O → Prop) (s : FS Pt Pb L X O Z.σ) (t : RP Pt R Pb L X O Y.σ P.σ) : Prop :=
  (∀ i, (t.2.1.1 i).got = []) ∧ Serve D Zs (fun x => Q' x ∧ x.Ok B) s (fun i => (t.2.1.1 i).sh) t.2.1.2 t.2.2.1.1 t.2.2.2
theorem got_put {ps : Pt → St Pt R Pb L X O} (h : ∀ i, (ps i).got = []) {i t} (e : t.got = []) (j) : (put ps i t j).got = [] :=
  (put_keep St.got ps i (e.trans (h i).symm) j).trans (h j)
theorem serveP_hon (s : FS Pt Pb L X O Z.σ) (t : RP Pt R Pb L X O Y.σ P.σ) (q) (h : ServeP D Zs Q' s t)
    (f : _ × FS Pt Pb L X O Z.σ → Rat) (f' : _ × RP Pt R Pb L X O Y.σ P.σ → Rat)
    (hf : ∀ a s t, ServeP D Zs Q' s t → f (a, s) ≤ f' (a, t)) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (fsH B Q') Z.hon s q).E f ≤
      ((wrap (sumH S B Q') (both (both Y.hon (tgH B.cor)) P.hon) t.2 q).map fun r => (r.1, (t.1, r.2))).E f' := by
  obtain ⟨⟨⟨b, gl⟩, done⟩, z⟩ := s
  obtain ⟨u, ⟨ps, m⟩, ⟨y, T⟩, p⟩ := t
  have h' := h
  obtain ⟨hg, v, sv, pd, j, hc, ha, hI, hp⟩ := h
  dsimp only at hg j hc ha hI hp
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · simp only [wrap, fsH, sumH, paH, onCall, who, gxH_l, bxH_info, E_map, E_run_map, E_bothL]
    exact D.read j hc i g _ _ (fun o a c' v' s' y' j' hc' _ e => hf _ _ _ ⟨got_put hg (hg i), v', sv, pd, j',
      by dsimp only; rw [put_map St.sh]; exact hc', ha, hI, by dsimp only; rw [put_map St.sh]; exact hp.grow e⟩) fun _ => h0 _
  · simp only [wrap, fsH, sumH, paH, onCall, who, gxH_l, bxH_opn, E_map, E_run_map, E_bothL]
    split
    · simp only [E_run_bind, E_run_map, E_bothL]
      refine D.readAll j hc i r.G _ _ (fun o a c' v' s' y' j' hc' _ e k => ?_) fun _ => E_nonneg _ fun _ => h0 _
      cases o <;> simp only [Bool.false_eq_true, if_false, if_true, E_run_map, E_bothR, E_call, tgH_send, E_pure, E_ret] <;>
        exact hf _ _ _ ⟨got_put hg (hg i), v', sv, pd, j', by dsimp only; rw [put_map St.sh]; exact hc', ha, hI,
          by dsimp only; rw [put_map St.sh]; exact hp.grow e⟩
    · simp only [E_ret, put_id]; exact hf _ _ _ h'
  · simp only [wrap, fsH, sumH, paH, onCall, who, gxH_l, bxH_get, ha, hg, lookup, List.find?_nil, Option.map_none, List.not_mem_nil,
      if_false, E_map, E_run_map, E_bothL, E_ret, put_id]
    exact hf _ _ _ h'
  · simp only [wrap, fsH, sumH, gxH_r, E_map, E_run_map]
    split
    · rename_i ok
      simp only [E_run_map, E_bothL]
      refine D.readAll j hc i x.r.G _ _ (fun o a c' v' s' y' j' hc' _ e k => hf _ _ _ ⟨got_put hg (hg i), v', sv, pd, j',
        by dsimp only; rw [put_map St.sh]; exact hc', ha, hI, ?_⟩) fun _ => h0 _
      dsimp only; rw [put_map St.sh]
      cases o with
      | false => exact hp.grow e
      | true => exact (hp.grow e).ask ⟨ok.1, ok.2.1, ok.2.2, by rw [put_self]; exact k rfl⟩
    · simp only [E_ret]; exact hf _ _ _ h'
theorem serveP_adv (hA : Adds S (locP S co) fun x => Q' x ∧ x.Ok B) (s : FS Pt Pb L X O Z.σ) (t : RP Pt R Pb L X O Y.σ P.σ) (q)
    (h : ServeP D Zs Q' s t) (f : _ × FS Pt Pb L X O Z.σ → Rat) (f' : _ × RP Pt R Pb L X O Y.σ P.σ → Rat)
    (hf : ∀ a s t, ServeP D Zs Q' s t → f (a, s) ≤ f' (a, t)) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (fsN B Q' γ) Z.hon Z.adv s q).E f ≤ (wrap (padAdder K S co B.cor Zs.rest A C).step
      (onAdv (sumN S co B) (both (both Y.hon (tgH B.cor)) P.hon) (both (both Y.adv tgA) P.adv)) t q).E f' := by
  obtain ⟨⟨⟩, ⟨ps, m⟩, ⟨y, T⟩, p⟩ := t
  cases q with
  | inr a =>
    refine Rat.le_trans ?_ (le_of_eq' (adder_r _ _ _ _).symm)
    simp only [E_onAdvR, E_bothL]
    exact serve_pass D Zs h.2 a _ _ (fun c t y' k => hf _ _ ((), (ps, m), (y', T), p) ⟨h.1, k⟩) fun _ => h0 _
  | inl x =>
    obtain ⟨⟨⟨b, gl⟩, done⟩, z⟩ := s
    obtain ⟨hg, v, sv, pd, j, hc, ha, hI, hp⟩ := h
    dsimp only at hg j hc ha hI hp
    refine Rat.le_trans ?_ (le_of_eq' (adder_l _ _ _).symm)
    rw [onAdv, E_map, E_wrap, fsN_eq]
    split
    · rename_i ok
      obtain ⟨q, new, ⟨i, hi⟩, all⟩ := hp.ready ok.1 ok.2.1
      rw [E_ret]
      refine le_addUp Zs (fun m p => (((ps, m), ((y, T), p)) : PSt2 Pt R Pb L X O × ((Y.σ × List (Pt × Msg Pt R L X O)) × P.σ))) hA hc q
        (fun m p i a1 a2 => ⟨fun o => .inl (.inr (some o)), fun _ => rfl, fun G => ?_⟩)
        (fun m p g i a1 a2 a3 => ⟨.inr (.inl (.inl (.inl (some _)))), rfl, fun G => ?_⟩) (fun m p G => ?_) hI new hi all _ _
        fun m' p' pd' hI' fr => hf _ _ ((), (ps, m'), (y, T), p') ⟨hg, v, sv, pd', j, hc, ha, hI', hp.add fr⟩
      · have e : piece S co x.r.W i (S.ent i x.r ((ps i).sh.val fun _ => (0 : X))) = locP S co x i ((ps i).sh.val fun _ => (0 : X)) :=
          msum_congr fun k hk => by simp only [Par.ent, hk, if_true]
        simp only [onAdv, wrap, sumN, a1, a2, and_self, if_true, E_map, E_run_map, E_bothR, E_call, ← e]
      · simp only [onAdv, both, E_map, D.peek _ v z y g i j a1 a2 a3]
      · simp only [E_onAdvR, E_bothR]
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
omit [CommRing K] [Mod K X] [Mod K O] in
theorem padInit {σ τ : Type} (a : Dist σ) (b : Dist τ) (f : RP Pt R Pb L X O σ τ → Rat) :
    ((((a.bind fun s => (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).bind fun s => b.map fun t => (s, t)).map
      fun s => (((fun _ => {}, fun _ => {}) : PSt2 Pt R Pb L X O), s)).map fun s => ((), s)).E f =
    a.E fun y => b.E fun p => f ((), (fun _ => {}, fun _ => {}), (y, []), p) := by simp only [E_map, E_bind, E_pure]
include D in
/-- **Weighted shares under pads serve sums**: with corrupt members that follow the protocol, the coordinator obtains the value
of each sum that all honest members have asked for. -/
theorem summers_serve (hL : Linear K B) (hQ' : SumSets S co Q') :
    Realizes 0 ((fairSum B Q' γ).on Z) (padAdder K S co B.cor Zs.rest A C)
      ((summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par P)) :=
  Le.of_sim (ServeP D Zs Q')
    (fun f f' hf h0 => Rat.le_trans (serve_init D Zs f (fun y p => f' ((), (fun _ => {}, fun _ => {}), (y, []), p)) (fun _ _ => h0 _)
      fun _ _ _ k => hf _ _ ⟨fun _ => rfl, k⟩) (le_of_eq' (padInit Y.init P.init f').symm))
    (fun s t q h f f' hf h0 => by
      have := serveP_hon D Zs s t q h f f' hf h0
      have e : ((Y.par (tags B.cor (Msg Pt R L X O))).par P).hon = both (both Y.hon (tgH B.cor)) P.hon := by
        rw [par_hon, par_hon]; rfl
      rwa [← e] at this)
    fun s t q h f f' hf h0 => by
      have := serveP_adv (γ := γ) D Zs (adds_lin hL hQ') s t q h f f' hf h0
      have e : ((summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par P)).adv =
          onAdv (sumN S co B) (both (both Y.hon (tgH B.cor)) P.hon) (both (both Y.adv tgA) P.adv) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_hon, par_adv, par_adv]; rfl
      rwa [← e, ← fair_adv] at this
end pad
end Frm.Sum
