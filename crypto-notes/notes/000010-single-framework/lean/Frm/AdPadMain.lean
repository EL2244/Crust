import Frm.AdPadHyb
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Ad.Sum (Par U Safe Seen cars off move)
set_option linter.unusedSectionVars false
variable {Pt L N X O H B A C α τ : Type} [IntModule N] [IntModule X] [IntModule O]
variable (P : Par Pt L N X O) (fit : List Pt → Prop) (D : Dist N) (ps : List (Pads Pt O)) (Z : Host Pt L X H B A C)

def pads : Option L → Prog L (Pads Pt O) (Pads Pt O) | some l => call l | none => .ret fun _ _ => 0
noncomputable def gen (upd : τ → JS Z → Option L → τ) (ans : τ → JS Z → Pads Pt O → EA Pt L → EC Pt L X O) (s : τ × JS Z) :
    QQ Pt L H A → Prog L (Pads Pt O) (AA Pt L X O B C × (τ × JS Z))
  | .inl h => .coin (hz fit Z s.2 h) fun r => .ret (.inl r.1, (s.1, r.2))
  | .inr (.inl (.inl e)) => (pads (lab Z s.2 e)).map fun p =>
      (.inr (.inl (.inl (ans (upd s.1 s.2 (lab Z s.2 e)) s.2 p e))), (upd s.1 s.2 (lab Z s.2 e), s.2))
  | .inr (.inl (.inr a)) => .coin (Z.adv s.2.1 s.2.2 a) fun r => .ret (.inr (.inl (.inr r.1)), (upd s.1 s.2 none, (s.2.1, r.2)))
  | .inr (.inr _) => .ret (.inr (.inr s.2.1), (upd s.1 s.2 none, s.2))
theorem E_pads (t : Table L (Pads Pt O)) (o G) : ((pads o).run (lazy ps) t).E G = (draw ps t o).E G := by
  cases o with
  | none => simp only [pads, draw, E_ret, E_pure]
  | some l => exact E_call _ _ _ _
theorem gen_fixed (upd : τ → JS Z → Option L → τ) (ans) (R : List L) (f : L → Pads Pt O) (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) (s) (g : α → Rat) :
    ((T.via (gen fit Z upd ans) s).run (fixedOn R f) ()).E (fun r => g r.1.1) =
      (T.run (eg fit Z R upd fun t x e => ans t x (padAt f (lab Z x e)) e) s).E fun r => g r.1 := by
  rw [E_run_via (gen fit Z upd ans) (fixedOn R f) T s () fun r => g r.1]
  refine Prog.run_map (fun s => (s, ())) (fun s q G => ?_) T s _
  rw [E_wrap]
  rcases q with h | (e | a) | _
  · simp only [gen, eg, E_coin, E_ret, E_map]
  · simp only [gen, eg, side, labQ, E_run_map, E_map]
    cases h : lab Z s.2 e with
    | none => rw [if_pos (show In R none from fun _ x => nomatch x)]; simp only [pads, E_ret, E_pure, padAt, Option.map_none, Option.getD_none]
    | some l =>
      simp only [pads, E_call, fixedOn]
      by_cases m : l ∈ R
      · rw [if_pos m, if_pos (show In R (some l) from fun _ x => by cases x; exact m)]; simp only [E_pure, padAt, Option.map_some, Option.getD_some]
      · rw [if_neg m, if_neg fun x : In R (some l) => m (x l rfl)]; simp only [E_zero_dist]
  · simp only [gen, eg, side, labQ, E_coin, E_ret, E_map]
  · simp only [gen, eg, side, labQ, E_ret, E_map, E_pure]

noncomputable def aR (ω : N) (x : JS Z) (p : Pads Pt O) (e : EA Pt L) : EC Pt L X O :=
  answer P x.1 (Z.log x.2) (fun i => P.sh ω i + P.base i (Z.val x.2)) p (fun _ _ => 0) e
noncomputable def stR : Step (List Pt × ((N × Table L (Pads Pt O)) × Z.σ)) (QQ Pt L H A) (AA Pt L X O B C) :=
  (engine P fit D ps Z).sys.step
section
variable (c : List Pt) (ω : N) (t : Table L (Pads Pt O)) (s : Z.σ)
theorem stR_hon (h) : stR P fit D ps Z (c, ((ω, t), s)) (.inl (.inl h)) = (((Z.hon c s h).map fun r => (r.1, ((ω, t), r.2))).map
    fun r => ((.inl r.1 : B ⊕ Unit), (c, r.2))).map fun r => (.inl r.1, r.2) := rfl
theorem stR_fall (i) : stR P fit D ps Z (c, ((ω, t), s)) (.inl (.inr i)) =
    (if fit (i :: c) then Dist.pure ((.inr () : B ⊕ Unit), (i :: c, ((ω, t), s))) else .zero).map fun r => (.inl r.1, r.2) := rfl
theorem stR_own (e) : stR P fit D ps Z (c, ((ω, t), s)) (.inr (.inl (.inl e))) = (((draw ps t (lab Z (c, s) e)).map fun p =>
    ((.inl (aR P Z ω (c, s) p.1 e) : EC Pt L X O ⊕ C), ((ω, p.2), s))).map
    fun r => ((.inl r.1 : (EC Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).map fun r => (.inr r.1, r.2) := rfl
theorem stR_src (a) : stR P fit D ps Z (c, ((ω, t), s)) (.inr (.inl (.inr a))) = (((Z.adv c s a).map fun r =>
    ((.inr r.1 : EC Pt L X O ⊕ C), ((ω, t), r.2))).map
    fun r => ((.inl r.1 : (EC Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).map fun r => (.inr r.1, r.2) := rfl
theorem stR_who (u) : stR P fit D ps Z (c, ((ω, t), s)) (.inr (.inr u)) =
    (Dist.pure ((.inr c : (EC Pt L X O ⊕ C) ⊕ List Pt), (c, ((ω, t), s)))).map fun r => (.inr r.1, r.2) := rfl
end
theorem real_eq (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) (c ω t s) (g : α → Rat) :
    (T.run (stR P fit D ps Z) (c, ((ω, t), s))).E (fun r => g r.1) =
      ((T.via (gen fit Z (fun t _ _ => t) (aR P Z)) (ω, (c, s))).run (lazy ps) t).E fun r => g r.1.1 := by
  rw [E_run_via (gen fit Z (fun t _ _ => t) (aR P Z)) (lazy ps) T _ t fun r => g r.1]
  refine Prog.run_map (st := wrap (gen fit Z (fun t _ _ => t) (aR P Z)) (lazy ps)) (fun s => (s.1.2.1, ((s.1.1, s.2), s.1.2.2)))
    (fun ⟨⟨ω, c, s⟩, t⟩ q G => ?_) T ((ω, (c, s)), t) _
  rw [E_wrap]
  rcases q with (h | i) | (e | a) | _
  · simp only [gen, hz, stR_hon, E_coin, E_ret, E_map]
  · simp only [gen, hz, stR_fall, E_coin, E_ret, E_map]
    by_cases f : fit (i :: c) <;> simp only [f, if_true, if_false, E_pure, E_zero_dist]
  · simp only [gen, stR_own, E_run_map, E_pads, E_map]
  · simp only [gen, stR_src, E_coin, E_ret, E_map]
  · simp only [gen, stR_who, E_ret, E_map, E_pure]

noncomputable def lo : Step (JS Z) ((Sum.IA L ⊕ A) ⊕ Unit) ((Sum.IC Pt L O ⊕ C) ⊕ List Pt) := (sums P fit Z).adv
theorem lo_who (s) (G) : (lo P fit Z s (.inr ())).E G = G (.inr s.1, s) := E_pure _ _
theorem lo_log (s) (G) : (lo P fit Z s (.inl (.inl .log))).E G = G (.inl (.inl (.log (Z.log s.2))), s) := (E_map _ _ _).trans (E_pure _ _)
theorem lo_look (s) (l) (G) : (lo P fit Z s (.inl (.inl (.look l)))).E G = G (.inl (.inl (.val (kn P Z s l))), s) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem lo_src (s) (a) (G) : (lo P fit Z s (.inl (.inr a))).E G = (Z.adv s.1 s.2 a).E fun r => G (.inl (.inr r.1), (s.1, r.2)) := by
  show (((Z.adv s.1 s.2 a).map fun r => ((.inr r.1 : Sum.IC Pt L O ⊕ C), r.2)).map
    fun r => ((.inl r.1 : (Sum.IC Pt L O ⊕ C) ⊕ List Pt), (s.1, r.2))).E G = _
  simp only [E_map]
theorem E_peek (s) (o : Option L) (G) : ((Sum.peek o).run (lo P fit Z) s).E G = G (o.bind (kn P Z s), s) := by
  cases o with
  | none => simp only [Sum.peek, E_ret, Option.bind_none]
  | some l => simp only [Sum.peek, E_ask, lo_look, E_ret, Option.bind_some]
abbrev TI (Pt L N O : Type) := N × (L → Pads Pt O) × (L → Pt)
noncomputable def uI (t : TI Pt L N O) (x : JS Z) : Option L → TI Pt L N O
  | some l => (t.1, put t.2.1 l fun i j => t.2.1 l i j + Sum.one (t.2.2 l) (Sum.last P x.1 (Z.log x.2) l) ((kn P Z x l).getD 0) i j,
      put t.2.2 l (Sum.last P x.1 (Z.log x.2) l))
  | none => t
noncomputable def aI (t : TI Pt L N O) (x : JS Z) (p : Pads Pt O) (e : EA Pt L) : EC Pt L X O :=
  answer P x.1 (Z.log x.2) (P.sh t.1) (fun i j => p i j + ((lab Z x e).map (t.2.1 · i j)).getD 0) (carry P Z x e) e
noncomputable def hi : Step (JS Z) (H ⊕ Pt) (B ⊕ Unit) := (sums P fit Z).hon
theorem hi_eq : hi P fit Z = hz fit Z := by funext s q; cases q <;> rfl
theorem ideal_eq (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) (t : TI Pt L N O) (tb x) (g : α → Rat) :
    (T.run (Mv.eS (step P ps) (hi P fit Z) (lo P fit Z)) (⟨t.1, tb, t.2.1, t.2.2⟩, x)).E (fun r => g r.1) =
      ((T.via (gen fit Z (uI P Z) (aI P Z)) (t, x)).run (lazy ps) tb).E fun r => g r.1.1 := by
  rw [E_run_via (gen fit Z (uI P Z) (aI P Z)) (lazy ps) T _ tb fun r => g r.1]
  refine Prog.run_map (st := wrap (gen fit Z (uI P Z) (aI P Z)) (lazy ps))
    (fun s => ((⟨s.1.1.1, s.2, s.1.1.2.1, s.1.1.2.2⟩ : St Pt L N O), s.1.2)) (fun ⟨⟨t, x⟩, tb⟩ q G => ?_) T ((t, x), tb) _
  rw [E_wrap]
  rcases q with h | q
  · simp only [gen, Mv.eS, hi_eq, E_coin, E_ret, E_map]
  · simp only [Mv.eS, E_map, E_wrap]
    rcases q with (e | a) | _
    · simp only [step, E_ask, lo_who, lo_log, E_run_bind, E_peek, gen, reply, E_coin, E_ret, E_run_map, E_pads, aI, carry, lab]
      unfold carry lab
      cases label x.1 (Z.log x.2) e <;> rfl
    · simp only [step, gen, E_coin, E_ret, E_ask, lo_src]; rfl
    · simp only [step, gen, E_ask, lo_who, E_ret]; rfl

variable {fit} (R : List L)
theorem ideal_le (f : L → Pads Pt O) (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (ω p x) :
    (T.run (eg fit Z R (upI P Z R) (ansH P Z)) (((ω, f), p), x)).E (fun r => g r.1) ≤
      (T.run (eg fit Z R (uI P Z) fun t x e => aI P Z t x (padAt f (lab Z x e)) e) ((ω, fun _ _ _ => 0, cars P p), x)).E fun r => g r.1 :=
  eg_le fit Z R (fun (t : U Pt L N O × Seen Pt L) (t' : TI Pt L N O) _ => t.1.1 = t'.1 ∧ cars P t.2 = t'.2.2 ∧ ∀ l ∈ R, ∀ i j, t.1.2 l i j = f l i j + t'.2.1 l i j)
    (fun _ _ _ _ h _ _ _ _ => h) (fun t t' x o h => by
      have e1 : (upI P Z R t x o).1.1 = (uI P Z t' x o).1 := by
        cases o <;> simp only [upI, uI, mv, cut, move, U.add, h.1] <;> grind
      have e2 : ∀ l ∈ R, ∀ i j, (upI P Z R t x o).1.2 l i j = f l i j + (uI P Z t' x o).2.1 l i j := fun l m i j => by
        simp only [upI, mv, cut, move, U.add, m, if_true, h.2.2 l m, h.2.1]
        cases o with
        | none => simp only [uI, reduceCtorEq, if_false]; grind
        | some k =>
          by_cases w : l = k
          · subst w; simp only [uI, put_self, if_true, kn]; grind
          · simp only [uI, put_ne _ _ w, Option.some.injEq, if_neg (Ne.symm w)]; grind
      have e3 : cars P (upI P Z R t x o).2 = (uI P Z t' x o).2.2 := funext fun l => by
        have := congrFun h.2.1 l
        cases o with
        | none => exact this
        | some k =>
          by_cases w : l = k
          · subst w; simp only [uI, upI, cars, now_at Z rfl, put_self]
          · simp only [uI, upI, cars, now, Sum.Seen.next, put_ne _ _ w, Option.some.injEq, if_neg (Ne.symm w)]; exact this
      refine ⟨⟨e1, e3, e2⟩, fun e _ i => ?_⟩
      simp only [ansH, aI, e1]; congr 1; funext a b
      cases k : lab Z x e with
      | none => simp only [padAt, Option.map_none, Option.getD_none]; grind
      | some l => simp only [padAt, Option.map_some, Option.getD_some, e2 l (i l k)]) T hg ⟨rfl, rfl, fun _ _ _ _ => by grind⟩
theorem real_fixed (f : L → Pads Pt O) (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (ω x) :
    (T.run (eg fit Z R (fun t _ _ => t) fun t x e => aR P Z t x (padAt f (lab Z x e)) e) (ω, x)).E (fun r => g r.1) ≤
      (T.run (eg fit Z R (fun t _ _ => t) (ansR P Z)) ((ω, f), x)).E fun r => g r.1 :=
  eg_le fit Z R (fun t t' _ => t' = (t, f)) (fun _ _ _ _ h _ _ _ _ => h) (fun _ _ _ _ h => ⟨h, fun _ _ _ => by rw [h]; rfl⟩) T hg rfl
variable {ps D}
theorem unif_pads (hn : ps.Nodup) (ha : ∀ p, p ∈ ps) (δ : Pads Pt O) (G) :
    (unif ps).E (fun p => G fun i j => p i j + δ i j) = (unif ps).E G := by
  have p : (ps.map fun p i j => p i j + δ i j).Perm ps := by
    refine (List.perm_ext_iff_of_nodup (List.pairwise_map.2 (hn.imp fun {a b} h e => h ?_)) hn).2 fun y =>
      ⟨fun _ => ha y, fun _ => List.mem_map.2 ⟨fun i j => y i j - δ i j, ha _, ?_⟩⟩
    · funext i j; have := congrFun (congrFun e i) j; grind
    · funext i j; grind
  simp only [E_unif]
  rw [← Unif.lsum_perm' p (g := G), Skel.lsum_map]
noncomputable def both (D : Dist N) (ps : List (Pads Pt O)) (R : List L) : Dist (U Pt L N O) :=
  (table ps (fun _ _ => 0) R).bind fun f => D.map (·, f)
theorem both_fair (hD : ∀ δ G, D.E (fun ω => G (ω + δ)) = D.E G) (hn : ps.Nodup) (ha : ∀ p, p ∈ ps) (hR : R.Nodup) (δ : U Pt L N O) :
    Comp.Ad.Pres (both D ps R) (U.add · (cut R δ)) := fun G => by
  simp only [both, table, E_bind, E_map, U.add, cut]
  rw [← Comp.Ad.prodF_shift _ _ R hR (fun l p i j => p i j + (if l ∈ R then δ.2 l else fun _ _ => 0) i j)
    (fun l _ => unif_pads hn ha _) (fun l m => by funext i j; rw [if_neg m]; grind) fun f => D.E fun ω => G (ω, f)]
  exact E_congr _ fun f => hD δ.1 fun ω => G (ω, _)

/-- **Sums on shares under pads**, for any number of labels chosen during the run, any additive maps into any finite abelian group and
any host, with no error, as long as the corrupted parties are unqualified and each set keeps an honest member. -/
theorem pads_realize (hf : ∀ c, fit c → Safe P c) (hD : ∀ δ G, D.E (fun ω => G (ω + δ)) = D.E G) (hn : ps.Nodup) (ha : ∀ p, p ∈ ps) :
    Realizes 0 (engine P fit D ps Z) (sim P D ps A C) (sums P fit Z) := by
  refine Le.trans0 (fun α T g hg => ?_) (Mv.draw_le _ (step P ps) (sums P fit Z))
  have e : (Mv.eager (D.map fun ω => ({ ω := ω, add := fun _ _ _ => 0, car := Sum.last P [] [] } : St Pt L N O)) (step P ps) (sums P fit Z)).sys.step =
    Mv.eS (step P ps) (hi P fit Z) (lo P fit Z) := funext fun s => funext fun q => by cases q <;> rfl
  rw [E_out, E_out, Rat.add_zero, e]
  show ((Z.init.bind fun s => D.map fun ω => ((ω, []), s)).map fun s => (([] : List Pt), s)).E
      (fun s => (T.run (stR P fit D ps Z) s).E fun r => g r.1) ≤
    ((Z.init.map fun s => (([] : List Pt), s)).bind fun s => (D.map fun ω => ({ ω := ω, add := fun _ _ _ => 0, car := Sum.last P [] [] } : St Pt L N O)).map (·, s)).E
      fun s => (T.run (Mv.eS (step P ps) (hi P fit Z) (lo P fit Z)) s).E fun r => g r.1
  simp only [E_map, E_bind]
  refine E_mono _ fun s => ?_
  have h0 := fun x => (hg x).1
  have := lazy_le ha (fun _ _ => 0) (.coin D fun ω => T.via (gen fit Z (fun t _ _ => t) (aR P Z)) (ω, ([], s)))
    (.coin D fun ω => T.via (gen fit Z (uI P Z) (aI P Z)) ((ω, fun _ _ _ => 0, Sum.last P [] []), ([], s))) (g := fun r => g r.1)
    (g' := fun r => g r.1) (fun _ => h0 _) fun R hR => by
      simp only [E_coin, gen_fixed]
      have g0 : Good P Z ([], fun _ => ([], [])) ([], s) := ⟨Sum.safe_nil P, fun _ m => m, fun _ => ⟨fun _ m => m, fun _ m => nomatch m⟩⟩
      have fair := both_fair R hD hn ha hR
      have a := fair (off P (Z.val s) [] (cars P ([], fun _ => ([], [])))) fun u => (T.run (eg fit Z R (fun t _ _ => t) (ansR P Z)) (u, ([], s))).E fun r => g r.1
      have b := E_mono (both D ps R) fun u => real_le P Z R hf T h0 u _ _ g0
      rw [a, hyb P Z R hf fair g T _ _ g0] at b
      simp only [both, E_bind, E_map] at b
      exact Rat.le_trans (E_mono _ fun f => E_mono _ fun ω => real_fixed P Z R f T h0 ω _)
        (Rat.le_trans b (E_mono _ fun f => E_mono _ fun ω => ideal_le P Z R f T h0 ω _ _))
  simp only [E_coin, ← real_eq P fit D ps Z] at this
  exact Rat.le_trans this (E_mono _ fun ω => le_of_eq' (ideal_eq P fit ps Z T (ω, fun _ _ _ => 0, Sum.last P [] []) [] _ g).symm)

end Frm.Ad.Pad
