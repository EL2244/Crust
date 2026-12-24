import Frm.MacServe
import Frm.DlMac
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss Frm.Arr
open Frm.Dl (Born Agree)
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- Read what the listed parties hold of the listed records. -/
noncomputable def holdings : List (Nat × Pt) → Prog ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) (Nat × Pt → Hold Pt R X)
  | [] => .ret fun _ => hold0 K
  | q :: l => .ask (.inl q) fun b => match b with
    | .inl (some (_, some h)) => (holdings l).map fun y => put y q h
    | _ => Prog.fail
/-- The corrupt members apply the map of r to their shares and MAC values. -/
noncomputable def fromHoldings (S : Par Pt R K) (cor : Pt → Bool) (r : Req Pt L X O) :
    Prog ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) (Pt → (R → O) × Tri Pt R O) :=
  (holdings ((r.W.filter cor).flatMap fun j => r.G.map (·, j))).map fun y j => (S.ent j r fun g => (y (g, j)).1, onM r fun g => y (g, j))
theorem E_holdings {σ : Type} {st : Step σ ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C)} {s : σ} (a : Nat × Pt → Hold Pt R X) :
    ∀ l : List (Nat × Pt), (∀ q ∈ l, ∃ κ, ∀ G, (st s (.inl q)).E G = G (.inl (some (κ, some (a q))), s)) →
    ∃ y, (∀ q ∈ l, y q = a q) ∧ ∀ G, ((holdings l).run st s).E G = G (y, s)
  | [], _ => ⟨_, nofun, fun G => E_ret _ _ _ _⟩
  | q :: l, h => by
    obtain ⟨y, h1, h2⟩ := E_holdings a l fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨κ, hb⟩ := h q (List.mem_cons_self ..)
    refine ⟨put y q (a q), fun q' m => ?_, fun G => by simp only [holdings, E_ask, hb, E_run_map, h2]⟩
    by_cases x : q' = q
    · rw [x, put_self]
    · rw [put_ne _ _ x, h1 q' ((List.mem_cons.1 m).resolve_left x)]

variable {S : Par Pt R K} {cor : Pt → Bool} {κ : Keys Pt K}
theorem held_hold (hc : ∀ i, S.com i = 0) (κ : Keys Pt K) (x : X) (d : Deal Pt R X) :
    ∃ d', ∀ i, held S κ x d i = hold S cor d' (fun _ _ _ => 0) κ x i := by
  have a : Agree S x d.1 fun j => d.1 j + Mod.smul (-1 : K) (Mod.smul (S.κ 0 j) x) := fun k => by
    rw [row_ell]
    refine congrArg (fun ρ => S.row 0 x ρ k) (funext fun j => ?_)
    rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ (Mod.smul (S.κ 0 j) x), add_neg, madd_zero]
  refine ⟨(_, fun i j k t => d.2 i j k t + Mod.smul (κ j i t) (S.row 0 x d.1 k)), fun i => Prod.ext (a.share hc i) (Prod.ext
    (funext fun j => funext fun k => funext fun t => ?_) (funext fun j => funext fun k => funext fun t => ?_))⟩
  · simp only [held, hold, Mod.zero_smul, madd_zero (K := K), ite_self]
  · simp only [held, hold, hc, full, ← a k]
    rw [Mod.add_assoc (K := K), ← Mod.add_smul, show κ i j t + -κ i j t = 0 by grind, Mod.zero_smul, madd_zero]
variable {Y : Src Pt Pb X A C}
structure RelB (S : Par Pt R K) (cor : Pt → Bool) (Z : Born Y.init Y.hon Y.adv) (κ : Keys Pt K) (s : Y.σ) (co : Deals Pt R X)
    (c : Cache Pb X) (v : Fix Pt R K X) : Prop where
  cache : ∀ g z, c g = some z → Z.entry s g = some z
  unset : ∀ g, co g = none → v.1 (g, 0) = none
  set : ∀ g d, co g = some d → ∃ x d', Z.val s g = some x ∧ v.1 (g, 0) = some d' ∧
    ∀ i, held S κ x d i = hold S cor d' (fun _ _ _ => 0) κ x i
  keys : v.2 = some fun _ _ _ => 0
  live : ∀ g, Z.Live s g → co g ≠ none
  ok : Z.Ok s
variable {Z : Born Y.init Y.hon Y.adv} {x0 : X} {D : Nat → Dist (Deal Pt R X)} {s : Y.σ} {co : Deals Pt R X} {c : Cache Pb X} {v : Fix Pt R K X}
theorem RelB.read (hc : ∀ i, S.com i = 0) (h : RelB S cor Z κ s co c v) (q) (f f')
    (hf : ∀ a c', RelB S cor Z κ s co c' v → f (a, ((κ, c', v), s)) ≤ f' (.inl a, (s, κ, co))) :
    (rdH S cor x0 Y.hon ((κ, c, v), s) q).E f ≤ (oH S Y.hon (s, κ, co) (.inl q)).E f' := by
  obtain ⟨i, g⟩ := q
  obtain ⟨o, e, ho⟩ := Z.read s i g h.ok
  simp only [oH, rdH, read1, E_map, Prog.run, E_bind, e, E_pure]
  cases o with
  | none => simp only [Option.bind_none, Prog.run, E_pure]; exact hf _ _ h
  | some y =>
    obtain ⟨ez, lv⟩ := ho y rfl
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (h.live g lv)
    obtain ⟨x, d', e1, e3, e4⟩ := h.set g d hd
    obtain rfl : y.2 = x := Option.some.inj ((Z.link s g y ez).symm.trans e1)
    have k : c.keep g y g = some y := by
      by_cases x : (c g).isSome
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 x
        rw [keep_ext c g y g x, hw]; exact ((h.cache g w hw).symm.trans ez)
      · exact keep_new y x
    have ky : v.keys = fun _ _ _ => 0 := by unfold Fix.keys; rw [h.keys]; rfl
    have at' : v.at (g, 0) = d' := by unfold Fix.at; rw [e3]; rfl
    have fx : v.fix (g, 0) = v := by
      unfold Fix.fix; rw [at', ky, ← e3, put_id]; exact Prod.ext rfl h.keys.symm
    simp only [Prog.run, E_pure, k, Option.map_some, Option.bind_some, hd, hc, fx, at', ky, Cache.val, Option.getD_some, e4]
    refine hf _ _ ⟨fun g' w e => ?_, h.unset, h.set, h.keys, h.live, h.ok⟩
    by_cases x : g' = g
    · subst x; rw [k] at e; exact ez.trans e
    · exact h.cache g' w ((keep_ne c y x).symm.trans e)
theorem RelB.pass (hc : ∀ i, S.com i = 0) (hD : ∀ g, (D g).mass = 1) (h : RelB S cor Z κ s co c v) (a) (f : C × Y.σ → Rat) (f')
    (hf : ∀ b v' s co', Ext v.1 v'.1 → v'.2 = v.2 → RelB S cor Z κ s co' c v' → f (b, s) ≤ f' (b, (s, κ, co'))) :
    (Y.adv s a).E f ≤ ((inR (call a)).run (oA S cor D Z) (s, κ, co)).E f' := by
  simp only [E_callR, oA, E_bind]
  refine E_mono_supp fun r hr => ?_
  have mv : (∀ g, Z.born a r.1 = some g → co g ≠ none) → RelB S cor Z κ r.2 co c v := fun k =>
    ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g d m => by
      obtain ⟨z, d', e1, e2⟩ := h.set g d m; exact ⟨z, d', Z.stay s a r g z hr e1, e2⟩, h.keys,
      fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
  cases e : Z.born a r.1 with
  | none => simp only [E_pure]; exact hf _ v _ _ (Ext.refl _) rfl (mv fun g x => by rw [e] at x; cases x)
  | some g =>
    by_cases m : co g = none
    · obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
      simp only [m, if_true, E_map]
      refine Lss.le_E (hD g) fun d => ?_
      obtain ⟨d', hd⟩ := held_hold (cor := cor) hc κ z d
      refine hf r.1 (put v.1 (g, 0) (some d'), v.2) r.2 _ (fun k' h' => put_ne _ _ fun e => by rw [e, h.unset g m] at h'; contradiction) rfl
        ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' p k => ?_, h.keys, fun g' x => ?_, Z.okS s a r hr h.ok⟩
      · have ne : g' ≠ g := fun e => by rw [e, put_self] at k; cases k
        exact (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans (h.unset g' ((put_ne _ _ ne).symm.trans k))
      · by_cases x : g' = g
        · subst x; rw [put_self] at k; cases k; exact ⟨z, d', ez, put_self .., hd⟩
        · obtain ⟨y, p', e1, e2, e3⟩ := h.set g' p ((put_ne _ _ x).symm.trans k)
          exact ⟨y, p', Z.stay s a r g' y hr e1, (put_ne _ _ fun w => x (congrArg Prod.fst w)).trans e2, e3⟩
      · by_cases w : g' = g
        · rw [w, put_self]; nofun
        · rw [put_ne _ _ w]
          exact (Z.live s a r g' hr x).elim (h.live g') fun w' => by rw [e] at w'; cases w'; exact absurd rfl w
    · simp only [m, if_false, E_pure]
      exact hf _ v _ _ (Ext.refl _) rfl (mv fun g' x => by rw [e] at x; cases x; exact m)
theorem RelB.own (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (h : RelB S cor Z κ s co c v) {r : Req Pt L X O} (lin : Lin K r.G r.fn)
    (hg : ∀ g ∈ r.G, ∀ j ∈ r.W, (v.1 (g, S.com j)).isSome) :
    ∃ w, (∀ G, ((fromHoldings S cor r).run (oA S cor D Z) (s, κ, co)).E G = G (w, (s, κ, co))) ∧ ∀ j ∈ r.W, cor j = true → ∀ k ∈ S.rows j,
      (w j).1 k = visE S v (S.com j) r k ∧ ∀ i t, cor i = false → (w j).2 i k t = visM v (S.com j) r j i k t := by
  obtain ⟨y, h1, h2⟩ := E_holdings (st := oA S cor D Z) (s := (s, κ, co))
    (fun q => hold S cor (v.at (q.1, 0)) (fun _ _ _ => 0) κ ((Z.val s q.1).getD 0) q.2)
    ((r.W.filter cor).flatMap fun j => r.G.map (·, j)) fun q m => by
      obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m
      obtain ⟨g, mg, rfl⟩ := List.mem_map.1 m
      obtain ⟨hj, o⟩ := List.mem_filter.1 hj
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 fun n => by have := hg g mg j hj; rw [hc, h.unset g n] at this; cases this
      obtain ⟨x, d', e1, e2, e3⟩ := h.set g d hd
      exact ⟨κ j, fun G => by simp only [oA, o, if_true, hd, e1, E_pure, Option.bind_some, Option.map_some, e3, Fix.at, e2, Option.getD_some]⟩
  refine ⟨_, fun G => (E_run_map _ _ _ _ _).trans (h2 _), fun j hj o k hk => ?_⟩
  have e : ∀ g ∈ r.G, y (g, j) = _ := fun g m =>
    h1 (g, j) (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨hj, o⟩, List.mem_map.2 ⟨g, m, rfl⟩⟩)
  refine ⟨?_, fun i t ci => lin.reads _ _ fun g m => by simp only [e g m, hold, hk, ci, if_true, Bool.false_eq_true, if_false, hc]⟩
  simp only [Par.ent, hk, if_true]
  exact lin.reads _ _ fun g m => by simp only [e g m, hold, hS.peek o, hk, if_true, hc]

/-- The ordinary dealer of shares and MACs gives true shares and MACs, for keys and coins from any distributions of mass 1. -/
noncomputable def givesAt (Z : Born Y.init Y.hon Y.adv) (x0 : X) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) {Ω : Dist (Keys Pt K)}
    (hΩ : Ω.mass = 1) (hD : ∀ g, (D g).mass = 1) :
    Gives (L := L) (O := O) S cor x0 Y (dealerAt S cor Ω D Z) (fromHoldings S cor) fun a => inR (call a) where
  J t y := y.1 = t.2 ∧ y.2.1 = t.1.1 ∧ RelB S cor Z y.2.1 y.1 y.2.2 t.1.2.1 t.1.2.2
  init f f' h := by
    simp only [E_bind, E_map]
    exact Lss.le_E hΩ fun κ => E_mono_supp fun s hs => h κ (fun _ => none, some fun _ _ _ => 0) s _
      ⟨rfl, rfl, nofun, fun _ _ => rfl, nofun, rfl, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩
  read := fun ⟨⟨_, c, v⟩, _⟩ ⟨s, κ, co⟩ q ⟨e, e', h⟩ f f' hf _ => by
    cases e; cases e'; exact h.read hc q f f' fun a c' r => hf _ _ _ ⟨rfl, rfl, r⟩
  key := fun t ⟨s, κ, co⟩ j ⟨_, e, _⟩ G => by cases e; exact E_pure _ _
  pass := fun _ c v _ ⟨s, κ, co⟩ a ⟨e, e', h⟩ f f' hf => by
    cases e; cases e'; exact h.pass hc hD a f f' fun b v' s co' e1 e2 r => hf _ v' _ _ e1 (fun _ => e2) ⟨rfl, rfl, r⟩
  own := fun _ c v _ ⟨s, κ, co⟩ r ⟨e, e', h⟩ lin hg => by
    cases e; cases e'; exact h.own hc hS lin fun g m j hj => (hg g m j hj).2
noncomputable def dealerGives (Z : Born Y.init Y.hon Y.adv) (x0 : X) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) {Ω : Dist (Keys Pt K)}
    {D : Dist (Deal Pt R X)} (hΩ : Ω.mass = 1) (hD : D.mass = 1) :
    Gives (L := L) (O := O) S cor x0 Y (dealer S cor Ω D Z) (fromHoldings S cor) fun a => inR (call a) :=
  givesAt Z x0 hc hS hΩ fun _ => hD
/-- **MAC openings on the ordinary dealer serve.** The corrupt members send the map of their shares and MAC values. -/
theorem serves_dealer (B : BoxPar Pt X O) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides B.cor) (hQ : Sets S B.Q)
    (hL : Linear K B) {Ω : Dist (Keys Pt K)} {D : Dist (Deal Pt R X)} (hΩ : Ω.mass = 1) (hD : D.mass = 1) (lam n : Nat) :
    Realizes 0 ((fair (L := L) B Late.whole (some n)).on Y) (relay S B.cor (fromHoldings S B.cor) fun a => inR (call a))
      (engine S B lam n (dealer S B.cor Ω D Z)) :=
  serves (dealerGives Z B.x0 hc hS hΩ hD) hS hQ hL n
end Frm.Mac
