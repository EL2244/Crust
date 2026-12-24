import Frm.LssServe
namespace Frm.Dl
open Skel Skel.Dist Lean.Grind Frm.Lss Frm.Std
variable {Pt R K Pb X : Type} [CommRing K] [Mod K X] {S : Par Pt R K} {U : Dist (Nat → X)}
theorem Rel.coin {pub : X → Pb} {mk : List Pt → Pb} {t : DSt Pt X} {l c v s} (hU : U.mass = 1) (h : Rel S pub mk t (l, (c, v), s)) {b : Rat}
    {f' : (Nat → Option (Nat → X)) → Rat} (hf : ∀ co l' v', Ext v v' → Rel S pub mk ⟨t.s, co⟩ (l', (c, v'), s) → 0 ∈ l' → b ≤ f' co) :
    b ≤ (ensure U t.co 0).E f' := by
  unfold ensure
  by_cases m : 0 ∈ l
  · obtain ⟨_, _, _, _, e, _⟩ := h.set 0 m
    rw [if_neg (by rw [e]; nofun), E_pure]; exact hf _ _ _ (Ext.refl _) h m
  · have u := h.unset 0 m
    rw [if_pos u.1, E_map]
    have e := h.src
    dsimp only at e u; subst e
    exact le_E hU fun ρ => hf _ _ _ (fun k' h' => put_ne _ _ fun e => by rw [e, u.2] at h'; contradiction)
      (h.add (z := (pub t.s.k, t.s.k)) rfl (agree_back S _ ρ) (fun _ _ x => x) .inr fun _ => .inr) (List.mem_cons_self ..)
/-- **The dealer of the standard source deals true shares.** -/
noncomputable def stdDeals (cor : Pt → Bool) (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat)
    (hc : ∀ i, S.com i = 0) (hU : U.mass = 1) : Deals S cor 0 (stdSrc gen pub D mk n) (dealer S cor U gen pub D mk n) where
  J t y := ∃ l, Rel S pub mk y (l, t)
  init f f' h _ := by
    refine Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm)
    refine E_mono_supp fun s hs => h (fun _ => none) s _ ⟨[], ?_⟩
    obtain ⟨k, _, rfl⟩ := supp_map hs
    exact ⟨rfl, nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, fun x => absurd rfl x, nofun⟩
  hon := fun ⟨⟨c, v⟩, s⟩ t q ⟨l, h⟩ f f' hf _ => by
    obtain rfl : t.s = s := h.src
    have := sim_hon (cor := cor) (gen := gen) (D := D) (n := n) hc h q.1 q.2 (fun r => -1 * f' r) (fun r => -1 * f (r.1, r.2.2))
      fun a t u r => neg_of (hf _ _ _ ⟨u.1, r⟩)
    rw [E_map (fun r : _ × ((Cache Pb X × Vis X) × SSt Pt X) => (r.1, (l, r.2)))] at this
    exact neg_le this
  adv := fun c v s t a ⟨l, h⟩ f f' hf _ => by
    obtain rfl : t.s = s := h.src
    change _ × SSt Pt X → Rat at f
    change _ × DSt Pt X → Rat at f'
    show (sA gen pub D mk n t.s a).E f ≤ (dA S cor U gen pub D mk n t (.inr a)).E f'
    rcases a with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · rw [(dA_src t).1]; simp only [E_map, sA_pub, E_pure]; exact hf _ _ _ _ (Ext.refl _) ⟨l, h⟩
    · simp only [dA, dealer, E_map, sA_give, E_pure]
      exact h.coin hU fun co l' v' e r m => hf _ _ _ _ e ⟨l', rfl, r.cache, r.unset, r.set, fun _ => m, r.slot⟩
    · by_cases x : g < n ∧ t.s.slot g = none
      · have m : g + 1 ∉ l := fun m => by
          obtain ⟨z, _, _, e1, _⟩ := h.set _ m
          simp only [entry, x.2, Option.map_none] at e1; cases e1
        have u := h.unset _ m
        dsimp only at u
        simp only [dA, dealer, x, and_self, if_true, E_map, E_bind, sA_new]
        refine E_mono _ fun y => le_E hU fun ρ => hf _ _ _ _ (fun k' h' => put_ne _ _ fun e => by rw [e, u.2] at h'; contradiction)
          ⟨_, h.add (z := (mk W, y)) (by simp only [entry, put_self, Option.map_some]) (agree_back S _ ρ)
            (fun g' w e => ?_) .inr fun g' e => ?_⟩
        · cases g' with
          | zero => exact e
          | succ g' =>
            have ne : g' ≠ g := fun k => by subst k; simp only [entry, x.2, Option.map_none] at e; cases e
            simp only [entry, put_ne _ _ ne] at e ⊢; exact e
        · by_cases k : g' = g
          · exact .inl (congrArg _ k)
          · exact .inr (by simpa only [put_ne _ _ k] using e)
      · simp only [dA, dealer, x, if_false, sA_new, E_pure]; exact hf _ _ _ _ (Ext.refl _) ⟨l, h⟩
    · rw [(dA_src t).2]; simp only [E_map, sA_hand]
      split
      · simp only [E_pure]; exact hf _ _ _ _ (Ext.refl _) ⟨l, rfl, h.cache, h.unset, h.set, h.given, h.slot⟩
      · simp only [E_pure]; exact hf _ _ _ _ (Ext.refl _) ⟨l, h⟩
  peek := fun c v s t g j ⟨l, h⟩ hj hg hv G => by
    have m : g ∈ l := Classical.byContradiction fun m => by
      have := (h.unset g m).2
      dsimp only at this; rw [hc, this] at hv; cases hv
    obtain ⟨x, ρ, ρ', e1, e2, e3, e4⟩ := h.set g m
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 hg
    obtain rfl : z = x := Option.some.inj ((h.cache g z ez).symm.trans e1)
    dsimp only at e3
    change _ × DSt Pt X → Rat at G
    show (dA S cor U gen pub D mk n t (.inl (g, j))).E G = _
    have e : S.share (Vis.at K v (g, S.com j)) (c.val 0 g) j = plain S z.2 ρ j := by
      simp only [e4.share hc, hc, Vis.at, e3, Option.getD_some, Cache.val, ez, Option.map_some]
    rw [e]
    cases g with
    | zero =>
      obtain rfl : (pub t.s.k, t.s.k) = z := Option.some.inj e1
      simp only [dA, dealer, hj, if_true, ensure, e2, reduceCtorEq, if_false, E_map, E_pure, Option.getD_some]; rfl
    | succ g =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e1
      simp only [dA, dealer, hj, if_true, E_pure, hw, e2, Option.map_some, Option.getD_some]
end Frm.Dl

namespace Frm.Lss
open Skel Comp Lean.Grind Frm.Arr
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}
/-- **Completeness of openings on the ordinary dealer.** -/
theorem lss_serves_dealer (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (cap : Option Nat) (Z : Src Pt Pb X A C)
    (N : Dl.Born Z.init Z.hon Z.adv) (hc : ∀ i, S.com i = 0) {U : Dist (Nat → X)} (hU : U.mass = 1) :
    Realizes 0 ((fair B Late.whole cap).on Z) (relay S B.cor (fun i r _ e => (i, r, e)) A C)
      (engine (L := L) S B (Dl.dealerG S B.cor U N)) :=
  lss_serves (Dl.dealerDeals B.cor B.x0 Z N hc hU) hQ hL cap
variable {quo : List Pt → List Pt → Prop}
/-- Completeness of delivery by a quorum on Sh. -/
theorem _root_.Frm.Quo.quorum_serves_sh (hQ : Quo.Enough S B quo) (hL : Linear K B) (cap : Option Nat) (Z : Src Pt Pb X A C) :
    Realizes 0 ((fair B quo cap).on Z)
      ((relay S B.cor (fun i r V e => (i, r, V, e)) A C).comp (((reading Pt R X A C).left _ _).right _ _))
      (Quo.engine (L := L) S B quo ((deal S B.cor B.x0).on Z)) :=
  ((Quo.quorum_serves (dealtDeals S B.cor B.x0 Z (mass_pure _)) hQ hL cap).trans
    (((dealt_reading S B.cor B.x0 Z).parL _).under (Quo.parties S B quo))).mono (le_of_eq' (Rat.add_zero 0))
/-- **Completeness of delivery by a quorum on the ordinary dealer.** -/
theorem _root_.Frm.Quo.quorum_serves_dealer (hQ : Quo.Enough S B quo) (hL : Linear K B) (cap : Option Nat) (Z : Src Pt Pb X A C)
    (N : Dl.Born Z.init Z.hon Z.adv) (hc : ∀ i, S.com i = 0) {U : Dist (Nat → X)} (hU : U.mass = 1) :
    Realizes 0 ((fair B quo cap).on Z) (relay S B.cor (fun i r V e => (i, r, V, e)) A C)
      (Quo.engine (L := L) S B quo (Dl.dealerG S B.cor U N)) :=
  Quo.quorum_serves (Dl.dealerDeals B.cor B.x0 Z N hc hU) hQ hL cap
end Frm.Lss
