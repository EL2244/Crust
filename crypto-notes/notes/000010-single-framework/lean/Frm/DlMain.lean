import Frm.DlInv
namespace Frm.Dl
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss Frm.Std
variable {Pt R K Pb X : Type} [CommRing K] [Mod K X] {S : Par Pt R K} {cor : Pt → Bool} {U : Dist (Nat → X)} {gen : Dist X}
  {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat}
theorem dA_src (t : DSt Pt X) : dA S cor U gen pub D mk n t (.inr .pub) = (sA gen pub D mk n t.s .pub).map (fun r => (.inr r.1, ⟨r.2, t.co⟩)) ∧
    ∀ g i, dA S cor U gen pub D mk n t (.inr (.hand g i)) = (sA gen pub D mk n t.s (.hand g i)).map fun r => (.inr r.1, ⟨r.2, t.co⟩) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem sim_adv (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hU : Fair S U) {t : DSt Pt X} {l c v} (h : Rel S pub mk t (l, (c, v), t.s)) (q)
    (f : (Option (R → X) ⊕ (Pb ⊕ Bool)) × DSt Pt X → Rat) (f' : (Option (R → X) ⊕ (Pb ⊕ Bool)) × IS Pt Pb X → Rat)
    (hf : ∀ a t u, Rel S pub mk t u → f (a, t) ≤ f' (a, u)) :
    (dA S cor U gen pub D mk n t q).E f ≤ (wrap (st' cor U) (ad S cor gen pub D mk n) (l, (c, v), t.s) q).E f' := by
  rcases q with ⟨_ | g, j⟩ | (_ | i | ⟨g, W⟩ | ⟨g, i⟩)
  · by_cases hj : cor j = true
    · simp only [dA, st', dealer, simD, wrap, hj, if_true, E_map, E_run_bind, Prog.run, E_bind, E_pure]
      refine ensure_key hU h _ _ fun co l' v' r m => ?_
      obtain ⟨z, ρ, ρ', e1, e2, e3, e4⟩ := r.set 0 m
      obtain rfl : (pub t.s.k, t.s.k) = z := Option.some.inj e1
      dsimp only at e2 e3 e4 ⊢
      rw [ad_peek hc hj e3, e2, Option.getD_some, e4.peek hc hS hj]
      exact hf _ _ _ r
    · simp only [dA, st', dealer, simD, wrap, hj, if_false, E_map, Prog.run, E_pure, Bool.false_eq_true]; exact hf _ _ _ h
  · by_cases x : cor j = true ∧ g + 1 ∈ l
    · obtain ⟨z, ρ, ρ', e1, e2, e3, e4⟩ := h.set _ x.2
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e1
      dsimp only at e3 e4
      simp only [dA, st', dealer, simD, wrap, x, and_self, if_true, E_map, Prog.run, E_bind, E_pure, hw, Option.map_some, e2, Option.getD_some]
      rw [ad_peek hc x.1 e3, e4.peek hc hS x.1]
      exact hf _ _ _ h
    · have y : (if cor j = true then (t.s.slot g).map fun z => plain S z.2 ((t.co (g + 1)).getD fun _ => 0) j else none) = none := by
        split
        · rename_i hj
          cases e : t.s.slot g with
          | none => rfl
          | some z => exact absurd ⟨hj, h.slot g (by rw [e]; rfl)⟩ x
        · rfl
      simp only [dA, st', dealer, simD, wrap, x, if_false, E_map, Prog.run, E_pure, y]; exact hf _ _ _ h
  · rw [(dA_src t).1]; simp only [st', simD, wrap, E_map, Prog.run, E_bind, E_pure, ad_src, sA_pub]; exact hf _ _ _ h
  · simp only [dA, st', dealer, simD, wrap, E_map, E_run_bind, Prog.run, E_bind, E_pure]
    refine ensure_key hU h _ _ fun co l' v' r m => ?_
    simp only [ad_src, sA_pub, sA_give, sA_new, sA_hand, E_pure]
    exact hf _ _ _ ⟨rfl, r.cache, r.unset, r.set, fun _ => m, r.slot⟩
  · by_cases x : g < n ∧ t.s.slot g = none
    · have m : g + 1 ∉ l := fun m => by
        obtain ⟨z, _, _, e1, _⟩ := h.set _ m
        simp only [entry, x.2, Option.map_none] at e1; cases e1
      have u := h.unset _ m
      simp only [dA, st', dealer, simD, wrap, x, and_self, if_true, E_map, Prog.run, E_bind, E_pure, ad_src, sA_pub, sA_give, sA_new, sA_hand, E_run_map, setUp, m, if_false]
      refine E_mono _ fun y => ?_
      rw [hU y]
      refine E_mono _ fun ρ => ?_
      rw [ad_set u.2]
      refine hf _ _ _ (h.add (z := (mk W, y)) (by simp only [entry, put_self, Option.map_some]) (agree_shift S _ ρ)
        (fun g' w e => ?_) .inr fun g' e => ?_)
      · cases g' with
        | zero => exact e
        | succ g' =>
          have ne : g' ≠ g := fun k => by subst k; simp only [entry, x.2, Option.map_none] at e; cases e
          simp only [entry, put_ne _ _ ne] at e ⊢; exact e
      · by_cases k : g' = g
        · exact .inl (congrArg _ k)
        · exact .inr (by simpa only [put_ne _ _ k] using e)
    · simp only [dA, st', dealer, simD, wrap, x, if_false, E_map, Prog.run, E_bind, E_pure, ad_src, sA_pub, sA_give, sA_new, sA_hand]; exact hf _ _ _ h
  · rw [(dA_src t).2]; simp only [st', simD, wrap, E_map, Prog.run, E_bind, E_pure, ad_src, sA_hand]
    split
    · simp only [E_pure]; exact hf _ _ _ ⟨rfl, h.cache, h.unset, h.set, h.given, h.slot⟩
    · simp only [E_pure]; exact hf _ _ _ h

/-- **The dealer realizes the dealing**, for one committee. -/
theorem dealer_realizes (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hU : Fair S U) :
    Realizes 0 (dealer S cor U gen pub D mk n) (simD cor U) ((deal S cor 0).on (stdSrc gen pub D mk n)) := by
  refine Le.of_sim (R := dealer S cor U gen pub D mk n) (R' := (simD cor U).on ((deal S cor 0).on (stdSrc gen pub D mk n)))
    (Rel S pub mk) (fun f f' hf _ => ?_) (fun t u q h f f' hf _ => ?_) fun t u q h f f' hf _ => ?_
  · have i0 : ∀ G : SSt Pt X → Rat, (stdSrc gen pub D mk n).init.E G = gen.E fun k => G { k := k } := fun G => E_map _ gen G
    refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (i0 _))) (Rat.le_trans ?_
      (le_of_eq' ((E_map _ _ _).trans ((E_map _ _ _).trans (i0 _))).symm))
    exact E_mono gen fun k => hf _ _ ⟨rfl, nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, fun x => absurd rfl x, nofun⟩
  · obtain ⟨l, ⟨c, v⟩, s⟩ := u
    obtain rfl : t.s = s := h.src
    exact sim_hon hc h q.1 q.2 f f' hf
  · obtain ⟨l, ⟨c, v⟩, s⟩ := u
    obtain rfl : t.s = s := h.src
    have e : ((deal S cor 0).on (stdSrc gen pub D mk n)).adv = ad S cor gen pub D mk n := on_adv _ _
    exact Rat.le_trans (sim_adv hc hS hU h q f f' hf) (le_of_eq' (by rw [← e]; rfl))

end Frm.Dl
