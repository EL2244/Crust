import Frm.KeyReshC
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C K : Type} [CommRing K] [Mod K X] [Mod K O]
attribute [local irreducible] Dist.bind

def Rel (e : Code K X O) (p : Pb) (nw : Pt → Bool) {σ : Type} (a : (Pt → Option (Pb × X)) × LoSt Pt Pb L X O σ)
    (b : RS Pt Pb L X O × HiSt Pt Pb L X O σ) : Prop :=
  Core e p nw a.1 a.2.1.1 a.2.1.2.1 a.2.2 b.1 b.2.1 b.2.2.1.1 ∧ LogEq K nw a.2.1.1.log b.1 b.2.1.log ∧
    b.2.2.1.2 = b.1.got ∧ a.2.1.2.2 = b.2.2.2
theorem logEq_of {nw : Pt → Bool} {l} {s : RS Pt Pb L X O} {I} (h : s.log = l) (h' : s.seen = I.length) : LogEq K nw l s I :=
  ⟨Nat.le_of_eq h', by rw [h', Nat.sub_self, List.take_zero, ← h]; rfl⟩

theorem core0 (e : Code K X O) (p : Pb) (nw : Pt → Bool) : Core (L := L) e p nw (fun _ => none) ⟨fun _ => none, [], []⟩ (none, []) [] {}
    ⟨fun _ => none, [], []⟩ (fun _ => none) :=
  ⟨⟨rfl, fun x => (nomatch x), fun _ _ => rfl⟩, rfl, fun _ => rfl, fun _ x => (nomatch x), rfl, rfl, fun _ x => (nomatch x),
    fun _ _ => rfl, fun _ x => (nomatch x), rfl, fun _ _ => ⟨fun x => (nomatch x), fun x => (nomatch x)⟩, fun _ x => (nomatch x),
    fun _ x => (nomatch x), fun _ x => (nomatch x)⟩

theorem reshare_realizes (e : Code K X O) {D : Dist X} (hD : Flip K D) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop)
    (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false) (S : Src Pt Pb X A C) :
    Realizes 0 (withResh (L := L) e cor nw Q ((box (linBox K cor Q)).on ((masked D p).on S))) (simResh e D cor nw Q A C)
      ((box (linBox K cor Q)).on ((moved nw).on S)) := by
  refine Le.of_sim (Rel e p nw) (fun f f' hf _ => ?_) ?_ ?_
  · refine le2 ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map2 _ _ _ _).trans (E_congr _ fun _ =>
      (E_map _ _ _).trans (E_pure _ _))))) ((E_map2 _ _ _ _).trans (E_map _ _ _)) ?_
    exact E_mono _ fun s => hf (fun _ => none, ((⟨fun _ => none, [], []⟩, ((none, []), s)), []))
      ({}, (⟨fun _ => none, [], []⟩, ((fun _ => none, []), s))) ⟨core0 e p nw, ⟨Nat.le_refl _, rfl⟩, rfl, rfl⟩
  · rintro ⟨ps, ⟨bl, mk, b⟩, tg⟩ ⟨s, bi, ⟨m, got⟩, b'⟩ q ⟨h, hl, hg, hb⟩ f f' hf _
    dsimp only at h hl hg hb; subst hg hb
    refine le2 ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (lo_inL D p cor Q S _ _ _ _))) (E_map _ _ _) ?_
    exact hon_step D cor Q S h hl b q _ _ fun a bl' bi' m' b' h' hl' => hf _ _ _ ⟨h', hl', rfl, rfl⟩
  · rintro ⟨ps, ⟨bl, mk, b⟩, tg⟩ ⟨s0, bi, ⟨m, got⟩, b'⟩ q ⟨h0, hl0, hg, hb⟩ f f' hf _
    dsimp only at h0 hl0 hg hb; subst hg hb
    have h : Core e p nw ps bl mk tg (s0.sync K nw bi.log) bi m := { h0 with }
    have hl : (s0.sync K nw bi.log).log = bl.log := hl0.2.symm
    have hs : (s0.sync K nw bi.log).seen = bi.log.length := rfl
    have hg : s0.got = (s0.sync K nw bi.log).got := rfl
    refine le2 rfl (b' := ((simStep e D cor nw Q (s0.sync K nw bi.log) q).run (hiA K cor nw Q S) (bi, ((m, s0.got), b))).E
      fun r => f' (r.1.1, (r.1.2, r.2))) ((E_wrap _ _ _ _ _ _).trans ((E_run_bind _ _ _ _ _).trans
      ((adv_net _ ((moved nw).on S) _ _ _).trans (box_log (linBox K cor Q) (hiH nw S) bi _ _)))) ?_
    rw [hg]
    generalize s0.sync K nw bi.log = s at h hl hs
    have same : ∀ a, f (a, (ps, ((bl, (mk, b)), tg))) ≤ f' (a, (s, (bi, ((m, s.got), b)))) :=
      fun a => hf _ _ _ ⟨h, logEq_of hl hs, rfl, rfl⟩
    rcases q with ⟨i, a⟩ | (((_ | ⟨i, r⟩) | i | a) | _)
    · refine le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) rfl ?_
      by_cases hi : cor i = true
      · refine le2 ((E_yes hi _ _ _ _ _).trans (E_ret _ _ _ _)) ?_ (same _)
        cases a <;> exact E_no (fun x => by rw [hi] at x; exact nomatch x.1) _ _ _ _ _
      · refine le2 ((show _ = _ by simp only [reshare]; rw [if_neg hi]).trans (E_run_map _ _ _ _ _)) rfl ?_
        exact act_step D p cor nw Q S hD hQ h hl hs b i (by simpa using hi) a _ _ fun x u bl' mk' tg' s' m' b' h' hl' hs' =>
          hf _ _ _ ⟨h', logEq_of hl' hs', rfl, rfl⟩
    · refine le2 ((E_map2 _ _ _ _).trans ((E_map _ _ _).trans (box_log (linBox K cor Q) (loH D p S) bl _ _))) (E_ret _ _ _ _) ?_
      dsimp only; rw [hl]; exact same _
    · refine le2 ((E_map2 _ _ _ _).trans ((E_map _ _ _).trans (box_allow (linBox K cor Q) (loH D p S) bl _ i r _))) rfl ?_
      simp only [simStep]; rw [hl]
      by_cases c : bl.Asked i r ∧ ∀ j ∈ r.W, cor j = false → bl.Asked j r
      case neg => exact le2 (if_neg c) (E_no c _ _ _ _ _) (same _)
      refine le2 (if_pos c) ((E_yes c _ _ _ _ _).trans (E_run_map _ _ _ _ _)) ?_
      obtain ⟨v, hv⟩ := c.1
      cases x : r.lab with
      | none =>
        refine le2 rfl (E_ret _ _ _ _) (hf _ _ _ ⟨{ h with
          al := congrArg _ h.al
          alI := fun j r' => (h.alI j r').trans ⟨List.mem_cons_of_mem _, fun z => (List.mem_cons.1 z).resolve_left fun y => by
            cases y; cases x⟩
          alL := fun y hy => (List.mem_cons.1 hy).elim (fun z => by cases z; exact c.1) (h.alL y) }, by exact logEq_of rfl hs, rfl, rfl⟩)
      | some r' =>
        obtain ⟨er, ai⟩ := (h.logL _ hv).1 r' x
        dsimp only at er ai
        refine le2 rfl ((E_run_map _ _ _ _ _).trans ((adv_net _ ((moved nw).on S) _ _ _).trans
          ((box_allow (linBox K cor Q) (hiH nw S) bi _ i r' _).trans (if_pos ⟨ai, fun j hj hc => ?_⟩)))) (hf _ _ _ ⟨{ h with
          al := congrArg _ h.al
          alI := fun j r2 => ⟨fun z => (List.mem_cons.1 z).elim (fun y => by cases y; rw [er]; exact List.mem_cons_self)
              fun y => List.mem_cons_of_mem _ ((h.alI j r2).1 y),
            fun z => (List.mem_cons.1 z).elim (fun y => by
              have y1 : j = i := congrArg Prod.fst y
              have y2 : some r2 = r.lab := congrArg (fun z => z.2.lab) y
              rw [x] at y2; cases y2; rw [y1]; exact List.mem_cons_self) fun y => List.mem_cons_of_mem _ ((h.alI j r2).2 y)⟩
          alL := fun y hy => (List.mem_cons.1 hy).elim (fun z => by cases z; exact c.1) (h.alL y) }, by exact logEq_of rfl hs, rfl, rfl⟩)
        obtain ⟨w, hw⟩ := c.2 j (by rw [er]; exact hj) hc
        exact ((h.logL _ hw).1 r' x).2
    · refine le2 ((E_map2 _ _ _ _).trans ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)))) (E_ret _ _ _ _) ?_
      exact hf _ _ _ ⟨{ h with
        held := congrArg _ h.held
        got := fun j hj => let ⟨u, v, w⟩ := h.got j hj; ⟨u, List.mem_cons_of_mem _ v, w⟩ }, logEq_of hl hs, rfl, rfl⟩
    · refine le2 ((E_map2 _ _ _ _).trans (E_map2 _ _ _ _)) ((E_run_map _ _ _ _ _).trans ((adv_inR _ ((moved nw).on S) _ _ _ _).trans
        (adv_src _ S a _ _ _))) (E_mono _ fun r => ?_)
      exact hf _ _ _ ⟨h, logEq_of hl hs, rfl, rfl⟩
    · refine le2 ((E_map2 _ _ _ _).trans (E_pure _ _)) (E_ret _ _ _ _) ?_
      dsimp only; rw [← h.tg]; exact same _

end Frm.Key
