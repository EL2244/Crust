import Freshet.Dealing.Proof.RealLazy.Read
import Freshet.Dealing.Proof.Tests
/-! # The real deal and take, once the dealer's points are read

When the real table holds an honest deal's reads, the deal's reply and each take of it are fixed: the taker gets the full
holding, and the dealer passes (`honestPasses`). The lazy game's take gives the same. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {A : Mat} {T : Tb G} {κ : Fin G.U} {i : Party G} {ρ : Rec G}
theorem RealHas.knows_lot (h : RealHas A T κ i ρ) (b : Lot G) :
    Knows Point.law T (lot κ i ρ.c b) (G.shape b (ρ.y b).1, (ρ.y b).2) :=
  (Knows.call (h.draw b)).bind (Knows.pure _)
theorem RealHas.knows_sealed (h : RealHas A T κ i ρ) (b : Lot G) :
    Knows Point.law T (sealed A κ i ρ.c b) (ρ.snt.cm b, ρ.snt.bodies b) :=
  (h.knows_lot b).bind ((Knows.call (h.commit b)).bind (Knows.pure' (by simp)))
theorem RealHas.knows_listed (h : RealHas A T κ i ρ) (b : Lot G) :
    Knows Point.law T (listed κ i ρ.c b) (ρ.snt.listed b) := by
  unfold listed
  split_ifs with hb
  · exact Knows.pure' (h.unlisted b hb).symm
  · exact (h.knows_lot b).bind ((Knows.call (h.list b hb)).bind (Knows.pure' (by simp)))
theorem RealHas.knows_holding (h : RealHas A T κ i ρ) (j : Party G) :
    Knows Point.law T (holding κ i ρ.c j) (fullHold ρ.c ρ.y j) :=
  (Knows.each h.knows_lot).bind (Knows.pure _)
theorem RealHas.knows_root (h : RealHas A T κ i ρ) (j : Party G) :
    Knows Point.law T (rootOf κ i (fullHold ρ.c ρ.y j) j (ρ.c.maskAt j)) (ρ.snt.roots j) :=
  (Knows.call (h.salt j)).bind (Knows.call (h.root j))

/-- **The real deal**, once its points are read, sends what the record holds. -/
theorem RealHas.knows_deal {a : Rho × Mat} (h : RealHas a.2 T κ i ρ) {s : State G} (hd : ¬ s.dealt κ i) :
    Knows Point.law T (act s κ i a .deal)
      (some (outOf ρ.snt), { s with dealt := update s.dealt κ (update (s.dealt κ) i True) }) := by
  simp only [act, if_neg hd]
  refine (Knows.call h.coins).bind ((Knows.each h.knows_sealed).bind ((Knows.each h.knows_listed).bind
    ((Knows.each h.knows_holding).bind ((Knows.each h.knows_root).bind ((Knows.call h.header).bind
      ((Knows.call h.weights).bind (Knows.pure' ?_)))))))
  unfold outOf
  congr 3
  · funext j; split_ifs with hj
    · rw [h.held]
    · rfl
  · funext j; split_ifs with hj
    · rw [h.masks]
    · rfl
  · funext j; rw [h.scores]
/-- **The real take** of an honest dealer, once its points are read. -/
theorem RealHas.knows_take (hG : G.Valid) {a : Rho × Mat} (h : RealHas a.2 T κ i ρ) {s : State G} {l : Party G}
    (hc : i ∉ G.C ∧ s.dealt κ i ∧ (s.proc κ l).got i = none) :
    Knows Point.law T (act s κ l a (.take i)) (some (), s.put κ l { s.proc κ l with
      got := update (s.proc κ l).got i (some ((ρ.snt.hd, ρ.snt.scores), ρ.snt.cm, fullHold ρ.c ρ.y l, true)) }) := by
  simp only [act, if_pos hc]
  refine (Knows.call h.coins).bind ((Knows.each h.knows_sealed).bind ((Knows.each h.knows_listed).bind
    ((Knows.each h.knows_holding).bind ((Knows.each h.knows_root).bind ((Knows.call h.header).bind
      ((Knows.call h.weights).bind (Knows.pure' ?_)))))))
  have hp := honestPasses G hG ρ.snt.w ρ.c (fullHold ρ.c ρ.y) ⟨fun b => (G.shape b (ρ.y b).1, (ρ.y b).2), fun _ => rfl⟩ l
  rw [decide_eq_true hp, funext h.scores]

/-- The lazy game's take of an honest dealer. -/
theorem run_take (a : Rho × Mat) (κ : Fin G.U) (l i : Party G) (hi : i ∉ G.C) (t : ET G) :
    run (lazyAct κ a l (.take i)) t = match t.1.sent κ i with
      | some snt => if t.1.s.dealt κ i ∧ (t.1.s.proc κ l).got i = none then
          .pure (some (), { t.1 with s := t.1.s.put κ l { t.1.s.proc κ l with
            got := update (t.1.s.proc κ l).got i (some ((snt.hd, snt.scores), snt.cm, holdingAt κ t.1 i l, true)) } }, t.2)
        else .pure (none, t)
      | none => .pure (none, t) := by
  simp only [lazyAct]
  rw [run_get_bind, if_neg hi]
  cases t.1.sent κ i with
  | none => exact run_pure _ _
  | some snt =>
    dsimp only
    split_ifs
    · rw [run_modify_bind, run_pure]
    · exact run_pure _ _

theorem put_proc (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) (κ' : Fin G.U) (l' : Party G) :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  unfold State.put
  by_cases e : κ' = κ
  · subst e
    by_cases e' : l' = l
    · subst e'; simp
    · simp [update_of_ne e', e']
  · simp [update_of_ne e, e]

/-- **The take of an honest dealer** gives one reply on both sides and keeps the relation. -/
theorem takeStep (hG : G.Valid) (a : Rho × Mat) {W} {u : State G × Tb G} {t : ET G} (κ : Fin G.U) (l i : Party G)
    (h : RelW a.2 W u t) (hi : i ∉ G.C) :
    Cp (fun r r' => Bad r'.2 ∨ (r.1.1 = r'.1 ∧ RelW a.2 W (r.1.2, r.2) r'.2))
      (lawWith orc (act u.1 κ l a (.take i)) u.2) (run (lazyAct κ a l (.take i)) t) := by
  obtain ⟨H, hH⟩ := h.state
  rw [run_take a κ l i hi]
  have got_none : (t.1.s.proc κ l).got i = none ↔ (u.1.proc κ l).got i = none := by
    rw [hH]; show (if i ∉ G.C then _ else _) = none ↔ _; rw [if_pos hi]; simp
  by_cases hc : i ∉ G.C ∧ u.1.dealt κ i ∧ (u.1.proc κ l).got i = none
  · obtain ⟨snt, hs⟩ := Option.ne_none_iff_exists'.1 ((h.dealt κ i).1 hc.2.1)
    obtain ⟨-, e, hR, -⟩ := h.tabs.dealt κ i snt hs
    rw [show lawWith orc _ _ = _ from hR.knows_take hG hc, hs]
    dsimp only
    rw [if_pos ⟨by rw [hH]; exact hc.2.1, got_none.2 hc.2.2⟩]
    refine Coupled.pure (Or.inr ⟨rfl, ?_, ?_, h.dealt, ?_, ?_⟩)
    · exact ⟨h.tabs.pre, h.tabs.shared, fun z hz hp => h.tabs.own z hz fun p => hp (p.mono (Grows.refl _) rfl rfl rfl rfl),
        fun κ i snt e => (h.tabs.dealt κ i snt e).imp_right fun r => r.imp_right fun r => ⟨r.1, ⟨r.2.lot, r.2.seed,
          r.2.master, r.2.rows, r.2.lots, r.2.seeds, r.2.masters, r.2.drawnRows⟩⟩,
        fun κ i hi e => have r := h.tabs.unused κ i hi e
          ⟨r.coins, r.lot, r.seed, r.master, r.rows, r.lots, r.seeds, r.masters, r.drawnRows⟩⟩
    · refine ⟨update H κ (update (H κ) l (update (H κ l) i (holdingAt κ t.1 i l))), ?_⟩
      show t.1.s.put κ l _ = State.reHold (u.1.put κ l _) _
      rw [hH]; unfold State.reHold State.put; dsimp only; congr 1
      funext κ' l'
      by_cases e1 : κ' = κ
      · subst e1
        by_cases e2 : l' = l
        · subst e2
          simp only [update_self, Process.reHold]; congr 1
          funext j
          by_cases e3 : j = i
          · subst e3; simp [hi, e]
          · simp only [update_of_ne e3]
        · simp only [update_self, update_of_ne e2]
      · simp only [update_of_ne e1]
    · refine ⟨fun κ' l' d hd j hj => ?_, fun κ' l' tab ent ht => ?_⟩
      · rw [put_proc] at hd ⊢
        split_ifs at hd ⊢ with e1
        · obtain ⟨rfl, rfl⟩ := e1
          dsimp only
          by_cases e3 : j = i
          · subst e3; simp
          · rw [update_of_ne e3]; exact h.inv.took _ _ d hd j hj
        · exact h.inv.took _ _ d hd j hj
      · have plan : ∀ κ' l', ((u.1.put κ l { u.1.proc κ l with got := update (u.1.proc κ l).got i (some
            (((W κ i).snt.hd, (W κ i).snt.scores), (W κ i).snt.cm, fullHold (W κ i).c (W κ i).y l, true)) }).proc κ' l').plan =
            (u.1.proc κ' l').plan := fun κ' l' => by
          rw [put_proc]; split_ifs with e1
          · obtain ⟨rfl, rfl⟩ := e1; rfl
          · rfl
        have ht' : (u.1.proc κ' l').table = some (tab, ent) := by
          rw [put_proc] at ht; split_ifs at ht with e1
          · obtain ⟨rfl, rfl⟩ := e1; exact ht
          · exact ht
        obtain ⟨π, hπ, he⟩ := h.inv.table κ' l' tab ent ht'
        refine ⟨π, ?_, he⟩
        unfold State.HoldsPlan at hπ ⊢
        simpa only [plan] using hπ
    · intro κ' l' j x hj hx
      rw [put_proc] at hx
      split_ifs at hx with e1
      · obtain ⟨rfl, rfl⟩ := e1
        by_cases e3 : j = i
        · subst e3
          obtain rfl : (_, _, _, _) = x := by simpa using hx
          exact ⟨hc.2.1, rfl⟩
        · exact h.got _ _ j x hj (by simpa only [update_of_ne e3] using hx)
      · exact h.got _ _ j x hj hx
  · have hl : lawWith orc (act u.1 κ l a (.take i)) u.2 = .pure ((none, u.1), u.2) := by
      simp only [act, if_neg hc]; rfl
    rw [hl]
    have no : ¬ (t.1.s.dealt κ i ∧ (t.1.s.proc κ l).got i = none) := fun c =>
      hc ⟨hi, by have := c.1; rwa [hH] at this, got_none.1 c.2⟩
    split
    · rw [if_neg no]; exact Coupled.pure (Or.inr ⟨rfl, h⟩)
    · exact Coupled.pure (Or.inr ⟨rfl, h⟩)
end Freshet.Dealing.RealLazy
