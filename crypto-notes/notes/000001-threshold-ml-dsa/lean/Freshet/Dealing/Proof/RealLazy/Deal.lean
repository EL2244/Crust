import Freshet.Dealing.Proof.RealLazy.DealBase
/-! # The coupling of an honest deal (`DealStep`)

The real dealer's reads and the eager dealer's draws, phase by phase: the coins (`coins_phase`), the salts, the lots, the
commitments, the pads of listed openings, the roots of honest links, and the shared reads at the end. Before the lots,
and again before the commitments, either a point that the deal is about to read is held by the own table, and the eager
state ends bad, or all these points are fresh, and both sides draw them from one law. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {A : Mat} {W : Fin G.U → Party G → Rec G} {T : Tb G} {t : ET G} {κ : Fin G.U} {l : Party G}
theorem op_zero_ne_one : (0 : Op) ≠ 1 := fun e => zero_ne_one (congrFun e 0)

/-- What the eager table holds of the coins `c`. -/
structure HasCoins (κ : Fin G.U) (l : Party G) (c : Coins G) (T' : Tb G) : Prop where
  seed : ∀ b, T' (.list κ l 0 b) = some (c.seed b).1
  master : ∀ h : 0 < G.Λ, T' (.list κ l 1 ⟨0, h⟩) = some c.master.1
  rows : ∃ c', T' (.coins κ l) = some c' ∧ ∀ v k, c'.rows v k 0 = c.rows v k 0
theorem HasCoins.mono {c : Coins G} {T' T'' : Tb G} (h : HasCoins κ l c T') (hg : Grows T' T'') : HasCoins κ l c T'' :=
  ⟨fun b => hg _ _ (h.seed b), fun h0 => hg _ _ (h.master h0), h.rows.imp fun _ hc => ⟨hg _ _ hc.1, hc.2⟩⟩

/-- The eager dealer's master: at its point, or drawn if there is no lot. -/
theorem master_phase (T2 : Tb G) (h : ∀ b, T2 (.list κ l 1 b) = none) :
    ∃ F : Op → Tb G, lawWith orc (if h : 0 < G.Λ then read (.list κ l 1 ⟨0, h⟩) else sample (unif Op) : O G Op) T2 =
      (unif Op).map (fun m => (m, F m)) ∧ ∀ m, (∀ h : 0 < G.Λ, F m (.list κ l 1 ⟨0, h⟩) = some m) ∧
        ∀ y, (∀ b : Lot G, True → y ≠ .list κ l 1 b) → F m y = T2 y := by
  by_cases h0 : 0 < G.Λ
  · refine ⟨fun m => update T2 (.list κ l 1 ⟨0, h0⟩) (some m), ?_, fun m => ⟨fun _ => update_self _ _ _, fun y hy =>
      update_of_ne (hy _ trivial) _ _⟩⟩
    rw [dif_pos h0]; exact law_read_fresh (h _)
  · refine ⟨fun _ => T2, ?_, fun m => ⟨fun h => (h0 h).elim, fun _ _ => rfl⟩⟩
    rw [dif_neg h0]; rfl

/-- **The coins.** -/
theorem coins_phase (h : RelE A W T t) (U : Unused T t κ l) :
    Cp (fun r r' => r.1 = r'.1 ∧ Mid T t κ l (· = .coins κ l) r.2 r'.2 ∧ r.2 (.coins κ l) = some r.1 ∧
        HasCoins κ l r.1 r'.2 ∧ ∀ b, r'.2 (.draw (κ, l, b) 0) = none)
      (lawWith orc (read (.coins κ l)) T) (lawWith orc (eagerCoins κ l) t.2) := by
  have M0 : Mid T t κ l (fun _ => False) T t.2 := ⟨Grows.refl _, Grows.refl _, h.shared, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have ML : ∀ c, Mid T t κ l (· = .coins κ l) (update T (.coins κ l) (some c)) t.2 := fun c =>
    ⟨Grows.update U.coins c, M0.g2, fun z hz => (update_of_ne (show z ≠ .coins κ l by rintro rfl; cases hz) _ _).trans
      (M0.sh z hz), fun z _ hn => update_of_ne hn _ _, M0.k2⟩
  rw [law_read_fresh U.coins, coins_law κ l, PMF.map_bind]
  unfold eagerCoins
  rw [lawWith_seq, law_read_fresh U.rows, PMF.bind_map]
  refine Cp.bind (Coupled.refl _) fun c' _ e => ?_
  subst e
  set T1 : Tb G := update t.2 (.coins κ l) (some c') with hT1
  have T1ne : ∀ y, y ≠ .coins κ l → T1 y = t.2 y := fun y hy => update_of_ne hy _ _
  obtain ⟨Fσ, eσ, hσ⟩ := fresh_each (ν := Point.law) (fun _ : Lot G => True) (fun b => Point.list κ l 0 b) (fun _ v => v)
    (fun _ => unif Op) (fun b => read (.list κ l 0 b)) (fun b T hT => by
      rw [law_read_fresh (hT trivial)]; simp only [if_true]; rfl) (fun b b' _ _ e => by cases e; rfl) T1
    (fun b _ => (T1ne _ (by simp)).trans (U.seed b))
  show Cp _ _ (lawWith orc (_ >>= _) T1)
  rw [lawWith_seq, eσ, PMF.bind_map, PMF.map_bind]
  refine Cp.bind (Coupled.refl _) fun σ _ e => ?_
  subst e
  have f2 : ∀ b, Fσ σ (.list κ l 1 b) = none := fun b =>
    ((hσ σ).2 _ fun b' _ e => op_zero_ne_one (by injection e with _ _ e _; exact e.symm)).trans ((T1ne _ (by simp)).trans (U.master b))
  obtain ⟨Fm, em, hm⟩ := master_phase (κ := κ) (l := l) (Fσ σ) f2
  show Cp _ _ (lawWith orc (_ >>= _) (Fσ σ))
  rw [lawWith_seq, em, PMF.bind_map, PMF.map_bind]
  refine Cp.bind (Coupled.refl _) fun m _ e => ?_
  subst e
  show Cp _ _ (lawWith orc (sample _ >>= _) (Fm m))
  rw [lawWith_sample_seq, PMF.map_comp]
  refine Cp.maps (g := fun x => (merge σ m (fun v k => c'.rows v k 0) x, Fm m)) _ fun x _ => ?_
  have gσ : Grows T1 (Fσ σ) := grows_of_fresh (fun b _ => (T1ne _ (by simp)).trans (U.seed b)) (hσ σ).2
  have gm : Grows (Fσ σ) (Fm m) := grows_of_fresh (fun b _ => f2 b) (hm m).2
  refine ⟨rfl, ?_, update_self (Point.coins κ l) _ T, ⟨fun b => gm _ _ ((hσ σ).1 b trivial), (hm m).1,
    c', gm _ _ (gσ _ _ (update_self _ _ _)), fun _ _ => rfl⟩, fun b => ?_⟩
  · have M1 := (ML (merge σ m (fun v k => c'.rows v k 0) x)).right (n := 1) (P := fun _ => True)
      (z := fun _ => .coins κ l) (F := T1) (fun _ _ => U.rows) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
      fun y hy => T1ne y (hy 0 trivial)
    have M2 := M1.right (fun b _ => (T1ne _ (by simp)).trans (U.seed b)) (fun _ _ => unshared_of_own (by exact trivial))
      (fun _ _ => ⟨rfl, rfl⟩) (hσ σ).2
    exact M2.right (fun b _ => f2 b) (fun _ _ => unshared_of_own (by exact trivial)) (fun _ _ => ⟨rfl, rfl⟩) (hm m).2
  · show Fm m _ = none
    rw [(hm m).2 _ (by simp), (hσ σ).2 _ (by simp), T1ne _ (by simp)]
    exact U.lot b

/-! ## The end of the deal -/
theorem finish_calls (c : Coins G) (salts y o pl rt) : (finish A κ l c salts y o pl rt).Calls Point.unshared 0 := by
  unfold finish
  refine Prog.Calls.bind_le (a := G.N * 0) (b := 0) (Prog.Calls.each fun j => ?_) (fun roots => ?_) (by simp)
  · by_cases hj : j ∈ G.C
    · rw [if_pos hj]
      exact Prog.Calls.call_zero (x := Point.root κ l j _ _ _) (unshared_eq_false.2 ⟨rfl, fun h => h.2 hj⟩) 0
    · rw [if_neg hj]; exact Prog.Calls.pure _ _
  · refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero (unshared_eq_false.2 ⟨rfl, id⟩) 0) (fun hd => ?_) le_rfl
    exact Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero (unshared_eq_false.2 ⟨rfl, id⟩) 0)
      (fun w => Prog.Calls.pure _ _) le_rfl
theorem mem_finish {c : Coins G} {salts y o pl rt} {T1 : Tb G} {r : Sent G × Tb G}
    (hr : r ∈ (lawWith orc (finish A κ l c salts y o pl rt) T1).support) :
    ∃ roots hd w, r.1 = ⟨fun b => (o b).1, bodiesOf A y o, listedOf y pl, roots, fun j => fullHold c y j,
        fun j => c.maskAt j, hd, w, fun j => (fullHold c y j).scores w (c.maskAt j)⟩ ∧
      (∀ j, (j ∈ G.C → r.2 (.root κ l j (salts j) (fullHold c y j) (c.maskAt j)) = some (roots j)) ∧
        (j ∉ G.C → roots j = rt j)) ∧
      r.2 (.header κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl, []) roots) = some hd ∧
      r.2 (.weights κ l hd) = some w := by
  unfold finish at hr
  obtain ⟨x1, h1, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x2, h2, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x3, h3, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  have g2 := grows_run _ _ x2 h2
  have g3 := grows_run _ _ x3 h3
  have k := mem_each_grows (K := fun j v T => (j ∈ G.C → T (.root κ l j (salts j) (fullHold c y j) (c.maskAt j)) = some v) ∧
    (j ∉ G.C → v = rt j)) (fun j v T T' h g => ⟨fun hj => g _ _ (h.1 hj), h.2⟩) (fun j T r hr => by
      by_cases hj : j ∈ G.C
      · rw [if_pos hj] at hr; exact ⟨fun _ => mem_read hr, fun n => (n hj).elim⟩
      · rw [if_neg hj] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨fun n => (hj n).elim, fun _ => rfl⟩) T1 x1 h1
  exact ⟨x1.1, x2.1, x3.1, rfl, fun j => ⟨fun hj => g3 _ _ (g2 _ _ ((k j).1 hj)), (k j).2⟩, g3 _ _ (mem_read h2),
    mem_read h3⟩

/-! ## The deal -/
/-- **An honest deal, coupled.** -/
theorem dealStep : DealStep G := by
  intro A W T t κ l h hl hs
  have U := h.unused κ l hl hs
  have notP : ∀ z : Point G, Hid κ l z ∨ (∃ b op, z = .commit (κ, l, b) op) ∨ (∃ j s x m, z = .root κ l j s x m) →
      ¬ Pending t z := by
    rintro z (hz | ⟨b, op, rfl⟩ | ⟨j, s, x, m, rfl⟩) hp
    · cases z with
      | draw e σ => obtain ⟨κ', i, b⟩ := e; obtain ⟨rfl, rfl⟩ := hz; exact hp.2.1 hs
      | list κ' i m b => obtain ⟨rfl, rfl⟩ := hz; exact hp.2.1 hs
      | coins => exact hp
      | _ => exact hz
    · exact hp.2.1 hs
    · exact hp.2.2.1 hs
  show Cp (Goal A W t κ l) _ _
  unfold prefetch eagerSent
  -- the coins
  rw [lawWith_seq, lawWith_seq]
  refine (coins_phase h U).bind fun r r' ⟨e, M1, hc, HC, hy0⟩ => ?_
  obtain ⟨c, T1⟩ := r; obtain ⟨c0, T1'⟩ := r'
  obtain rfl : c = c0 := e
  dsimp only at M1 hc HC hy0 ⊢
  -- the salts
  rw [lawWith_seq, lawWith_seq]
  have cs : (each G.N fun j => read (.salt κ l j) : O G _).Calls Point.unshared 0 :=
    (Prog.Calls.each (f := fun j => read (.salt κ l j)) (a := 0) fun j =>
      Prog.Calls.call_zero (x := Point.salt κ l j) (unshared_eq_false.2 ⟨rfl, id⟩) 0).mono (by simp)
  have ks : ∀ r ∈ (lawWith orc (each G.N fun j => read (.salt κ l j)) T1).support, ∀ j,
      r.2 (.salt κ l j) = some (r.1 j) :=
    mem_each_grows (f := fun j => read (.salt κ l j))
      (K := fun (j : Party G) (v : Fin 32 → Fin 256) (T : Tb G) => T (.salt κ l j) = some v)
      (fun j v T T' h g => g _ _ h) (fun j T r hr => mem_read hr) T1
  refine ((M1.shared cs).and_left ks).bind fun r r' ⟨⟨e, M2, g1, g1', k1'⟩, hsalt⟩ => ?_
  obtain ⟨salts, T2⟩ := r; obtain ⟨s0, T2'⟩ := r'
  obtain rfl : salts = s0 := e
  dsimp only at M2 g1 g1' k1' hsalt ⊢
  replace hc := g1 _ _ hc
  replace HC := HC.mono g1'
  replace hy0 : ∀ b, T2' (.draw (κ, l, b) 0) = none := fun b => (k1' _ (unshared_of_own (by exact trivial))).trans (hy0 b)
  have hsalt' : ∀ j, T2' (.salt κ l j) = some (salts j) := fun j =>
    (M2.sh _ (unshared_eq_false.2 ⟨rfl, id⟩)).symm.trans (hsalt j)
  -- the first check
  by_cases bad1 : ∃ b, t.1.own (.draw (κ, l, b) (c.seed b).1) ≠ none
  · obtain ⟨b, hb⟩ := bad1; exact goal_of_held h (pend_draw U hl (HC.seed b)) hb _ _
  by_cases bad2 : ∃ b : Lot G, ¬ b.val < G.ks ∧ t.1.own (.list κ l c.master.1 b) ≠ none
  · obtain ⟨b, hb, hb'⟩ := bad2; exact goal_of_held h (pend_list U hl hb HC.master) hb' _ _
  by_cases bad3 : ∃ j x m, j ∉ G.C ∧ t.1.own (.root κ l j (salts j) x m) ≠ none
  · obtain ⟨j, x, m, hj, hb⟩ := bad3; exact goal_of_held h (pend_root U hl hj (hsalt' j)) hb _ _
  push Not at bad1 bad2 bad3
  -- the lots
  have fr3 : ∀ b, True → T2 (.draw (κ, l, b) (c.seed b).1) = none := fun b _ =>
    fresh_of_unheld h M2 (by exact trivial) (by simp) (notP _ (Or.inl ⟨rfl, rfl⟩)) (bad1 b)
  obtain ⟨F3, e3, h3⟩ := fresh_each (ν := Point.law) (fun _ : Lot G => True) (fun b => Point.draw (κ, l, b) (c.seed b).1)
    (fun _ v => v) (fun _ => unif (G.Bits × Op)) (fun b => read (.draw (κ, l, b) (c.seed b).1)) (fun b T hT => by
      rw [law_read_fresh (hT trivial)]; simp only [if_true]; rfl) (fun b b' _ _ e => by simp at e; exact e.1) T2 fr3
  obtain ⟨F3', e3', h3'⟩ := fresh_each (ν := Point.law) (fun _ : Lot G => True) (fun b => Point.draw (κ, l, b) 0)
    (fun _ v => v) (fun _ => unif (G.Bits × Op)) (fun b => read (.draw (κ, l, b) 0)) (fun b T hT => by
      rw [law_read_fresh (hT trivial)]; simp only [if_true]; rfl) (fun b b' _ _ e => by cases e; rfl) T2' fun b _ => hy0 b
  rw [lawWith_seq, lawWith_seq, e3, e3', PMF.bind_map, PMF.bind_map]
  refine Cp.bind (Coupled.refl _) fun y _ e => ?_
  subst e
  have M3 := (M2.left fr3 (fun _ _ => unshared_of_own (by exact trivial)) (h3 y).2).right (fun b _ => hy0 b)
    (fun _ _ => unshared_of_own (by exact trivial)) (fun _ _ => ⟨rfl, rfl⟩) (h3' y).2
  have g3 := grows_of_fresh fr3 (h3 y).2
  have g3' := grows_of_fresh (fun b _ => hy0 b) (h3' y).2
  have hy : ∀ b, F3' y (.draw (κ, l, b) 0) = some (y b) := fun b => (h3' y).1 b trivial
  show Cp _ (lawWith orc (_ >>= _) (F3 y)) (lawWith orc (sample _ >>= _) (F3' y))
  -- the second check
  by_cases bad4 : ∃ b, t.1.own (.commit (κ, l, b) (y b).2) ≠ none
  · obtain ⟨b, hb⟩ := bad4; exact goal_of_held h (pend_commit U hl (hy b)) hb _ _
  push Not at bad4
  -- the commitments
  have fr4 : ∀ b, True → F3 y (.commit (κ, l, b) (y b).2) = none := fun b _ =>
    fresh_of_unheld h M3 (by exact trivial) (by simp) (notP _ (Or.inr (Or.inl ⟨_, _, rfl⟩))) (bad4 b)
  obtain ⟨F4, e4, h4⟩ := fresh_each (ν := Point.law) (fun _ : Lot G => True) (fun b => Point.commit (κ, l, b) (y b).2)
    (fun _ v => v) (fun _ => unif (Dig × RangeKeys.Cover G.toSetting)) (fun b => read (.commit (κ, l, b) (y b).2))
    (fun b T hT => by rw [law_read_fresh (hT trivial)]; simp only [if_true]; rfl)
    (fun b b' _ _ e => by simp at e; exact e.1) (F3 y) fr4
  rw [lawWith_seq, lawWith_sample_seq, e4, PMF.bind_map]
  refine Cp.bind (Coupled.refl _) fun o _ e => ?_
  subst e
  have M4 := M3.left fr4 (fun _ _ => unshared_of_own (by exact trivial)) (h4 o).2
  have g4 := grows_of_fresh fr4 (h4 o).2
  show Cp _ (lawWith orc (_ >>= _) (F4 o)) (lawWith orc (sample _ >>= _) (F3' y))
  -- the pads of listed openings
  have fr5 : ∀ b : Lot G, ¬ b.val < G.ks → F4 o (.list κ l c.master.1 b) = none := fun b hb =>
    fresh_of_unheld h M4 (by exact trivial) (by simp) (notP _ (Or.inl ⟨rfl, rfl⟩)) (bad2 b (not_lt.1 hb))
  obtain ⟨F5, e5, h5⟩ := fresh_each (ν := Point.law) (fun b : Lot G => ¬ b.val < G.ks)
    (fun b => Point.list κ l c.master.1 b) (fun _ v => v) (fun b => if b.val < G.ks then PMF.pure 0 else unif Op)
    (fun b => if b.val < G.ks then pure 0 else read (.list κ l c.master.1 b)) (fun b T hT => by
      by_cases hb : b.val < G.ks
      · simp only [hb, if_true, not_true, if_false, PMF.pure_map]; rfl
      · simp only [hb, if_false, not_false_eq_true, if_true]; exact law_read_fresh (hT hb))
    (fun b b' _ _ e => by cases e; rfl) (F4 o) fr5
  rw [lawWith_seq, lawWith_sample_seq, e5, PMF.bind_map]
  refine Cp.bind (Coupled.refl _) fun pl _ e => ?_
  subst e
  have M5 := M4.left fr5 (fun _ _ => unshared_of_own (by exact trivial)) (h5 pl).2
  have g5 := grows_of_fresh fr5 (h5 pl).2
  show Cp _ (lawWith orc (_ >>= _) (F5 pl)) (lawWith orc (sample _ >>= _) (F3' y))
  -- the roots of honest links
  have fr6 : ∀ j : Party G, j ∉ G.C → F5 pl (.root κ l j (salts j) (fullHold c y j) (c.maskAt j)) = none := fun j hj =>
    fresh_of_unheld h M5 ⟨hl, hj⟩ (by simp) (notP _ (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))) (bad3 j _ _ hj)
  obtain ⟨F6, e6, h6⟩ := fresh_each (ν := Point.law) (fun j : Party G => j ∉ G.C)
    (fun j => Point.root κ l j (salts j) (fullHold c y j) (c.maskAt j)) (fun _ v => v)
    (fun j => if j ∈ G.C then PMF.pure 0 else unif Dig)
    (fun j => if j ∈ G.C then pure 0 else read (.root κ l j (salts j) (fullHold c y j) (c.maskAt j))) (fun j T hT => by
      by_cases hj : j ∈ G.C
      · simp only [hj, if_true, not_true, if_false, PMF.pure_map]; rfl
      · simp only [hj, if_false, not_false_eq_true, if_true]; exact law_read_fresh (hT hj))
    (fun j j' _ _ e => by simp at e; exact e.1) (F5 pl) fr6
  rw [lawWith_seq, lawWith_sample_seq, e6, PMF.bind_map]
  refine Cp.bind (Coupled.refl _) fun rt _ e => ?_
  subst e
  have M6 := M5.left fr6 (fun j hj => unshared_of_own ⟨hl, hj⟩) (h6 rt).2
  have g6 := grows_of_fresh fr6 (h6 rt).2
  show Cp _ (lawWith orc _ (F6 rt)) (lawWith orc _ (F3' y))
  -- the end
  refine ((M6.shared (finish_calls c salts y o pl rt)).and_left fun r hr => mem_finish hr).imp
    fun r r' ⟨⟨e, M7, g7, g7', _⟩, roots, hd, w, er, hroots, hhd, hw⟩ => Or.inr ⟨⟨c, y, salts, r'.1⟩, rfl, ?_⟩
  have HC' := (HC.mono g3').mono g7'
  refine relE_afterDeal h hl hs M7 (fun z hz => ?_) ⟨c, y, salts, r'.1⟩ ?_ (fun b => g7' _ _ (hy b)) HC'.seed HC'.master
    HC'.rows
  · rcases hz with (((rfl | ⟨b, -, rfl⟩) | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (pend_draw U hl (HC'.seed b))
    · exact Or.inr (pend_commit U hl (g7' _ _ (hy b)))
    · exact Or.inr (pend_list U hl hb HC'.master)
    · exact Or.inr (pend_root U hl hj (g7' _ _ (g3' _ _ (hsalt' j))))
  · rw [← e, er]
    refine ⟨g7 _ _ (g6 _ _ (g5 _ _ (g4 _ _ (g3 _ _ hc)))), fun b => g7 _ _ (g6 _ _ (g5 _ _ (g4 _ _ ((h3 y).1 b trivial)))),
      fun b => ?_, fun b hb => ?_, fun b hb => if_pos hb, fun j => g7 _ _ (g6 _ _ (g5 _ _ (g4 _ _ (g3 _ _ (hsalt j))))),
      fun j => ?_, hhd, hw, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [g7 _ _ (g6 _ _ (g5 _ _ ((h4 o).1 b trivial)))]
      simp [bodiesOf]
    · rw [g7 _ _ (g6 _ _ ((h5 pl).1 b hb))]
      simp [listedOf, hb]
    · by_cases hj : j ∈ G.C
      · exact (hroots j).1 hj
      · exact (g7 _ _ ((h6 rt).1 j hj)).trans (congrArg some ((hroots j).2 hj).symm)
end Freshet.Dealing.RealLazy
