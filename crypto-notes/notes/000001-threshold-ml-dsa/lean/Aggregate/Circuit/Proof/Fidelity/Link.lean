import Aggregate.Circuit.Proof.Fidelity.Tree
import Aggregate.Circuit.Statement.Fidelity.LinkMeaning
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset hiding toList
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem eqv_ag {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) : eqv n p = eqv n q := by
  funext j; exact prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem ag_cat {m n : ℕ} {a b : ℕ → E} {c d : Pt R} (h : Ag φ σ m a c) (h' : Ag φ σ (n - m) b d) :
    Ag φ σ n (XLink.cat m a b) (cat m c d) := fun k hk => by
  simp only [XLink.cat, cat]; split_ifs
  · exact h k (by omega)
  · exact h' _ (by omega)

theorem ag_frm {m n N : ℕ} {a : ℕ → E} {c : Pt R} (h : Ag φ σ N a c) (e : m + n ≤ N) :
    Ag φ σ n (XLink.frm m a) (frm m c) := fun k hk => h _ (by omega)

theorem at_toList {n k : ℕ} (p : Pt R) (h : k < n) : at' φ σ (toList n p) k = Walk.val φ σ (p k) := by
  simp [at', pv, ofList, toList, List.getD_eq_getElem?_getD, h]

theorem agree_toList {n : ℕ} {p : ℕ → E} {q : Pt R} (h : Ag φ σ n p q) : Agree φ σ n p (toList n q) :=
  ⟨by simp [toList], fun k hk => by rw [at_toList q hk, h k hk]⟩

theorem toList_snoc (n : ℕ) (p : Pt R) (x : Lc R) :
    toList n p ++ [x] = toList (n + 1) (cat n p fun _ => x) := by
  simp only [toList, List.range_succ, List.map_append, List.map_cons, List.map_nil, cat, lt_irrefl,
    if_false]
  congr 1
  exact List.map_congr_left fun k hk => by simp [cat, List.mem_range.1 hk]

theorem order_lt {n i : ℕ} (h : 6 ≤ n) (hi : i < n + 2) : botOrder n i < n + 2 := by
  unfold botOrder; split_ifs <;> omega

theorem back_lt {n i : ℕ} (h : 6 ≤ n) (hi : i < n + 2) : botBack n i < n + 2 := by
  unfold botBack; split_ifs <;> omega

variable [Fintype E] (H : Steps X σ)
include H

theorem leads_bases (n : ℕ) (hn : 6 ≤ n) (rb tp rt : Pt R) (dv : Lc R) :
    Leads X σ (bases X.O n rb tp rt dv)
      (fun i : (ℕ → E) × (ℕ → E) × (ℕ → E) × E => Ag φ σ 4 i.1 rb ∧ Ag φ σ (n + 6) i.2.1 tp ∧
        Ag φ σ (n + 6) i.2.2.1 rt ∧ i.2.2.2 = Walk.val φ σ dv)
      (fun i => XLink.bases n i.1 i.2.1 i.2.2.1 i.2.2.2) (basesS X φ n)
      fun o s => Ag φ σ (n + 2) s.1 o.1 ∧ s.2 = (Walk.val φ σ o.2.1, Walk.val φ σ o.2.2.1, Walk.val φ σ o.2.2.2) := by
  refine monoT (bindT (liftT (v_merged (φ := φ) n tp rt dv)) fun st =>
    bindT (leads_eqRoundsD (φ := φ) H 4 (n + 2) (n + 2) st le_rfl) fun s => bindT (t_readEs H 4) fun x =>
    bindT (liftT (v_tableRows (φ := φ) rb x s.1)) fun _ => bindT (t_chals H 2) fun nu =>
    bindT (t_readEs H 2) fun gk => bindT (liftT (v_mle4 (φ := φ) x nu)) fun xv =>
    bindT (liftT (v_sides (φ := φ) (s.2 n) (gk.getD 0 []) (s.2 (4 + (n - 6))) (s.2 (4 + (n - 5)))
      (gk.getD 1 []) xv)) fun _ => pureT _) ?_
  rintro - m _ _ ⟨st, _, ⟨hm, rfl⟩, s, m₁, r1, x, m₂, ⟨hx, r2⟩, _, _, ⟨ht, rfl⟩, nu, m₃, ⟨hnu, r3⟩,
    gk, m₄, ⟨hgk, r4⟩, xv, _, ⟨hv, rfl⟩, _, _, ⟨hs, rfl⟩, rfl, rfl⟩ ⟨rb', tp', rt', _⟩ ⟨h1, h2, h3, rfl⟩
  obtain ⟨p1, p2⟩ := hm tp' rt' h2 h3
  obtain ⟨s', q1, q2⟩ := r1 _ p2
  refine ⟨_, chk p1 (runs_bind q1 (r2.runs hx (chk ?_ (r3.runs hnu (r4.runs hgk
    (chk ?_ (runs_ret rfl))))))), ?_, ?_⟩
  · rw [q2.1, ← ht]
    exact prod_congr rfl fun b _ => by rw [← h1 b b.2]; rfl
  · rw [point_vec hnu]
    simp only [XLink.frm, q2.2 n (by omega), q2.2 (4 + (n - 6)) (by omega), q2.2 (4 + (n - 5)) (by omega)]
    exact (hv hx hnu).symm.trans hs
  · rw [point_vec hnu]
    exact ag_cat (ag_pv _ _) (q2.2.mono (by omega))
  · rw [q2.2 (n + 1) (by omega)]; rfl

def TailAt (φ : R →ₐ[K] E) (σ : ℕ → K) (n : ℕ) (g : Inner.Group) (o : Tail R) (s : XLink.Tail E) : Prop :=
  ∃ row bit word gp : ℕ → E, Ag φ σ 14 row o.row ∧ Ag φ σ 6 bit o.bit ∧ Ag φ σ (n + 2) word o.word ∧
    Ag φ σ (n + 2) gp o.gPt ∧ s = ⟨XLink.onBlockL row bit word (Walk.val φ σ o.vL),
      XLink.onC2 n g row bit word (word (n + 1)) (Walk.val φ σ o.vK), gp, gp, Walk.val φ σ o.half,
      Walk.val φ σ o.gVal, Walk.val φ σ o.gkVal⟩

theorem t_roots (n : ℕ) (hn : 6 ≤ n) (g : Inner.Group) (u pp : Pt R) (y p : Lc R) :
    SpecT X σ (roots X.O n u pp y p) fun m o m' => ∃ s,
      Runs X (XLink.roots n g (pv φ σ u) (pv φ σ pp) (Walk.val φ σ y) (Walk.val φ σ p)) (rootsS X φ n) m s m' ∧
        TailAt φ σ n g o s := by
  refine monoT (bindT (leads_dense (φ := φ) H 10 6 n _ (by omega)) fun l =>
    bindT (leads_bot (φ := φ) H 10 (n + 2) _ (by omega) (by omega)) fun o => bindT (t_readEs H 2) fun v =>
    bindT H.boundary fun _ => bindT (liftT (v_sides (φ := φ) _ (v.getD 0 []) _ _ (v.getD 1 []) o.value))
    fun _ => bindT (leads_bases (φ := φ) H n hn _ _ _ o.dv) fun t => pureT _) ?_
  rintro - m _ _ ⟨l, m₁, r1, o, m₂, r2, v, m₃, ⟨hv, r3⟩, _, _, rfl, _, _, ⟨hs, rfl⟩, t, m₅, r5, rfl, rfl⟩
  obtain ⟨l', q1, a1⟩ := r1 (Walk.val φ σ p, XLink.cat 6 (pv φ σ u) (XLink.cat 9 (pv φ σ pp) fun _ => Walk.val φ σ y))
    ⟨rfl, ag_cat (ag_pv _ _) (ag_cat (n := 10) (ag_pv _ _) fun _ _ => rfl)⟩
  obtain ⟨o', q2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := r2
    (l'.1, XLink.cat 14 l'.2 fun i => l'.2 (14 + XLink.botOrder n i))
    ⟨a1.1, ag_cat (m := 14) (n := 10 + 4 + (n + 2)) (a1.2.mono (by omega)) fun i hi =>
      a1.2 _ (by have := order_lt (i := i) hn (by omega); change 14 + botOrder n i < _; omega)⟩
  have hw : Ag φ σ (n + 2) (fun k => o'.word (XLink.botBack n k)) fun k => o.word (botBack n k) :=
    fun k hk => b2 _ (back_lt hn hk)
  have ht : ∀ {a : ℕ → E} {b : Pt R}, Ag φ σ (n + 2 + 4) a b → Ag φ σ (n + 6)
      (XLink.cat 4 a fun k => a (4 + XLink.botBack n k)) (cat 4 b fun k => b (4 + botBack n k)) :=
    fun h => ag_cat (h.mono (by omega)) fun k hk =>
      h _ (by have := back_lt (i := k) hn (by omega); change 4 + botBack n k < _; omega)
  obtain ⟨t', q5, c1, c2⟩ := r5 (o'.rb, _, _, o'.dv) ⟨b5, ht b6, ht b7, b8⟩
  refine ⟨_, runs_bind q1 (runs_bind q2 (r3.runsClosed hv (chk ?_ (runs_map q5 rfl)))),
    _, _, _, t'.1, ag_cat (m := 10) b1 (ag_frm hw (by omega)), b3, hw, c1, ?_⟩
  · rw [b4, hs]
    simp only [← hw n (by omega), ← hw (n - 6) (by omega), ← hw (n - 5) (by omega)]
    rfl
  · rw [c2]; rfl

omit H [Fintype E] in
theorem at_cons (x : Lc R) (l : List (Lc R)) (k : ℕ) : at' φ σ (x :: l) (k + 1) = at' φ σ l k := rfl

theorem leads_xlink (P : Paths.RoundClaims X σ) (n : ℕ) (g : Inner.Group) (xi : List (Lc R)) (ll nl : Lc R)
    (hn : 6 ≤ n) :
    Leads X σ (verify X.O n xi ll nl)
      (fun i : (ℕ → E) × E × E => Ag φ σ 12 i.1 (ofList xi) ∧ i.2 = (Walk.val φ σ ll, Walk.val φ σ nl))
      (fun i => XLink.xlink n g i.1 i.2.1 i.2.2) (xlinkS X φ n) (Leaves φ σ n g) := by
  refine monoT (bindT (liftT (spec_need _)) fun _ => bindT (t_chal H) fun om =>
    bindT (liftT (v_mulAdd (φ := φ) om (add X.O ll nl) ll)) fun v =>
    bindT (leads_dense (φ := φ) H 6 7 5 _ (by omega)) fun l => bindT (t_readSlots H) fun y0 =>
    bindT (t_chal H) fun gg => bindT (t_chal H) fun h => bindT (liftT (v_horner (φ := φ) gg h y0)) fun claim =>
    bindT (t_plainRounds (φ := φ) H 27 claim) fun s => bindT (t_readE H) fun p => bindT (t_readE H) fun av =>
    bindT H.boundary fun _ => bindT (liftT (v_twist (φ := φ) P gg h y0 _ _ _ _ l.1 s.1 p av)) fun _ =>
    bindT (t_roots (φ := φ) H n hn g _ _ _ p) fun t => pureT _) ?_
  rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, om, m₁, r1, v, _, ⟨hv, rfl⟩, l, m₂, r2, y0, m₃, ⟨hy, r3⟩, gg, m₄, r4,
    h, m₅, r5, claim, _, ⟨hc, rfl⟩, s, m₆, r6, p, m₇, r7, av, m₈, r8, _, _, rfl, _, _, ⟨hw, rfl⟩,
    t, m₉, ⟨t', r9, row, bit, word, gp, a1, a2, a3, a4, rfl⟩, rfl, rfl⟩ ⟨xi', _, _⟩ ⟨hx, ⟨⟩⟩
  obtain ⟨l', q2, b⟩ := r2 (Walk.val φ σ ll + Walk.val φ σ om * (Walk.val φ σ ll + Walk.val φ σ nl),
      XLink.cat 10 xi' (XLink.cat 1 (fun _ => Walk.val φ σ om) (XLink.frm 10 xi')))
    ⟨by rw [hv, val_add, add_comm], ag_cat (Ag.mono hx (by omega))
      (ag_cat (n := 3) (fun _ _ => rfl) (ag_frm hx (by omega)))⟩
  obtain ⟨w1, w2⟩ := hw hy
  have e1 : eqv 5 (XLink.frm 6 l'.2) = eqv 5 (pv φ σ (frm 6 l.2)) := eqv_ag (ag_frm b.2 (by omega))
  have e2 : Ag φ σ 13 (XLink.cat 6 l'.2 (XLink.frm 11 l'.2)) (cat 6 l.2 (frm 11 l.2)) :=
    ag_cat (b.2.mono (by omega)) (ag_frm b.2 (by omega))
  have p1 : ∀ (c : ℕ → Prop) [DecidablePred c] (f g : ℕ → ℕ),
      pv φ σ (fun k => if c k then s.2 (f k) else s.2 (g k)) =
        fun k => if c k then pv φ σ s.2 (f k) else pv φ σ s.2 (g k) := fun c _ f g => by
    funext k; simp only [pv]; split_ifs <;> rfl
  rw [hc] at r6
  rw [p1, p1] at r9
  rw [p1] at w2
  refine ⟨_, r1.runs rfl (runs_bind q2 (r3.runs hy (chk ?_ ((r4.append r5).runs rfl (runs_bind
    (by rw [point_vec hy]; exact r6) ((r7.append r8).runsClosed rfl (chk ?_ (runs_map r9 rfl)))))))), ?_⟩
  · rw [b.1, e1]; exact w1
  · refine w2.trans ?_
    congr 2
    exact sum_congr rfl fun o _ => by
      congr 1
      exact prod_congr rfl fun k hk => by rw [e2 k (mem_range.1 hk)]; rfl
  refine ⟨⟨agree_toList (ag_cat (ag_frm a2 (by omega)) (a3.mono (by omega))), by simp [toList],
    by simp [toList], fun b w => ?_, rfl⟩, ⟨by simp [toList], by simp [toList], by simp [toList],
    eqv_ag fun k _ => ?_, eqv_ag fun k hk => ?_, ⟨by simp [toList]; omega, fun k hk => ?_⟩, rfl⟩,
    ⟨rfl, agree_toList fun k _ => ?_, agree_toList fun k _ => ?_, rfl⟩, ?_, ?_, rfl, rfl⟩
  · rw [← eqv_ag (agree_toList (ag_cat (m := 2) (n := 6) (ag_frm a1 (by omega)) (a1.mono (by omega)))).2,
      ← eqv_ag (agree_toList (ag_cat (m := 2) (n := 10) (ag_frm a1 (by omega))
        (ag_cat (m := 2) (a2.mono (by omega)) (ag_frm a1 (by omega))))).2]
    rfl
  · simp only [XLink.cat, XLink.frm, at', pv, ofList, toList, List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.getElem?_map]
    split_ifs with h
    · rw [a1 _ (by omega), List.getElem?_range (by omega)]; simp [frm, add_assoc]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp
  · rw [at_toList _ (by omega), a2 k hk]; simp [cat, hk]
  · cases k with
    | zero => exact a3 _ (by omega)
    | succ k =>
      rw [at_cons]
      simp only [XLink.onC2, XLink.cat, at', pv, ofList, toList, List.getD_eq_getElem?_getD,
        List.getElem?_append, List.length_append, List.length_drop, List.length_map, List.length_range,
        List.getElem?_drop, List.getElem?_map, Nat.add_sub_cancel, show ¬ k + 1 < 1 by omega, if_false]
      split_ifs with h1 h2 h3
      all_goals try omega
      · rw [a3 _ (by omega), List.getElem?_range (by omega)]; simp [cat]
      · rw [a1 _ (by omega), List.getElem?_range (by omega)]; simp
      · rw [a1 _ (by omega), List.getElem?_range (by omega)]
        simp only [frm, Option.map_some, Option.getD_some]; congr 2; omega
  · simp only [XLink.cat, XLink.frm, cat, frm]; split_ifs <;> rfl
  · dsimp only; split_ifs <;> rfl
  · rw [toList_snoc]; exact agree_toList (ag_cat a4 fun _ _ => rfl)
  · change Agree φ σ (n + 1) (XLink.cat n gp fun _ => Walk.val φ σ t.half) (toList n t.gPt ++ [t.half])
    rw [toList_snoc]; exact agree_toList (ag_cat (m := n) (a4.mono (by omega)) fun _ _ => rfl)

end Aggregate.Iop.Fidelity.Link
