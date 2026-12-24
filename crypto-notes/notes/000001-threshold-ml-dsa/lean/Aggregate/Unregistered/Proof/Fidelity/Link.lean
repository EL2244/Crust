import Aggregate.Circuit.Proof.Fidelity.Link
import Aggregate.Circuit.Proof.Fidelity.PathRound
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.Unregistered.Proof.Fidelity.LinkAlg
import Aggregate.Unregistered.Statement.Fidelity.Link
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset hiding toList
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

section Leads
variable [Fintype E] (H : Steps X σ)
include H

theorem leads_bases (n : ℕ) (hn : 6 ≤ n) (rb tp rt : Pt R) (dv : Lc R) :
    Leads X σ (bases X.O n rb tp rt dv)
      (fun i : (ℕ → E) × (ℕ → E) × (ℕ → E) × E => Ag φ σ 4 i.1 rb ∧ Ag φ σ (n + 8) i.2.1 tp ∧
        Ag φ σ (n + 8) i.2.2.1 rt ∧ i.2.2.2 = Walk.val φ σ dv)
      (fun i => Any.XLink.bases n i.1 i.2.1 i.2.2.1 i.2.2.2) (basesS X φ n)
      fun o s => Ag φ σ (n + 3) s.1 o.1 ∧
        s.2 = (Walk.val φ σ o.2.1, Walk.val φ σ o.2.2.1, Walk.val φ σ o.2.2.2.1, Walk.val φ σ o.2.2.2.2) := by
  refine monoT (bindT (liftT (v_merged (φ := φ) n tp rt dv)) fun st =>
    bindT (leads_eqRoundsD (φ := φ) H 4 (n + 4) (n + 4) st le_rfl) fun s => bindT (t_readEs H 4) fun x =>
    bindT (liftT (v_tableRows (φ := φ) rb x s.1)) fun _ => bindT (t_chals H 2) fun nu =>
    bindT (t_readEs H 3) fun gk => bindT (liftT (v_mle4 (φ := φ) x nu)) fun xv =>
    bindT (liftT (v_sides (φ := φ) n (frm 4 s.2) (s.2 (n + 1)) (s.2 (n + 2)) (s.2 (n + 3)) (gk.getD 0 [])
      (gk.getD 1 []) (gk.getD 2 []) xv)) fun _ => pureT _) ?_
  rintro - m _ _ ⟨st, _, ⟨hm, rfl⟩, s, m₁, r1, x, m₂, ⟨hx, r2⟩, _, _, ⟨ht, rfl⟩, nu, m₃, ⟨hnu, r3⟩,
    gk, m₄, ⟨hgk, r4⟩, xv, _, ⟨hv, rfl⟩, _, _, ⟨hs, rfl⟩, rfl, rfl⟩ ⟨rb', tp', rt', _⟩ ⟨h1, h2, h3, rfl⟩
  obtain ⟨p1, p2⟩ := hm tp' rt' h2 h3
  obtain ⟨s', q1, q2⟩ := r1 _ p2
  refine ⟨_, chk p1 (runs_bind q1 (r2.runs hx (chk ?_ (r3.runs hnu (r4.runs hgk
    (chk ?_ (runs_ret rfl))))))), ?_, ?_⟩
  · rw [q2.1, ← ht]
    exact prod_congr rfl fun b _ => by rw [← h1 b b.2]; rfl
  · rw [point_vec hnu, q2.2 (n + 1) (by omega), q2.2 (n + 2) (by omega), q2.2 (n + 3) (by omega)]
    exact (hv hx hnu).symm.trans (hs hn _ (ag_frm q2.2 (by omega)))
  · rw [point_vec hnu]
    exact ag_cat (ag_pv _ _) (q2.2.mono (by omega))
  · rw [q2.2 (n + 3) (by omega)]; rfl

def TailAt (φ : R →ₐ[K] E) (σ : ℕ → K) (n : ℕ) (g : Inner.Group) (om : Leaving E) (o : Tail R)
    (s : Any.LinkOut E) : Prop :=
  ∃ row bit word gp : ℕ → E, Ag φ σ 14 row o.row ∧ o.row 14 = o.word (n + 1) ∧
    Ag φ σ 6 bit o.bit ∧ Ag φ σ (n + 4) word o.word ∧ Ag φ σ (n + 3) gp o.gPt ∧
    s = ⟨Any.XLink.onBlockL row bit word (Walk.val φ σ o.vL),
      Any.XLink.onLane row bit word (word (n + 1)) (Walk.val φ σ o.vA),
      XLink.onC2 n g row bit word (word (n + 3)) (Walk.val φ σ o.vK), om, gp, gp, gp, Walk.val φ σ o.half,
      Walk.val φ σ o.gVal, Walk.val φ σ o.gkVal, Walk.val φ σ o.gaVal⟩

theorem t_roots (n : ℕ) (hn : 6 ≤ n) (g : Inner.Group) (u pp : Pt R) (y p : Lc R) :
    SpecT X σ (roots X.O n u pp y p) fun m o m' => ∀ om, ∃ s,
      Runs X (Any.XLink.roots n g (pv φ σ u) (pv φ σ pp) (Walk.val φ σ y) (Walk.val φ σ p) om) (rootsS X φ n) m s m' ∧
        TailAt φ σ n g om o s := by
  refine monoT (bindT (leads_dense (φ := φ) H 10 7 (n + 1) _ (by omega)) fun l =>
    bindT (leads_bot (φ := φ) H 10 (n + 4) l (by omega) (by omega)) fun o => bindT (t_readEs H 3) fun v =>
    bindT H.boundary fun _ => bindT (liftT (v_sides (φ := φ) n o.word _ _ _ (v.getD 0 []) (v.getD 1 [])
      (v.getD 2 []) o.value))
    fun _ => bindT (leads_bases (φ := φ) H n hn _ _ _ o.dv) fun t => pureT _) ?_
  rintro - m _ _ ⟨l, m₁, r1, o, m₂, r2, v, m₃, ⟨hv, r3⟩, _, _, rfl, _, _, ⟨hs, rfl⟩, t, m₅, r5, rfl, rfl⟩ om
  obtain ⟨l', q1, a1⟩ := r1 (Walk.val φ σ p, XLink.cat 6 (pv φ σ u) (XLink.cat 10 (pv φ σ pp) fun _ => Walk.val φ σ y))
    ⟨rfl, ag_cat (ag_pv _ _) (ag_cat (n := 11) (ag_pv _ _) fun _ _ => rfl)⟩
  obtain ⟨o', q2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := r2 l' ⟨a1.1, a1.2.mono (by omega)⟩
  obtain ⟨t', q5, c1, c2⟩ := r5 (o'.rb, o'.tp, o'.rt, o'.dv) ⟨b5, b6, b7, b8⟩
  refine ⟨_, runs_bind q1 (runs_bind q2 (r3.runsClosed hv (chk ?_ (runs_map q5 rfl)))),
    XLink.cat 10 o'.row fun k => if k < 4 then o'.word (n - 3 + k) else 0, _, _, t'.1,
    ag_cat (m := 10) b1 fun k hk => ?_, ?_, b3, b2, c1, ?_⟩
  · rw [b4, hs hn o'.word (b2.mono (by omega)), b2 (n + 1) (by omega), b2 (n + 2) (by omega), b2 (n + 3) (by omega)]
    rfl
  · exact (if_pos hk).trans (b2 _ (by omega))
  · exact congrArg o.word (show n - 3 + (14 - 10) = n + 1 by omega)
  · rw [c2]; rfl

theorem leads_xlink (P : RoundClaims X σ) (n : ℕ) (g : Inner.Group) (xi : List (Lc R)) (ll nl : Lc R)
    (hn : 6 ≤ n) :
    Leads X σ (verify X.O n xi ll nl)
      (fun i : (ℕ → E) × E × E => Ag φ σ 13 i.1 (ofList xi) ∧ i.2 = (Walk.val φ σ ll, Walk.val φ σ nl))
      (fun i => Any.XLink.xlink n g i.1 i.2.1 i.2.2) (xlinkS X φ n) (Leaves φ σ n g) := by
  refine monoT (bindT (liftT (spec_need _)) fun _ => bindT (t_chal H) fun om =>
    bindT (liftT (v_mulAdd (φ := φ) om (add X.O ll nl) ll)) fun v =>
    bindT (leads_dense (φ := φ) H 6 8 5 _ (by omega)) fun l => bindT (t_readSlots H) fun y0 =>
    bindT (t_chal H) fun gg => bindT (t_chal H) fun h => bindT (liftT (v_horner (φ := φ) gg h y0)) fun claim =>
    bindT (t_plainRounds (φ := φ) H 29 claim) fun s => bindT (t_readE H) fun p => bindT (t_readE H) fun av =>
    bindT H.boundary fun _ => bindT (liftT (v_twist (φ := φ) P gg h y0 _ _ _ _ l.1 s.1 p av)) fun _ =>
    bindT (t_roots (φ := φ) H n hn g _ _ _ p) fun t => pureT _) ?_
  rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, om, m₁, r1, v, _, ⟨hv, rfl⟩, l, m₂, r2, y0, m₃, ⟨hy, r3⟩, gg, m₄, r4,
    h, m₅, r5, claim, _, ⟨hc, rfl⟩, s, m₆, r6, p, m₇, r7, av, m₈, r8, _, _, rfl, _, _, ⟨hw, rfl⟩,
    t, m₉, ht, rfl, rfl⟩ ⟨xi', _, _⟩ ⟨hx, ⟨⟩⟩
  obtain ⟨l', q2, b⟩ := r2 (Walk.val φ σ ll + Walk.val φ σ om * (Walk.val φ σ ll + Walk.val φ σ nl),
      XLink.cat 10 xi' (XLink.cat 1 (fun _ => Walk.val φ σ om) (XLink.frm 10 xi')))
    ⟨by rw [hv, val_add, add_comm], ag_cat (Ag.mono hx (by omega))
      (ag_cat (n := 4) (fun _ _ => rfl) (ag_frm hx (by omega)))⟩
  obtain ⟨w1, w2⟩ := hw hy
  have e1 : eqv 5 (XLink.frm 6 l'.2) = eqv 5 (pv φ σ (frm 6 l.2)) := eqv_ag (ag_frm b.2 (by omega))
  have e2 : Ag φ σ 14 (XLink.cat 6 l'.2 (XLink.frm 11 l'.2)) (cat 6 l.2 (frm 11 l.2)) :=
    ag_cat (b.2.mono (by omega)) (ag_frm b.2 (by omega))
  have p1 : ∀ (c : ℕ → Prop) [DecidablePred c] (f g : ℕ → ℕ),
      pv φ σ (fun k => if c k then s.2 (f k) else s.2 (g k)) =
        fun k => if c k then pv φ σ s.2 (f k) else pv φ σ s.2 (g k) := fun c _ f g => by
    funext k; simp only [pv]; split_ifs <;> rfl
  rw [hc] at r6
  rw [p1, p1] at ht
  rw [p1] at w2
  obtain ⟨t', r9, row, bit, word, gp, a1, a14, a2, a3, a4, rfl⟩ := ht ⟨4, XLink.cat 5 (fun k => pv φ σ s.2 (18 - k))
    (XLink.frm 6 fun k => if k < 6 then pv φ σ s.2 (5 - k) else pv φ σ s.2 k),
    fun k => if k < 4 then pv φ σ s.2 (22 - k) else pv φ σ s.2 (19 + k), Walk.val φ σ av⟩
  refine ⟨_, r1.runs rfl (runs_bind q2 (r3.runs hy (chk ?_ ((r4.append r5).runs rfl (runs_bind
    (by rw [point_vec hy]; exact r6) ((r7.append r8).runsClosed rfl (chk ?_ r9))))))), ?_⟩
  · rw [b.1, e1]; exact w1
  · refine w2.trans ?_
    congr 2
    exact sum_congr rfl fun o _ => by
      congr 1
      exact prod_congr rfl fun k hk => by rw [e2 k (mem_range.1 hk)]; rfl
  have wd := (agree_toList (ag_cat (m := 2) (n := 10) (ag_frm (m := 4) a1 (by omega))
    (ag_cat (m := 2) (a2.mono (by omega)) (ag_frm (m := 8) a1 (by omega))))).2
  refine ⟨⟨agree_toList (ag_cat (ag_frm a2 (by omega)) (a3.mono (by omega))), by simp [toList],
    by simp [toList], fun b w => ?_, rfl⟩,
    ⟨agree_toList (ag_cat (ag_frm a2 (by omega)) (a3.mono (by omega))), by simp [toList],
    by simp [toList], fun b w => ?_, rfl⟩, ⟨by simp [toList], by simp [toList], by simp [toList],
    eqv_ag fun k _ => ?_, eqv_ag fun k hk => ?_, ⟨by simp [toList]; omega, fun k hk => ?_⟩, rfl⟩,
    ⟨rfl, agree_toList fun k _ => ?_, agree_toList fun k _ => ?_, rfl⟩, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · refine congrArg₂ (· * ·) (congrFun (eqv_ag (agree_toList (ag_cat (m := 2) (n := 6) (ag_frm a1 (by omega))
      (a1.mono (by omega)))).2) b) (congrFun (eqv_ag fun k hk => ?_) w)
    by_cases h8 : k < 8
    · exact (if_pos h8).trans ((wd k (by omega)).trans (if_pos h8).symm)
    refine (if_neg h8).trans (Eq.trans ?_ (if_neg h8).symm)
    by_cases h4 : k - 8 < 4
    · exact (if_pos h4).trans (if_pos h4).symm
    · exact (if_neg h4).trans ((wd (8 + (k - 8 - 4)) (by omega)).trans (if_neg h4).symm)
  · refine congrArg₂ (· * ·) (congrFun (eqv_ag (agree_toList (a1.mono (by omega))).2) b)
      (congrFun (eqv_ag (agree_toList (ag_cat (m := 7) (n := 12) (fun k hk => ?_)
        (ag_cat (m := 3) (a2.mono (by omega)) fun k hk => ?_))).2) w)
    · exact (if_pos (by omega)).trans (a1 _ (by omega))
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact a1 13 (by omega)
      · exact (a3 _ (by omega)).trans (congrArg _ a14.symm)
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
  · rw [toList_snoc]; exact agree_toList (ag_cat (m := n + 2) (a4.mono (by omega)) fun _ _ => rfl)
  · change Agree φ σ (n + 1) (XLink.cat n gp fun _ => Walk.val φ σ t.half) (toList n t.gPt ++ [t.half])
    rw [toList_snoc]; exact agree_toList (ag_cat (m := n) (a4.mono (by omega)) fun _ _ => rfl)
  · change Agree φ σ (n + 4) (XLink.cat (n + 3) gp fun _ => 0) (toList (n + 3) t.gPt ++ [[]])
    rw [toList_snoc]; exact agree_toList (ag_cat a4 fun _ _ => val_nil.symm)

end Leads

section Follows
open Aggregate.Iop.Fidelity.Follow
variable [Fintype K] [Nonempty K] [Fintype E] (X φ) (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ)
include hL hφ

theorem fo_bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) :
    Follows (Any.XLink.bases n rb tp rt dv) (basesS X φ n) :=
  fo_check fun _ => (fo_eqRoundsD X φ lb hL hφ 4 _ _).bind fun _ =>
    fo_msg X φ 4 false (vec 4) fun _ => fo_check fun _ =>
    fo_draw X φ 2 (vec 2) (law_vec X φ lb hL hφ 2) fun _ =>
    fo_msg X φ 3 false three fun _ => fo_check fun _ => .ret _

theorem fo_roots (n : ℕ) (g : Inner.Group) (u pp : ℕ → E) (y P : E) (om : Leaving E) :
    Follows (Any.XLink.roots n g u pp y P om) (rootsS X φ n) :=
  (fo_dense X φ lb hL hφ _ _ _ _ (by norm_num)).bind fun _ => (fo_bot X φ lb hL hφ _ _ _).bind fun _ =>
    fo_msg X φ 3 true three fun _ => fo_check fun _ => (fo_bases X φ lb hL hφ _ _ _ _ _).map _

theorem fo_xlink (n : ℕ) (g : Inner.Group) (xi : ℕ → E) (ll nl : E) :
    Follows (Any.XLink.xlink n g xi ll nl) (xlinkS X φ n) :=
  fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ =>
    (fo_dense X φ lb hL hφ _ _ _ _ (by norm_num)).bind fun _ =>
    fo_msg X φ 25 false (vec 25) fun _ => fo_check fun _ =>
    fo_draw X φ 2 pair (law_pair X φ lb hL hφ) fun _ =>
    (fo_plainRounds X φ lb hL hφ 29 _).bind fun _ =>
    fo_msg X φ 2 true pair fun _ => fo_check fun _ => fo_roots X φ lb hL hφ _ _ _ _ _ _ _

end Follows

theorem xlink_all : XLinkStmt := fun _ _ _ _ _ _ _ _ _ X φ lb hL =>
  ⟨fun _ n g xi ll nl hn => leads_xlink steps (round_claims steps) n g xi ll nl hn,
    fun hφ => fo_xlink X φ lb hL hφ⟩

end Aggregate.Iop.Fidelity.Link.Any
