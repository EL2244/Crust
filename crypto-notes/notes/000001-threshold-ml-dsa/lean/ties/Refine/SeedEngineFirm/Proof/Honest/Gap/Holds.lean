import Refine.SeedEngineFirm.Proof.Honest.Gap.Linked
import Refine.SeedEngineFirm.Proof.Honest.Track.Base
/-! # All wires are shared, the rows of the link hold and the gap is zero -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends Blind stands)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {n w : ℕ} {m : ℕ → Bytes} {o : Option (ℕ → Bytes)}
  {id g : Bytes} {l : Link} {d : Dealer} {v : Vec}

/-! ## The rows of a dealer -/
theorem linked (hd : d ∈ dealers P) : ∃ l, l ∈ P.link := by
  cases e : P.link with
  | none => simp [dealers, e] at hd
  | some l => exact ⟨l, rfl⟩
theorem last_is (F : FirmOk P) (h : IsLast P w) : (node P w).op = .Given ∧ (node P w).ring = .K := by
  obtain ⟨d, hd, rfl⟩ := h
  have := ((Parts.list_shown F hd).1.dealers d hd).rows.2.2.2
  exact ⟨this.2, this.1.2.1⟩
theorem first_not_last (R : RowsApart P) (hd : d ∈ dealers P) (hw : w ∈ [d.left.val, d.right.val, d.claims.val]) : ¬ IsLast P w := by
  rintro ⟨e, he, rfl⟩
  by_cases c : d = e
  · subst c
    have := (List.nodup_flatMap.1 R).1 d hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this hw
    rcases hw with c | c | c
    exacts [this.1.2.2 c.symm, this.2.1.2 c.symm, this.2.2.1 c.symm]
  · have : Std.Symm (onFun List.Disjoint fun d : Dealer => [d.left.val, d.right.val, d.claims.val, d.last.val]) := ⟨fun _ _ h => List.Disjoint.symm h⟩
    exact (List.nodup_flatMap.1 R).2.forall hd he c (List.mem_append_left [d.last.val] hw) (by simp)
theorem shared_in (h : Wired T P) (nl : ¬ IsLast P w) {r} (s : StandsBy P w r) : SharedIn T P (node P w).slot.val w :=
  (if_neg nl).mp (h w s.1 fun G a e => s.2.2.2 G a (.inl e))
theorem curve_k (F : Framed P) {c s} (i : IsWire P w .Bit c ∨ IsWire P w .K c) (h : SharedIn T P s w) :
    Batch.Shares P (node P w).ring (node P w).count.val s (preparers P) P.terms.f.val (T.points · w) (T.values w) :=
  to_shares (i.imp (·.2.1) (·.2.1)) (F.nodes w (i.elim (·.1) (·.1))).2.1 h
theorem rows_shared (F : FirmOk P) (hl : l ∈ P.link) (R : Slotted P) (H : Did P T l.after.val id g n) (hn : 2 * (l.after.val + 4) < n) (hd : d ∈ dealers P)
    (h : ∀ w ∈ listWire P d :: leafWires P d, SharedIn T P (node P w).slot.val w) : ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val],
      Carries T P w ((Batch.rowsOf P (weighed P T id) g (expo P T id) T.mem).points w) := by
  have L := link_ok F hl
  have D := L.dealers d hd
  have zero := (R.link.2.2 d hd).2
  obtain ⟨a, b⟩ := Joined.rowShares (y := weighed P T id) (g := g) (χ := expo P T id) (x := pointsOf T) (v := T.mem) R.link.1 (fun _ _ => rfl) hd
    (fun i => zero (listWire P d) (by simp) ▸ ((curve_k F.toFramed (.inr (list_facts F.toFramed D).2.1) (h _ List.mem_cons_self)).2.2 i).1)
    fun w hw i => ((curve_k F.toFramed (.inl (Link.leaf_is L D hw).choose_spec) (h _ (List.mem_cons_of_mem _ hw))).2.2 i).1
  intro w hw
  have e j hj := (H.rows hn j hj d hd w hw).symm
  rcases List.mem_append.1 (show w ∈ [d.left.val, d.right.val, d.claims.val] ++ [d.last.val] from hw) with c | c
  · have i : IsWire P w .K d.depth.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl
      exacts [D.rows.1.1, D.rows.2.1.1, D.rows.2.2.1.1]
    rw [Carries, if_neg (first_not_last R.link.1 hd c), i.2.1, i.2.2, zero w (List.mem_append_right _ (List.mem_cons_of_mem _ c))]
    exact of_shares F.toFramed.degree (.inr rfl) ((a w c).congr e rfl)
  · obtain rfl := List.mem_singleton.1 c
    rw [Carries, if_pos ⟨d, hd, rfl⟩]
    refine ⟨?_, fun s _ => (b s).congr (fun j hj => by rw [e j hj]) rfl⟩
    rw [(Joined.rows_at R.link.1 hd _).2.2.2]
    exact Round.values_of F.toFramed.degree (Pair.told_of_has (.inr (.inl rfl)) ⟨rfl, by simp [Vec.ks]⟩)
theorem carries_k (F : FirmOk P) (hw : w < P.nodes.val.length) (r : (node P w).ring = .K) {v'} (a : Carries T P w v) (b : Carries T P w v') : v = v' := by
  have lt j (hj : j ∈ members (preparers P)) := lt_of_member F.toFramed.preparers_lt hj
  have one {s y e e'} (a : Batch.OnCurve (pointE (deg P)) s (preparers P) P.terms.f.val y e) (b : Batch.OnCurve (pointE (deg P)) s (preparers P) P.terms.f.val y e') :
      e = e' :=
    have q := fun a ha b hb => apartE F.terms (lt a ha) (lt b hb)
    have c : P.terms.f.val < (members (preparers P)).card := by have := F.parties.2.2.1; omega
    (a.interp q c).symm.trans (b.interp q c)
  have ext {c} (a : Values .K c v) (b : Values .K c v') (h : ∀ i < c, v.ks.getD i 0 = v'.ks.getD i 0) : v = v' :=
    (Round.lensK F.terms (.inl rfl)).ext ((Round.Values.told (m := deg P) a okK).has F.toFramed.degree)
      ((Round.Values.told (m := deg P) b okK).has F.toFramed.degree) h
  unfold Carries at a b
  split at a <;> rename_i c
  · rw [if_pos c] at b; exact ext a.1 b.1 fun i hi => one (a.2 i hi) (b.2 i hi)
  · rw [if_neg c, r] at b; rw [r] at a; exact ext a.1 b.1 fun i hi => one (a.2.2.2 i hi) (b.2.2.2 i hi)

/-! ## Late states -/
section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (G : Goes aes k T P x D o)
include W A L G
theorem late_link (hl : l ∈ P.link) (hd : ∀ j ∈ members (preparers P), P.weighed.val < (x j).done) : ∃ id g n, 2 * (l.after.val + 4) < n ∧
    (∀ j ∈ members (preparers P), (x j).link = some { weighed P T id with coin := none }) ∧ Did P T l.after.val id g n ∧ Shaped P (weighed P T id) := by
  have C := (stands W A L (together G.course) G.keys).1
  obtain ⟨j0, h0⟩ := Whole.someone C.firm
  have late := ((batch_of C.firm (in_batch C.firm hl)).flow.link l hl).1
  have := hd j0 h0
  suffices ∃ id g n, 2 * (l.after.val + 4) < n ∧ (∀ j ∈ members (preparers P), (x j).link = some (stateAt P T l.after.val id g n)) ∧
      Did P T l.after.val id g n by
    obtain ⟨id, g, n, hn, a, b⟩ := this
    rw [state_none (by omega) (by omega)] at a
    obtain ⟨-, ⟨r, R⟩, -⟩ := safeFirm_holds W X aes A L _ (C.each j0 h0).1
    have := R.link.1
    rw [a j0 h0, (C.each j0 h0).2.1] at this
    generalize r.link = s at this
    cases this with
    | some q => exact ⟨id, g, n, hn, a, b, q.2.2.1⟩
  rcases stage W A L G.keys G.course with J | ⟨d, h⟩
  · have := (((C.good h0).2 (now_eq (J j0 h0).1 nofun).1).1 (now_eq (J j0 h0).1 nofun).2).2.2.1
    omega
  cases o with
  | none =>
    obtain ⟨id, g, a, b⟩ := Paced.links W A L G.keys G.rules hl h
    exact ⟨id, g, _, by have := (Paced.each h j0 h0).1; omega, fun j hj => (a j hj).2, b⟩
  | some m =>
    obtain ⟨u, s, e, h⟩ := h
    obtain ⟨id, g, H⟩ := s.links W A L G.keys G.rules hl
    have := e j0 h0
    rcases h with h | ⟨z, S, c⟩
    · exact ⟨id, g, _, by omega, fun j hj => (h j hj).1.trans (H.1 j hj).2, H.2⟩
    · obtain ⟨g, H, -⟩ := H.sends W A L G.keys G.rules hl s S c
      exact ⟨id, g, _, by omega, fun j hj => (H.1 j hj).2, H.2⟩
end
theorem commit_late (F : FirmOk P) (b : P.run = false) : ∃ c, tallies P = [c] ∧ c.commit.val + 1 = rounds P ∧ P.weighed.val < c.commit.val := by
  obtain ⟨c, e, -, -, r, -⟩ := (batch_of F b).tally
  have T := F.tallies.2 c (by simp [e])
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
  have := (T.tests t ht).weighed
  exact ⟨c, e, r, by have := congrArg (·.val) (this.2 b); omega⟩
/-- The points of the table follow from seeds and table when the reveal is sent. -/
theorem seen_last (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (G : Goes aes k T P x D (some m))
    (hd : ∀ j ∈ members (preparers P), (x j).done + 1 = rounds P) : ∃ rid, Seen aes k T P rid x (rounds P) := by
  have C := (stands W A L (together G.course) G.keys).1
  have b := in_a_batch G.course
  obtain ⟨j0, h0⟩ := Whole.someone C.firm
  obtain ⟨c, -, r, late⟩ := commit_late C.firm b
  have := hd j0 h0
  rcases stage W A L G.keys G.course with J | ⟨d, u, s, e, h | ⟨z, S, c⟩⟩
  · have := (((C.good h0).2 (now_eq (J j0 h0).1 nofun).1).1 (now_eq (J j0 h0).1 nofun).2).2.2.1
    omega
  · have := (h j0 h0).2.2; have := e j0 h0; omega
  · obtain ⟨rid, h⟩ := s.seen W A L b G.rules.link.2.1
    exact ⟨rid, (show d + 1 = rounds P from e j0 h0 ▸ this) ▸ h.sends W A L b G.rules.link.2.1 s S c⟩
theorem wires_shared : WiresShared := fun W X aes A L P k T x D m G hd V g => by
  have F := (Whole.together_plan (together G.course)).1
  have b := in_a_batch G.course
  have B := batch_of F b
  obtain ⟨rid, S⟩ := seen_last W A L G hd
  obtain ⟨setup, seed, O⟩ := G.keys.1
  have base w (hw : w < P.nodes.val.length) (dr : ∀ G a, (node P w).op = .Drawn G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask)
      (nk : (node P w).op = .Given → (node P w).ring ≠ .K) : ¬ IsLast P w ∧ SharedIn T P (node P w).slot.val w := by
    have nl : ¬ IsLast P w := fun c => nk (last_is F c).1 (last_is F c).2
    obtain ⟨e, s⟩ := from_shared (aes := aes) (rid := rid) F b O (by have := F.parties.2.2.1; omega) G.rules (fun w a c => ⟨_, g w a c⟩) w hw nk (T.points · w) fun j hj => by
      by_cases c : (node P w).op = .Given
      exacts [.given c, (S j hj).2.2 w hw (node_eq hw ▸ B.ready.1 _ (List.getElem_mem hw)) c dr]
    exact ⟨nl, by rw [SharedIn, V w hw e ((if_neg nl).mpr s)]; exact s⟩
  intro w hw dr
  by_cases nk : (node P w).op = .Given → (node P w).ring ≠ .K
  · exact (if_neg (base w hw dr nk).1).mpr (base w hw dr nk).2
  obtain ⟨e, r⟩ := Classical.not_imp.1 nk
  obtain ⟨d, hd', c⟩ := (G.rules.given w (by simp [givens, hw, e])).resolve_left fun c =>
    ((B.search.plain.2.2 w c).1 e).1 (.inl (.inl (not_not.1 r)))
  obtain ⟨l, hl⟩ := linked hd'
  obtain ⟨_, -, q, late⟩ := commit_late F b
  obtain ⟨id, g, n, hn, -, H, -⟩ := late_link W A L G hl fun j hj => by have := hd j hj; omega
  have D := (link_ok F hl).dealers d hd'
  have := rows_shared F hl G.rules H hn hd' (fun u hu => (base u ?_ ?_ ?_).2) w c
  · rwa [V w hw _ this]
  all_goals rcases List.mem_cons.1 hu with rfl | hu
  exacts [(list_facts F.toFramed D).2.1.1, (Link.leaf_is (link_ok F hl) D hu).choose_spec.1, by simp [(list_facts F.toFramed D).2.2.1],
    fun G a e => (((B.flow.link l hl).2.2.2.2 d hd').2.2.1 u hu).2.2.2 G a (.inl e), by simp [(list_facts F.toFramed D).2.2.1],
    by simp [(Link.leaf_is (link_ok F hl) D hu).choose_spec.2.1]]

/-! ## Rows and gap -/
theorem whole_k {c t} (h : TestIn P c t) (hn : n ∈ Slots.order t) (r : (line P n).ring = .K) :
    t.ring = .K ∧ (line P n).dot = none ∧ (line P n).parts.val = [] := by
  rcases h.rules with O | O | O | ⟨-, O⟩ <;> rcases List.mem_append.1 hn with c | c <;> first
    | exact ⟨O.ring, (O.whole n c).2.2⟩
    | exact nomatch r.symm.trans (O.small n c).2.1
    | exact nomatch r.symm.trans (O.whole n c).2.1
    | exact nomatch r.symm.trans (O.small n c).2.1.choose_spec.1
theorem residues_on {s c} {ring} (i : IsWire P w ring c) (h : SharedIn T P s w) :
    (ring = .Residue → (T.values w).qs.length = c ∧ ∀ b, Batch.OnCurve pointQ (slotQ s) (preparers P) P.terms.f.val
      (fun j => residue 0 (T.points j w) b) (residue 0 (T.values w) b)) ∧
    (ring = .Short → (T.values w).ss.length = c ∧ ∀ b, Batch.OnCurve pointS (slotS s) (preparers P) P.terms.f.val
      (fun j => residue 1 (T.points j w) b) (residue 1 (T.values w) b)) := by
  unfold SharedIn at h
  rw [i.2.1, i.2.2] at h
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · have l : (T.values w).qs.length = c := ((Round.Values.told (m := 2) h.1 okQ).has (.inl rfl)).2
    exact ⟨l, fun b => by simp only [Joined.residue_q]; exact Later.each_lane (A := readQ) (V := (T.values w).qs) (l ▸ h.2.2) b⟩
  · have l : (T.values w).ss.length = c := ((Round.Values.told (m := 2) h.1 okS).has (.inl rfl)).2
    exact ⟨l, fun b => by simp only [Joined.residue_p]; exact Later.each_lane (A := readS) (V := (T.values w).ss) (l ▸ h.2.2) b⟩
theorem link_holds : LinkHolds := fun W X aes A L P k T x D o G hd H c hc i hi => by
  obtain ⟨F, plan⟩ := Whole.together_plan (together G.course)
  have B := batch_of F (in_a_batch G.course)
  have I := IsRing.test (z := (c, i)) ⟨hc, hi⟩ F
  have R := G.rules
  intro t
  refine ⟨fun u hu => ?_, fun ties => ?_⟩
  · suffices RowsHold fieldK P u T.mem by
      unfold InRing
      split
      · exact this
      all_goals exact fun n hn => let ⟨a, _, _, e⟩ := hu n hn; by simp_all [(whole_k I a e.1).1, t]
    intro n hn
    obtain ⟨a, d, hd', r, pub, st, e⟩ := hu n hn
    obtain ⟨-, dot, parts⟩ := whole_k I a r
    obtain ⟨l, hl⟩ := linked hd'
    obtain ⟨id, g, N, hN, -, Dd, sh⟩ := late_link W A L G hl hd
    have Lk := link_ok F hl
    have D := Lk.dealers d hd'
    obtain ⟨wm, ww, op, ⟨Gm, im, dm⟩, -⟩ := list_facts F.toFramed D
    have flow := ((B.flow.link l hl).2.2.2.2 d hd').2.2.1
    have leaf w (hw : w ∈ leafWires P d) := shared_in H (fun c => nomatch (Link.leaf_is Lk D hw).choose_spec.2.1.symm.trans (last_is F c).2) (flow w hw)
    have rows := rows_shared F hl R Dd hN hd' (List.forall_mem_cons.2 ⟨(if_neg fun c => nomatch op.symm.trans (last_is F c).1).mp
      (H _ ww.1 (by simp [op])), leaf⟩)
    have same {w c} (hw : w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val]) (i : IsGiven P w c) :=
      carries_k F i.1.1 i.1.2.1 (H w i.1.1 (by simp [i.2])) (rows w hw)
    have hold := true_rows (v := T.mem) (g := g) (χ := expo P T id) F.toFramed Lk R.link.1 sh hd' rfl
      (fun w hw => fills (.inl rfl) ((Link.leaf_is Lk D hw).choose_spec.2.1 ▸ (leaf w hw).1))
      ⟨fun u hu => ⟨Dd.pre d hd' u hu, Dd.quot (by omega) d hd' u hu, Dd.note (by omega) d hd' u hu⟩, Dd.list (by omega) d hd', by
        obtain ⟨a, o, ea, -⟩ := Safe.masked_of (F.steps _ D.list.1) (.inr ⟨_, D.list.2.1⟩)
        have := ((if_neg fun c => nomatch dm.symm.trans (last_is F c).1).mp (H _ wm.1 fun _ _ _ => by
          rw [listMask, ea] at dm ⊢
          exact .inr ((B.flow.masks _ D.list.1 a ea).1.resolve_right fun ⟨⟨_, e⟩, _⟩ => nomatch e.symm.trans dm))).1
        exact fills (.inr rfl) (wm.2.1 ▸ wm.2.2 ▸ this), Dd.reply (by omega) d hd'⟩
    obtain ⟨e1, e2, e3, e4⟩ := Joined.rows_at (y := weighed P T id) (g := g) (χ := expo P T id) R.link.1 hd' T.mem
    rw [Batch.RowsHold, e1, e2, e3, e4] at hold
    rw [← same (by simp) D.rows.1] at e1
    rw [← same (by simp) D.rows.2.1] at e2
    rw [← same (by simp) D.rows.2.2.1] at e3
    rw [← same (by simp) D.rows.2.2.2] at e4
    have ring : ringOf fieldK (line P n) = Check.checkK := if_pos r
    have pts : T.mem.points = T.values := rfl
    simp only [ring]
    rcases e with ⟨a1, a2, a3, a4, a5⟩ | ⟨a2, a3, a4, a5⟩
    · obtain ⟨s, a5⟩ := Option.isSome_iff_exists.1 a5
      simp only [Joined.rowOf, Vec.mul, Vec.k.injEq, List.zipWith_map, List.zipWith_self, List.map_inj_left, List.mem_range] at hold
      simp only [a5, a1]
      intro q hq
      simp [Check.row, Check.plain, Check.entry, Check.checkK, r, pub, st, a2, a3, a4, dot, parts, pts, e1, e2, e3, Joined.rowOf, Vec.ks,
        List.getD_eq_getElem?_getD, hq, hold.1 q hq]
    · have row (s) : Check.row Check.checkK T.mem (line P n) s =
          if s < P.terms.slots.val then lastPart P (weighed P T id) g (expo P T id) T.mem d s else 0 := by
        split <;> simp [Check.row, Check.plain, Check.entry, Check.checkK, r, pub, st, a2, a3, a4, pts, e4, Vec.ks, List.getD_eq_getElem?_getD, *]
      simp only [a5, row]
      refine ⟨(Finset.sum_congr rfl fun s hs => if_pos (Finset.mem_range.1 hs)).trans ((Link.list_range ..).symm.trans hold.2), fun s np => ?_⟩
      have s0 : s ≠ 0 := fun c => np (.inl (by simp [a5, c]))
      rw [last_off s0 fun w hw c => ?_, ite_self]
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
        exact np (.inr (.inr ⟨a5, _, bang_mem (Link.nats_lt D hv), z, hz, c⟩))
      · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        exacts [s0 (c.symm.trans (D.sums v hv).2.2.2.2.1), s0 (c.symm.trans (D.sums v hv).2.2.2.2.2)]
  by_cases none : t.gap.val = []
  · unfold InRing
    split <;> exact ⟨fun _ => 0, by simp, by simp [none]⟩
  obtain ⟨b1, b2⟩ := I.blinds.2.1
  obtain ⟨_, n, ⟨lt, ring⟩, -⟩ : ∃ s, GapPart P t.ring s := by simpa using mt b1.2 none
  obtain ⟨l, hl⟩ : ∃ l, l ∈ P.link := Option.isSome_iff_exists.1 (by_contra fun c => by
    have := B.link; rw [if_neg c] at this; simp [this.1] at lt)
  obtain ⟨id, g, N, hN, link, Dd, -⟩ := late_link W A L G hl hd
  have Lk := link_ok F hl
  obtain ⟨-, -, -, f1, f2⟩ := B.flow.link l hl
  have nk {w m} (e : (node P w).ring = tieRing m) : ¬ IsLast P w := fun c => by
    rw [(last_is F c).2, tieRing] at e; split at e <;> cases e
  have side i (hi : i < P.ties.val.length) w (hw : w ∈ sides P i) := residues_on ⟨((Lk.ties i hi).2 w hw).1, ((Lk.ties i hi).2 w hw).2, rfl⟩
    (shared_in H (nk ((Lk.ties i hi).2 w hw).2) (f1 i hi w hw))
  have nu d (hd : d ∈ dealers P) u (hu : u ∈ d.sums.val) := let i := ((Lk.dealers d hd).sums u hu).1; let m := (leaf_of (P := P) hu).2.2
    residues_on i ((R.link.2.2 d hd).2 _ (List.mem_append_left _ m) ▸ shared_in H (nk i.2.1) ((f2 d hd).1 _ m).1)
  obtain ⟨z0, z1⟩ := gap_zero (v := T.mem) (y := weighed P T id) F.toFramed Lk B.search.plain.1 (fun i hi w hw => by
    have := side i hi w hw
    unfold residues tieRing at *
    split <;> rename_i e <;> simp only [e, if_true, if_false, List.length_map] at this ⊢
    exacts [(this.1 trivial).1, (this.2 trivial).1]) (fun d hd u hu => ⟨rfl, Dd.note (by omega) d hd u hu⟩) ties
  have len : t.gap.val.length = P.terms.slots.val := by
    rcases I.rules with O | O | O | ⟨-, O⟩ <;> exact (O.blinds t.gap.val (by simp [t])).1.resolve_left none
  have part {R : Type} [AddCommMonoid R] (Δ : ℕ → R) (m) (e : gapRing m = t.ring) (mo : modOf P n = m) (off : ∀ s ≠ 0,
      (∀ i < P.ties.val.length, modOf P i = m → ∀ w ∈ sides P i, (node P w).slot.val ≠ s) → Δ s = 0) :
      ∑ s ∈ (Finset.range P.terms.slots.val).filter fun s => ∃ a, t.gap.val[s]? = some (some a), Δ s = ∑ s ∈ Finset.range P.terms.slots.val, Δ s :=
    Finset.sum_filter_of_ne fun s hs ne => by
      have hs : s < t.gap.val.length := len ▸ Finset.mem_range.1 hs
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((b2 s hs).1.2 (by_contra fun c => ne (off s (fun q => c ⟨n, ⟨lt, ring⟩, .inl q⟩)
        fun i hi q w hw z => c ⟨i, ⟨hi, q ▸ e⟩, .inr ⟨w, hw, z⟩⟩)))
      exact ⟨a, by rw [List.getElem?_eq_getElem hs]; exact congrArg _ ha⟩
  have gap j (hj : j ∈ members (preparers P)) : Member.gap { x j with mem := pointsOf T j } c i =
      linkGap P (weighed P T id) (pointsOf T j) (if t.ring = .P26 then 1 else 0) P.terms.slots.val := by
    simp only [Member.gap, plan j hj, link j hj]
    exact if_neg none
  unfold gapRing at ring
  split at ring <;> rename_i mo <;> simp only [InRing, ← ring]
  · refine ⟨gapOf P (weighed P T id) T.mem, (part _ 0 ring mo fun s a b => by simp [gapOf, gap_off a b, inF]).trans z0, fun s hs => ?_⟩
    refine (OnCurve.sum (Finset.range 9) fun q _ => ((gap_shared (x := pointsOf T) (v := T.mem) (a := slotQ) (fun _ => rfl)
      (fun d hd u hu e => ((nu d hd u hu).1 (by simp [tieRing, e])).2) (fun i hi e w hw => ((side i hi w hw).1 (by simp [tieRing, e])).2) s q).map toF).mul_right
        (genF ^ q)).congr (fun j hj => ?_) rfl
    dsimp only
    rw [gap j hj, ← ring]
    simp [linkGap, fieldF, Check.checkF, Vec.fs, List.getD_eq_getElem?_getD, Finset.mem_range.1 (Finset.mem_filter.1 hs).1, gapOf, toF_eq]
  · have one : modOf P n = 1 := by unfold modOf at mo ⊢; split <;> simp_all
    refine ⟨gapOfP P (weighed P T id) T.mem, (part _ 1 ring one fun s a b => by simp [gapOfP, gap_off a b, inP]).trans z1, fun s hs => ?_⟩
    refine (OnCurve.sum (Finset.range 20) fun q _ => ((gap_shared (x := pointsOf T) (v := T.mem) (a := slotS) (fun _ => rfl)
      (fun d hd u hu e => ((nu d hd u hu).2 (by simp [tieRing, e])).2) (fun i hi e w hw => ((side i hi w hw).2 (by simp [tieRing, e])).2) s q).map
        Later.toT).mul_right (genP ^ q)).congr (fun j hj => ?_) rfl
    dsimp only
    rw [gap j hj, ← ring]
    simp [linkGap, fieldP, Check.checkP, Vec.ts, List.getD_eq_getElem?_getD, Finset.mem_range.1 (Finset.mem_filter.1 hs).1, gapOfP]
    rfl

end Refine.SeedEngineFirm.Honest.Gap
