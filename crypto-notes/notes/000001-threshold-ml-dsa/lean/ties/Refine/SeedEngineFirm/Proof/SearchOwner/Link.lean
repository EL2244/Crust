import Refine.SeedEngineFirm.Proof.SearchOwner.Ties
import Refine.SeedEngineFirm.Proof.HonestSearch.Lanes
import Refine.SeedEngineFirm.Proof.Honest.Gap.Link
import Refine.SeedEngineFirm.Proof.Honest.Gap.Shares
import Refine.SeedEngine.Proof.Link.Weigh
import Refine.SeedEngine.Proof.Program.Parts
/-! # The rows of the link of a true dealer hold on the values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok)
open Refine.SeedEngineFirm.Proof.Trace (lin lin_set lin_zero)
variable {P : Plan} {V m : Mem} {w i : ℕ} {g : Bytes} {χ : ℕ → Expo} {d : Dealer} {z : Linked} {G : ℕ → ℕ → K}

/-- The value of a spread on lanes with the values G. -/
def spreadOn (G : ℕ → ℕ → K) (y : Trace.Spread) : K := (y.1.map fun a => ∑ k ∈ range a.2.length, a.2.getD k 0 * G a.1 k).sum + y.2
theorem lane_of (o : RowsApart P) (hd : d ∈ dealers P) (hw : w ∈ Joined.four d) :
    (dealers P).find? (fun d => w ∈ nats [d.left, d.right, d.claims, d.last]) = some d := by
  cases e : (dealers P).find? (fun d => w ∈ nats [d.left, d.right, d.claims, d.last]) with
  | none => exact absurd (decide_eq_true hw) (List.find?_eq_none.1 e d hd)
  | some c =>
    by_contra ne
    exact Joined.four_apart o hd (List.mem_of_find?_eq_some e) (fun k => ne (k ▸ rfl)) hw (by simpa [nats, Joined.four] using List.find?_some e)
theorem spread_rows (L : LinkOk P) (o : RowsApart P) (hd : d ∈ dealers P) (pub : V.publics = m.publics) (hw : w ∈ Joined.four d)
    (hi : i < (node P w).count.val)
    (list : w ≠ d.last.val ∨ i = 0 → ∀ k < d.depth.val * (d.depth.val + 1), G (listWire P d) k = (V.points (listWire P d)).ks.getD k 0)
    (leaf : w = d.last.val → ∀ u ∈ leafWires P d, (V.points u).ks.length = (node P u).count.val ∧
      ((node P u).slot.val = i → ∀ a < (node P u).count.val, G u a = (V.points u).ks.getD a 0)) :
    ∃ y ∈ Trace.lane P z g χ m w i, spreadOn G y = ((Batch.rowsOf P z g χ V).points w).ks.getD i 0 := by
  refine ⟨_, by rw [Trace.lane, lane_of o hd hw]; rfl, Eq.symm ?_⟩
  have D := L.dealers d hd
  obtain ⟨a1, a2, a3, a4⟩ := Joined.rows_at (y := z) (g := g) (χ := χ) o hd V
  have st : ∀ j, Batch.stage P g χ V d j = Trace.stageOn P g χ m d (V.points (listWire P d)).ks j := fun j => by
    rw [Batch.stage, Trace.stageOn, show noteAt P V = noteAt P m by funext u t; simp only [noteAt, replyAt, pub]]
    simp only [replyAt, pub]; rfl
  replace list : w ≠ d.last.val ∨ i = 0 → ∀ F : List K, F.length = d.depth.val * (d.depth.val + 1) →
      ∑ k ∈ range F.length, F.getD k 0 * G (listWire P d) k = lin F (V.points (listWire P d)).ks :=
    fun c F l => sum_congr rfl fun k hk => by rw [list c k (l ▸ mem_range.1 hk)]
  have one := Joined.four_nodup o hd
  simp only [Joined.four, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at one hw
  have spike : w ≠ d.last.val → ∀ j < d.depth.val * (d.depth.val + 1),
      spreadOn G ([(listWire P d, (List.replicate (d.depth.val * (d.depth.val + 1)) 0).set j 1)], 0) = (V.points (listWire P d)).ks.getD j 0 := fun c j hj => by
    simp only [spreadOn, List.map_singleton, List.sum_singleton, add_zero]
    rw [list (.inl c) _ (by simp), lin_set _ _ (by simpa using hj) (by simp [hj]), lin_zero, zero_add, one_mul]
  beta_reduce
  split
  · next c =>
    rcases c with rfl | rfl
    · rw [D.rows.1.1.2.2] at hi
      rw [a1, if_neg one.1.1, spike one.1.2.2 _ (by have := ending_lt hi; omega)]; simp [Joined.rowOf, Vec.ks, hi, Batch.partOf, pair]
    · rw [D.rows.2.1.1.2.2] at hi
      rw [a2, if_pos rfl, spike one.2.1.2 _ (ending_lt hi)]; simp [Joined.rowOf, Vec.ks, hi, Batch.partOf, pair]
  split
  · next c =>
    subst c
    rw [D.rows.2.2.1.1.2.2] at hi
    obtain ⟨c1, c2, -⟩ := claim_at (P := P) (x := m) (g := g) (χ := χ) (d := d) (i := ending i) (by have := ending_lt hi; omega) (V.points (listWire P d)).ks
    simp only [spreadOn, List.map_singleton, List.sum_singleton]
    rw [a3, list (.inl one.2.2.1) _ c1, ← c2, ← st]; simp [Joined.rowOf, Vec.ks, hi]
  obtain rfl : w = d.last.val := by tauto
  rw [D.rows.2.2.2.1.2.2] at hi
  obtain ⟨k1, k2, k3⟩ := claim_at (P := P) (x := m) (g := g) (χ := χ) (d := d) (two_parts _).le (V.points (listWire P d)).ks
  have leaves : ((leafCells P z χ d).mapIdx fun n c => if (node P c.1).slot.val = i then eqAt (Batch.stage P g χ V d (SeedEngine.parts d.depth.val)).u n *
      (gen ^ c.2.2.val + 1) * (V.points c.1).ks.getD c.2.1 0 else 0).sum = spreadOn G (
        (((runs P z χ d).zipIdx.filter fun r => (node P r.1.1).slot.val = i ∧ (Trace.weights P d)[r.2]! ≠ 0).map fun r =>
          (r.1.1, (List.range (node P r.1.1).count.val).map fun a => eqAt (Trace.stageOn P g χ m d [] (SeedEngine.parts d.depth.val)).u
            ((((runs P z χ d).take r.2).map fun a => 64 * Check.upto (node P a.1).count.val 64).sum + a) * (gen ^ (r.1.2 a).val + 1))), 0) := by
    rw [leafCells, run_cells, st, k3, spreadOn, add_zero, List.map_map, filter_sum]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    obtain ⟨lt, er⟩ := List.mem_zipIdx' hr
    have F := runs_facts (P := P) (d := d) (z := z) (χ := χ)
    obtain ⟨f1, f2⟩ := (List.forall₂_iff_get.1 F).2 r.2 lt (F.length_eq ▸ lt)
    simp only [List.get_eq_getElem, ← er] at f1 f2
    obtain ⟨len, val⟩ := leaf rfl _ f1
    rw [idx_sum]
    simp only [List.length_map, List.length_range, Function.comp, decide_eq_true_eq, Check.upto]
    by_cases sl : (node P r.1.1).slot.val = i
    swap; · simp [sl]
    simp only [sl, if_true, true_and, getElem!_pos (Trace.weights P d) r.2 (F.length_eq ▸ lt)]
    split
    · rw [← sum_subset (range_subset_range.2 (show (node P r.1.1).count.val ≤ _ by omega)) fun a _ ha => by
        rw [List.getD_eq_default _ _ (by rw [len]; simpa using ha), mul_zero]]
      exact sum_congr rfl fun a ha => by rw [val sl a (mem_range.1 ha)]; simp [mem_range.1 ha]
    · next n0 => exact sum_eq_zero fun a _ => by simp [f2 (not_not.1 n0) a, CharTwo.add_self_eq_zero]
  rw [a4, show (Vec.k ((List.range P.terms.slots.val).map (lastPart P z g χ V d))).ks.getD i 0 = lastPart P z g χ V d i by simp [Vec.ks, hi],
    lastPart, leaves]
  unfold Trace.last
  dsimp only
  split
  · next c =>
    simp only [spreadOn, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [list (.inr c) _ k1, st, k2]; ring
  · simp

variable {I : field.Whole k.K} {v : View K} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own K} {log : ℕ → ℕ → Bytes}
/-- The value of a given wire of the link is that of its spread. -/
theorem worth_spread (h : Jointly (deadK (deg v.P)) I v len A x o log) {L y} (hL : v.P.link = some L) (hy : v.link = some y) {c} (hw : IsGiven v.P w c)
    (hi : i < c) {q} (e : q ∈ Trace.lane v.P y.1 (v.views (L.after.val + 3)) y.2 v.x w i) (s : ℕ) :
    worth (deadK (deg v.P)) v A x w i s = spreadOn (worth (deadK (deg v.P)) v A x · · s) q := by
  obtain ⟨-, b0, -, -, -, G⟩ := h.facts.plan
  have late : v.P.own_wires.val ≤ w := by
    by_contra c
    exact (((batch_of G b0).search.plain.2.2 w (not_le.1 c)).1 hw.2).1 (by rw [hw.1.2.1]; exact .inl (.inl rfl))
  have ns : shownOf v.P w = none := by
    cases e : shownOf v.P w with
    | none => rfl
    | some a =>
      obtain ⟨p, hp, b, hb, u, -, e⟩ := SeedEngineFirm.Proof.Bridge.mem_given.1 (shownOf_mem e)
      have := ((SeedEngineFirm.Proof.Safe.flows G).wires p hp b hb).2.2.1
      rw [← show w = b.2.val from congrArg (·.2.1) e, hw.2] at this
      cases this
  let T := q.1.flatMap fun a => a.2.mapIdx fun k f => (At.lane a.1 k, f)
  have eS : sumOf (deadK (deg v.P)) v 3 w i = some ⟨T, q.2⟩ := by
    simp only [sumOf, show ¬ 3 ≤ 1 by omega, show ¬ 3 = 2 by omega, if_false, if_true]
    rw [if_pos ⟨hw.1.1, hw.1.2.2 ▸ hi, by rw [hw.1.2.1]; rfl, by simp [Basic, hw.2]⟩]
    simp only [expand, hw.2, ne_eq, not_true_eq_false, if_false, if_pos late, hy, hL, Option.bind_some, Option.mem_def.1 e, Option.map_some]
    rfl
  have lanes : ∀ b ∈ T, ∃ w i, b.1 = .lane w i := fun a ha => by
    obtain ⟨u, -, k⟩ := List.mem_flatMap.1 ha; obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 k; exact ⟨_, _, rfl⟩
  rw [worth, h.congr (g' := fun l => (T.map fun b => b.2 * valued (point (deadK (deg v.P)) (v.of x l).toSeen) b.1).sum + q.2) fun l hl => by
    rw [(h.each l hl).2.2.lanes w i ⟨T, q.2⟩ (by rw [of_other (h.each l hl).1, sumOf_other]; exact eS) ns, whole_of_lanes lanes]
    exact congrArg (· + _) (congrArg _ (List.map_congr_left fun b mb => by obtain ⟨w, i, e⟩ := lanes b mb; rw [e]; rfl)), h.linear, spreadOn, flat_total]
  refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun a _ => ?_))
  rw [← range_sumK]
  exact congrArg List.sum (List.ext_getElem (by simp) fun j h1 _ => by simp at h1; simp [valued, worth, h1])

theorem drawn_shaped {rid y} (e : Trace.drawn P m rid = some y) : Shaped P y.1 := by
  simp only [Trace.drawn, linkWeigh, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff] at e
  obtain ⟨_, ⟨a, ⟨ea, -⟩, b, ⟨eb, -⟩, rfl⟩, e⟩ := e
  split at e <;> cases e
  refine Link.weights_shaped (t := weightTape P rid m) (j := fun m => if m = 0 then a.2 else b.2) (fun n hn => ?_) (by simp)
  interval_cases n
  exacts [ea, eb]
theorem dealerTrue : DealerTrue := fun M v len A x o log setup V d => by
  intro C r sh sl gr hd D k hk i hi
  have h := jointly M (lawsK M r.valid) (r.facts sh) gr
  obtain ⟨-, b0, -, -, -, G⟩ := h.facts.plan
  have LO := dealt_link G hd
  have DO := LO.dealers d hd
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 LO.link.1
  have fl := h.facts.link
  simp only [hL] at fl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 fl.2.1
  have lw := list_wire G.toFramed DO
  have bits : ∀ u ∈ leafWires v.P d, (node v.P u).ring = .Bit ∧ (V.values u).Fills (deg v.P) 1 .Bit (node v.P u).count.val := fun u hu => by
    obtain ⟨c, wr⟩ := Link.leaf_is LO DO hu
    exact ⟨wr.2.1, Honest.Gap.fills (.inl rfl) (wr.2.1 ▸ (D.known u (by simp [hu])).1)⟩
  obtain ⟨r1, r2⟩ := Honest.Gap.true_rows G.toFramed LO sl.link.1 (drawn_shaped (fl.2.2.1.trans hy)) hd D.same.1 (fun u hu => (bits u hu).2) (D.truly L hL y hy)
  have val {w c i s} (hw : w ∈ Joined.four d) (gv : IsGiven v.P w c) (hi : i < c) (hs : s = if w = d.last.val then i else 0) :
      worth C v A x w i s = ((Batch.rowsOf v.P y.1 (v.views (L.after.val + 3)) y.2 V).points w).ks.getD i 0 := by
    obtain ⟨q, e, eq⟩ := spread_rows (z := y.1) (g := v.views (L.after.val + 3)) (χ := y.2) (G := (worth C v A x · · s)) (i := i) LO sl.link.1 hd D.same.2 hw
      (gv.1.2.2 ▸ hi) (fun c k hk => by
        have := (D.known (listWire v.P d) (by simp)).2 (by rw [lw.2.1]; rfl) k (lw.2.2 ▸ hk)
        rw [(sl.link.2.2 d hd).2 _ (by simp), lane_ks] at this
        rw [show s = 0 by split at hs <;> omega, this, D.same.1]) fun c u hu => ⟨by
          have := (bits u hu).2
          rw [D.same.1]; generalize V.values u = a at this; cases a <;> first | exact this.1 | simp [Vec.Fills] at this, fun e a ha => by
        have := (D.known u (by simp [hu])).2 (by rw [(bits u hu).1]; rfl) a ha
        rw [hs, if_pos c, ← e, this, lane_ks, D.same.1]⟩
    rw [worth_spread h hL hy gv hi e, eq]
  obtain ⟨a1, a2, a3, a4⟩ := Joined.rows_at (y := y.1) (g := v.views (L.after.val + 3)) (χ := y.2) sl.link.1 hd V
  have one := Joined.four_nodup sl.link.1 hd
  simp only [Joined.four, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at one
  simp only [Builder.dealerRows, List.mem_cons, List.not_mem_nil, or_false] at hk
  unfold RowTrue
  simp only [partOf_reads fun a : ℕ × ℕ => worth C v A x a.1 a.2 _]
  rcases hk with e | e <;> rw [e] at hi ⊢
  · have zero (s) : (if 0 = s then worth C v A x d.left.val i s * worth C v A x d.right.val i s else 0) +
        (if 0 = s then -1 * worth C v A x d.claims.val i s else 0) = 0 := by
      split
      swap
      · exact add_zero _
      next c =>
      have := congrArg (·.ks.getD i 0) r1
      rw [val (by simp [Joined.four]) DO.rows.1 hi (by rw [if_neg one.1.2.2, c]), val (by simp [Joined.four]) DO.rows.2.1 hi (by rw [if_neg one.2.1.2, c]),
        val (by simp [Joined.four]) DO.rows.2.2.1 hi (by rw [if_neg one.2.2.1, c]), ← this, a1, a2]
      have hi : i < d.depth.val := hi
      simp [Joined.rowOf, Vec.mul, Vec.ks, hi]
    have two : (Build.vec [(d.left, d.right)]).val = [(d.left, d.right)] := Build.vec_val (by simp)
    simp only [pairs_eq, linear, two]
    simpa using And.intro (sum_eq_zero (s := range v.P.terms.slots.val) fun s _ => zero s) fun s _ => zero s
  · obtain rfl : i = 0 := by have : i < 1 := hi; omega
    have part (s) : ((List.range v.P.terms.slots.val).map fun k => if k = s then worth C v A x d.last.val k s else 0).sum =
        if s < v.P.terms.slots.val then lastPart v.P y.1 (v.views (L.after.val + 3)) y.2 V d s else 0 := by
      rw [range_total, sum_ite_eq']
      simp only [mem_range]
      split
      · next c => rw [val (by simp [Joined.four]) DO.rows.2.2.2 c (if_pos rfl).symm, a4]; simp [Vec.ks, c]
      · rfl
    simp only [pairs_eq, linear, Full.lone, Build.vec_nil, Option.toList, List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil,
      List.sum_nil, ite_self, zero_add, List.map_map, Function.comp_def, if_true, DO.rows.2.2.2.1.2.2, Option.elim, Bool.false_eq_true, if_false, one_mul, part]
    rw [a4] at r2
    refine ⟨(sum_congr rfl fun s hs => if_pos (mem_range.1 hs)).trans ((Link.list_range ..).symm.trans r2), fun s np => ?_⟩
    have s0 : s ≠ 0 := fun c => np (.inl c.symm)
    rw [Honest.Gap.last_off s0 fun w hw c => ?_, ite_self]
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
      exact np (.inr (.inr ⟨rfl, _, bang_mem (Link.nats_lt DO hu), z, hz, c⟩))
    · obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [s0 (c.symm.trans (DO.sums u hu).2.2.2.2.1), s0 (c.symm.trans (DO.sums u hu).2.2.2.2.2)]

end Refine.SeedEngineFirm.Dispute.Owner
