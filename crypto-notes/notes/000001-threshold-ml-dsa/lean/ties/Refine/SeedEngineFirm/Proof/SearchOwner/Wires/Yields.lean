import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Fit
import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Paid
import Refine.SeedEngineFirm.Proof.SearchOwner.Yields
import Refine.SeedEngineFirm.Proof.HonestSearch.GapSums
import Refine.SeedEngineFirm.Proof.HonestSearch.LanesParts
import Refine.SeedEngineFirm.Proof.HonestSearch.Stood
/-! # What the machines give to the search -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (expo list_facts fills)
variable {aes : Cipher} {T : Table} {b : Seen} {U j : ℕ} {e : ℕ → Dying} {E : Desk} {G : ℕ → ℕ → Vec} {y : Member} {P : Plan}

theorem truly_congr {Y g χ d} {V : Mem} {u : ℕ → Vec} (h : DealsTruly P Y g χ V d) (a : ∀ v ∈ d.sums.val, replyAt P { V with publics := u } v.gaps.val = replyAt P V v.gaps.val)
    (c : replyAt P { V with publics := u } d.list.val = replyAt P V d.list.val) : DealsTruly P Y g χ { V with publics := u } d :=
  ⟨fun v hv => ⟨(h.sums v hv).1, (h.sums v hv).2.1, (a v hv).trans (h.sums v hv).2.2⟩, h.list, h.mask, c.trans h.reply⟩
/-- Whole values that are shared, read in the ring of the search. -/
theorem whole_curve {R S : Type} [CommRing R] {C : Dead R S} (K : Known P C) {c s d : ℕ} {z : ℕ → Vec} {V} (h : Shared P C.whole c s U d z V) {i} (hi : i < c) :
    Batch.OnCurve C.point (C.slot P.terms s) U d (fun j => C.lane C.whole (z j) i) (C.lane C.whole V i) := by
  have w : IsWhole C.whole := by cases K <;> trivial
  simp only [Dead.lane, if_pos w]
  cases K
  · exact h.2.2.2 i hi
  · have := h.2.2.2 i hi
    rwa [show readF.slot s = deadF.slot P.terms s by simp [readF, slotQ, deadF, inF]] at this
  · have := h.2.2.2 i hi
    rwa [show readT.slot s = deadP.slot P.terms s by simp [readT, slotS, deadP, inP]] at this
  · obtain ⟨n, en, e⟩ : ∃ n : Usize, n.val = 22 ∧ (deadL (deg P)).whole = .L n := ⟨_, word_val (n := 22) (by norm_num), rfl⟩
    rw [e] at h
    have : (readZ P n.val).Shares c s U d z (((readZ P n.val).lanes V).getD · 0) := h.2.2
    rw [en] at this
    exact this.2 i hi
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (h : Stand aes b U e E T G)
include W A al h
theorem deals {d} (hd : d ∈ dealers b.P) (hj : d.owner.val ∈ members U) {l} (hl : l ∈ b.P.link) {z} (hz : z ∈ b.link) :
    DealsTruly b.P z.1 (b.views (l.after.val + 3)) z.2 { T.mem with publics := b.x.publics } d := by
  obtain ⟨y, L⟩ := last_of W A al h hj
  obtain ⟨eb, pub, K, o, s, -⟩ := h.each _ hj
  obtain ⟨-, -, -, -, R, -⟩ := h.rules
  have F := h.plan
  obtain ⟨late, M⟩ := L.made W A al K R hl
  obtain ⟨p, me, id, -, -, pb, -⟩ := L.same
  have B := batch_of F (in_batch F hl)
  have Lk := link_ok F hl
  have D := Lk.dealers d hd
  have same {q} (lt : q < b.P.steps.val.length) : replyAt b.P { T.mem with publics := b.x.publics } q = replyAt b.P T.mem q := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F lt)
    have t := s.2.2.2.2 u.val (by rw [← o.seen.1, eb]; exact ((F.steps q lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1.1)
    rw [pub, pb] at t
    simp only [replyAt, hu, Option.elim_some, pb]
    exact L.pace.base.2.2.publics _ t
  have link := o.seen.2.2.2.2.2
  rw [eb] at link
  dsimp only at link
  rw [if_pos (by rw [show b.P.link = some l from hl]; rfl), show b.link = some z from hz, Trace.drawn] at link
  obtain ⟨Y, e1, e2⟩ := Option.bind_eq_some_iff.1 link.symm
  have coin i (hi : i < 2) : coinTape b.P b.rid (e d.owner.val).x.mem i = coinTape b.P b.rid T.mem i := by
    rw [coinTape, coinTape, ← same (Lk.link.2 i hi).1]
    simp only [replyAt, pub]
  split at e2 <;> cases e2
  have eY : Honest.Gap.weighed b.P T b.rid = Y := by
    simp only [linkWeigh, weightTape, coin 0 (by omega)] at e1
    simp only [Honest.Gap.weighed, Linked.start, B.search.plain.1, List.length_nil, List.replicate_zero, linkWeigh, weightTape, e1, Option.getD_some]
  obtain ⟨wm, ww, -⟩ := list_facts F.toFramed D
  obtain ⟨lp, kind, ring, count⟩ := D.list
  obtain ⟨a, c, ea, ec⟩ := Safe.masked_of (F.steps _ lp) (.inr ⟨_, kind⟩)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F lp)
  have ro := ((B.flow.link l hl).2.2.2.2 d hd).2.2.2.2.2
  have en := L.pace.entries W A al K (p ▸ R.link.2.1) d.list.val (p ▸ lp) (by rw [p, ro, L.done.1]; omega) ⟨_, p ▸ kind, me.symm⟩ (p ▸ lp) u (p ▸ hu)
  rw [Entry, p] at en
  obtain ⟨-, -, -, v1, -, v2⟩ := en a ea c ec
  have e3 : listMask b.P d = a.val := by rw [listMask, ea]; rfl
  have e4 : listWire b.P d = c.val := by rw [listWire, ec]; rfl
  dsimp only
  rw [← eY, coin 1 (by omega)]
  refine truly_congr ⟨fun v hv => ⟨M.pre d hd rfl v hv, M.quot (by omega) d hd rfl v hv, ?_⟩, M.list (by omega) d hd rfl, ?_, ?_⟩
    (fun v hv => same (D.sums v hv).2.1.1) (same lp)
  · have := L.pace.notes W A al K (p ▸ R) (p ▸ hl) (p ▸ hd) me.symm hv (by rw [L.done.1]; omega)
    rwa [p, id] at this
  · exact e3 ▸ fills (.inr rfl) (ring ▸ count ▸ v1)
  · rw [replyAt, hu, e3, e4]; exact v2
theorem sums (hj : j ∈ members U) (i carried) {a} (ha : a ∈ summed b.P) (sd : Batch.Sends (step b.P a.place.val) j) {n}
    (hn : n < (step b.P a.place.val).count.val) : Sent deadF (viewIn deadF (e j).b i) (ownIn deadF aes (e j) carried i)
      (fun r j => (E.log.getD r []).getD j []) a.place.val n (deadF.lane .Residue (G j a.place.val) n) := by
  obtain ⟨y, L⟩ := last_of W A al h hj
  obtain ⟨eb, -, K, o, s, -⟩ := h.each _ hj
  obtain ⟨ok, -⟩ := Bridge.opened W X aes A al (e j) L.opened.1.reached K s o
  obtain ⟨p, me, -, me', -, -, su, cr, vw⟩ := L.same
  have F := h.plan
  have run : b.P.run = false := p ▸ L.pace.run
  have bp : (e j).b.P = b.P := by rw [eb]
  obtain ⟨-, ⟨lp, kind, ring, -⟩, -⟩ := (batch_of F run).search.sums.2.2.1 a ha
  obtain ⟨r1, r2⟩ := Safe.round_in (F.steps _ lp)
  obtain ⟨u, ws, q⟩ := (L.pace.paid W A al K).2 _ r1 (r2.trans_lt L.done.2.2.2)
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := q.same
  obtain ⟨pt, d, ty, th⟩ := q.part a.place.val (by rw [p]; exact (F.mem_places r1 r2).2 ⟨lp, rfl⟩) (p ▸ kind) (by rw [p, me]; exact sd)
  have lg := (Bridge.beside_history W below safeFirm_holds A al K (beside L.noted) L.pace.base.2.1 (once_of L.pace.firm (p ▸ h.rules.1))).2.1 _ r1
    (L.done.1 ▸ r2)
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (reached_settled L.pace.base.1 L.pace.base.2.1).1
  have cut := q.cut
  rw [← lg, show Honest.rank y = rank y.plan y.me from
    ((congrArg _ (List.getElem_idxOf _).symm).trans (Bridge.rank_at y.plan (Honest.Pair.rank_lt L.pace.good.1))).symm, p, me, ← a5] at cut
  rw [p, ← pt] at ty
  have := sum_sent (v := viewIn deadF (e j).b i) (o := ownIn deadF aes (e j) carried i) (log := fun r j => (E.log.getD r []).getD j []) (y := u)
    (p := a.place.val) (i := n) (lawsF W ok.rules.1.valid) (s.sent.facts ok) (by unfold Padded; exact bp ▸ ⟨lp, hn, by simp [kind]⟩)
    (bp ▸ Relay.unpacked_of_kind F.toFramed lp (by simp [kind]) (by simp [kind])) (by show classOf (step (e j).b.P _).ring = _; rw [bp, ring]; rfl)
    ((a1.trans p).trans bp.symm) ((a2.trans me).trans me'.symm) (a3.trans su.symm)
    (a7.trans (by show _ = (e j).b.views _; rw [eb]; exact (vw _ (by omega)).symm)) (bp ▸ a5.symm)
    ⟨c, (a4.trans ec :), fun l => by simp only [ownIn, cr, ec, Option.elim_some]⟩ (ws := ws)
    (by show ∀ i < (loads (e j).b.P _).length, _; simp only [viewIn, ownIn, bp, me']; exact cut) (bp ▸ ty) (pt ▸ th)
  rwa [show (step (viewIn deadF (e j).b i).P a.place.val).ring = .Residue from bp ▸ ring, pt] at this
theorem blinds {R S : Type} [CommRing R] (C : Dead R S) (K : Known b.P C) {i} (hi : i < (ringsOf b.P 0).length) (ei : (ringsOf b.P 0)[i]! = C.whole) :
    ∃ β, ∀ s a, (testAt b.P 0 i).rows.val[s]? = some (some a) →
      Batch.OnCurve C.point (C.slot b.P.terms s) U b.P.terms.f.val (fun j => point C (e j).b a.val 0) β := by
  choose y L using fun j hj => last_of W A al h (j := j) hj
  obtain ⟨setup, seed, O⟩ := h.keys
  obtain ⟨-, -, -, -, R, Si⟩ := h.rules
  have F := h.plan
  obtain ⟨j0, h0⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt (many h F))
  have run : b.P.run = false := (L j0 h0).same.1 ▸ (L j0 h0).pace.run
  have r : Safe.IsRing b.P (0, i) := ⟨(Bridge.batch_tally F run).1.symm ▸ Nat.one_pos, hi⟩
  have I := r.test F
  have ring : (testAt b.P 0 i).ring = C.whole := by
    rw [← ei, testAt, bang (show i < (tallies b.P)[0]!.tests.val.length by simpa [ringsOf] using hi), bang hi]; simp [ringsOf]
  let β (H : Region) (n : ℕ) := C.lane C.whole (Honest.allPieces aes b.P.terms setup seed b.rid H C.whole 1 n) 0
  have each s (a : Wire) (q : (testAt b.P 0 i).rows.val[s]? = some (some a)) : ∃ H n, (node b.P a.val).op = .Drawn H n ∧
      Batch.OnCurve C.point (C.slot b.P.terms s) U b.P.terms.f.val (fun j => point C (e j).b a.val 0) (β (region b.P H.val) n.val) := by
    obtain ⟨hs, q'⟩ := List.getElem?_eq_some_iff.1 q
    obtain ⟨e1, H, n, e2, D⟩ := (I.blinds.1.2 s hs).2 a q'
    have wire : IsWire b.P a.val C.whole 1 := by
      rw [← ring]
      rcases I.rules with O | O | O | ⟨-, O⟩ <;> exact O.ring ▸ (O.blinds (testAt b.P 0 i).rows.val (by simp)).2 a (List.mem_of_getElem? q)
    simp only [run, Bool.false_eq_true, if_false] at D
    have N := (F.nodes _ wire.1).2.2.2.2
    rw [e2] at N
    have zero := ((batch_of F run).draw.2.regions _ (region_eq N.1 ▸ List.getElem_mem N.1 : region b.P H.val ∈ _)).1
    have := (Honest.Round.draws_share aes b.P setup seed U _ b.rid (fun _ => True) (fun _ => T.mem) F O _ wire.1 H n e2 trivial).1
    have fr : FirmRing _ (node b.P a.val).ring := F.rings.2 _ (node_eq wire.1 ▸ List.getElem_mem wire.1)
    dsimp only at this
    rw [← N.2.2.2.1.resolve_right fun q => by simp [show (node b.P a.val).ring = .P from q, FirmRing, PlainRing, ShortRing] at fr,
      wire.2.1, wire.2.2, e1] at this
    refine ⟨H, n, e2, (whole_curve K this one_pos).congr (fun j hj => ?_) rfl⟩
    obtain ⟨eb, -, Kj, o, -⟩ := h.each j hj
    have t := (L j hj).blind wire.1 ⟨H, n, .inl e2, D.2.2.1⟩
    have fr := ((L j hj).from W A al Kj R.link.2.1 (by have := o.streams; rwa [eb] at this) wire.1).1.cases (firmMirrored_holds _ F)
    simp only [e2] at fr
    have cv := (L j hj).pace.base.2.2.points _ t
    rw [(L j hj).same.2.1] at cv
    rw [← cv, ← (L j hj).same.2.2.2.2.1] at fr
    rw [← (L j hj).same.2.2.2.2.1] at t
    rw [eb, show point C { b with x := (e j).x.mem } a.val 0 = _ from point_kept (v := ⟨{ b with x := (e j).x.mem }, 0, [], fun _ => 0⟩) t 0]
    simp [fr, wire.2.1, Honest.Rows.allDrawn_eq e2, Honest.Rows.drawnAt, zero, drawnOn, e2]
  by_cases ex : ∃ (s : ℕ) (a : Wire), (testAt b.P 0 i).rows.val[s]? = some (some a)
  swap
  · exact ⟨0, fun s a e => absurd ⟨s, a, e⟩ ex⟩
  obtain ⟨s0, a0, e0⟩ := ex
  obtain ⟨H, n, eH, -⟩ := each s0 a0 e0
  refine ⟨β (region b.P H.val) n.val, fun s a q => ?_⟩
  obtain ⟨H', n', eG, z⟩ := each s a q
  obtain ⟨rfl, same⟩ := (Si.tests _ (Batch.Proof.Safe.bang_mem r.1) _ (Batch.Proof.Safe.bang_mem (by simpa [ringsOf] using hi))).2 _ (.head _) a a0 H' H n' n
    (List.mem_of_getElem? q) (List.mem_of_getElem? e0) eG eH
  rw [same] at z
  exact z
theorem yields : Yields aes b U e E T G :=
  ⟨fun j hj => let ⟨_, L⟩ := last_of W A al h hj
    ⟨L.opened.1, L.opened.2, L.same.2.2.2.1, L.same.2.2.2.2.1 ▸ L.same.2.1 ▸ L.pace.base.2.2.points⟩,
    fun _ hd hj _ hl _ hz => deals W A al h hd hj hl hz, fun _ hj i c _ ha sd _ hn => sums W A al h hj i c ha sd hn,
    fun C K _ hi ei => blinds W A al h C K hi ei⟩

end Refine.SeedEngineFirm.Dispute.Owner.Wires
