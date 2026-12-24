import Refine.SeedEngineFirm.Proof.HonestSearch.Wraps
import Refine.SeedEngineFirm.Proof.HonestSearch.Start
import Refine.SeedEngineFirm.Proof.HonestSearch.Plain
/-! # The places of levels and of Open hold what the replay gives -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe SeedEngineFirm.Proof
open Honest (Beside)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {E : Desk} {x : Member}

variable {i : ℕ} {carried : ℕ → Option R}

/-- The premises on a party at the end, in the ring of test i. -/
structure AtEnd (X : Ext) (C : Dead R T) (I : field.Whole T) (aes : Cipher) (d : Dying) (E : Desk) (x : Member) (i : ℕ) : Prop where
  base : Words64 ∧ Aes X aes ∧ Aligns X ∧ Either d.k
  ended : Ended aes d E x
  owed : Owed d
  laws : Laws C d.b.P I
  facts : Facts d.b d.views.val.length
  ring : IsRing x.plan (0, i) ∧ (testAt x.plan 0 i).ring = C.whole
  store : ∃ s, Stands d.b.P s d.b.x
  shown : Shown d.b
  test : Slots.TestOk C.toField x.plan (testAt x.plan 0 i) ∧ Slots.Passed C.toField (testAt x.plan 0 i) d.views 0
variable {X : Ext}
theorem part_handed {y : Member} {p} (k : (step y.plan p).kind = .Kept ∨ (step y.plan p).kind = .Open) (f : (step y.plan p).form = none)
    (pa : (step y.plan p).parts.val = []) : y.part p = Batch.term y.plan y.mem.points (step y.plan p) (y.mem.handed p) y.me := by
  unfold Party.part
  rcases k with k | k <;> simp only [k, pa, List.foldl_nil]
theorem no_parts {P : Plan} (h : FirmOk P) {p} (hp : p < P.steps.val.length) (f : (step P p).form = none) :
    (step P p).parts.val = [] ∧ (step P p).packed = none := by
  have ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, pa⟩, _, _, _, _, _, pk, _⟩ := h.steps p hp
  exact ⟨List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa [f] using (pa a ha).2.2.1,
    Option.eq_none_iff_forall_not_mem.2 fun a ha => by simpa [f] using (pk a ha).2.2.2.1⟩
theorem left_after {P : Plan} {t m views σ} (ht : Slots.TestOk C.toField P t) (pa : Slots.Passed C.toField t views 0) (h0 : t.blocks.val ≠ [])
    (e : Slots.after C.toField P t m views 0 false t.levels.val.length = some σ) (s : ℕ) :
    Slots.left C.toField σ m s = σ[s]?.elim 0 fun p => (p m.points).xw.getD 0 0 := by
  obtain ⟨l, el⟩ : ∃ l, t.levels.val.length = l + 1 := Nat.exists_eq_succ_of_ne_zero (by rw [ht.levels.1]; simpa using h0)
  have ap : (t.split && l == 0) = false := by
    cases sp : t.split
    · rfl
    · have := (ht.counts.2.2.2 sp).2.1; have := ht.levels.1; simp; omega
  rw [el, Slots.after] at e
  obtain ⟨τ, -, e⟩ := Option.bind_eq_some_iff.1 e
  rw [Slots.fold, Option.map_map] at e
  obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
  dsimp only [Function.comp]
  simp only [if_neg (pa l (by omega) a ea), Option.getD_some, Slots.left, ap, Slots.next, List.getElem?_mapIdx]
  cases τ[s]? with
  | none => rfl
  | some p => exact (first_entry _ (by simp [Parts.next])).1

theorem faithful_lasts (h : AtEnd X C I aes d E x i) : let v := viewIn C d.b i; let o := ownIn C aes d carried i
    ∀ a ∈ v.t.lasts.val, Sent C v o (fun r j => (E.log.getD r []).getD j []) a.place.val 0
      (C.weight v.P.terms (step v.P a.place.val).senders.val o.me a.slot.val * o.replay.x.getD a.slot.val 0) := by
  intro v o a ha
  obtain ⟨W, A, al, K⟩ := h.base
  obtain ⟨r, er⟩ := h.ring
  have h1 := h.ended.same.1
  have fo := (reached_good h.ended.reached).1.1
  have b := h.ended.done.2.1
  replace ha : a ∈ (testAt x.plan 0 i).lasts.val := h1 ▸ ha
  have T : TestIn x.plan (tallies x.plan)[0]! (testAt x.plan 0 i) := r.test fo
  obtain ⟨⟨⟨lp, kd, rg, ct⟩, sd, fm, sl⟩, r1, r2, -⟩ := T.lasts a ha
  have cm := (batch_tally fo b).2.1
  obtain ⟨u, eu, F, po⟩ := posted_of W A al K h.ended h.owed (s := (step x.plan a.place.val).round.val) (by omega) (by omega) C carried i
  obtain ⟨f, w⟩ := wraps_of (h1 ▸ h.laws.known) er
  obtain ⟨np, pk⟩ := no_parts fo lp fm
  by_cases sn : Sends (step x.plan a.place.val) o.me
  swap
  · have := plain_whole (v := v) (y := u) (i := 0) h.laws h.facts (fun _ => po) (h1 ▸ eu.symm) (h1 ▸ ⟨lp, by omega, .inr (.inl kd)⟩) (h1 ▸ pk)
      (h1 ▸ rg.trans er)
    obtain ⟨q, c, ec, -⟩ := this
    exact ⟨q, c, ec, fun t => absurd ((carrier_facts h.facts q.1 ec).2.2.2.1 ▸ t) (h1 ▸ sn)⟩
  obtain ⟨n, -, fz⟩ := po.frozen
  obtain ⟨c, hc, c0, ci, lv, tw, σ, e1, e2, li⟩ := claims_end h.ended F ⟨rfl, rfl⟩ (h1 ▸ still_of (h1 ▸ fo) fz (by omega)) r w (by omega) (by omega)
  obtain ⟨f1, f2, -⟩ := F.same
  have me : o.me = u.me := h.ended.same.2.2.2.1.trans f2.symm
  have hd := F.hands c hc a.place.val _ (.inr ⟨a, by rw [f1, c0, ci]; exact ha, f1 ▸ eu.symm, f1 ▸ me ▸ sn, rfl, rfl⟩)
  have ms : (step x.plan a.place.val).mask = none := by
    have S := (fo.steps _ lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [kd] at S; exact S.1.1
  convert plain_whole (v := v) (y := u) (i := 0) h.laws h.facts (fun _ => po) (h1 ▸ eu.symm) (h1 ▸ ⟨lp, by omega, .inr (.inl kd)⟩) (h1 ▸ pk)
    (h1 ▸ rg.trans er) using 1
  rw [part_handed (f1 ▸ .inr kd) (f1 ▸ fm) (f1 ▸ np), hd, e2, f1, w.left]
  have cnt := (test_facts T).2.1
  rw [min_eq_right (by omega), ← cnt] at lv
  have sl' : a.slot.val < x.plan.terms.slots.val := sl ▸ (fo.steps _ lp).2.2.2.2.2.2.2.1
  simp only [Batch.term, Batch.masked, fm, ms, Option.elim_none, w.scale, rg, er, if_neg w.whole.2.1, w.whole.2.2, Dead.lane, if_pos w.whole.1, w.back,
    List.map_cons, List.getD_cons_zero, sl, Slots.same_left li tw, ← me]
  rw [left_after h.test.1 h.test.2 (fun e => by simp [h.test.1.lasts.2.1 e] at ha) (lv ▸ e1)]
  simp only [o, v, ownIn, viewIn, Slots.replay, h1, ← lv, e1, Option.getD_some, getD_range_map, if_pos sl']

theorem faithful_nodes (h : AtEnd X C I aes d E x i) (st : Standing C (viewIn C d.b i) (ownIn C aes d carried i)) :
    let v := viewIn C d.b i; let o := ownIn C aes d carried i
    ∀ p ∈ v.t.levels.val.zipIdx, ∀ m < (step v.P p.1.val).count.val, let f := (factors C v o).getD 0 0
      Sent C v o (fun r j => (E.log.getD r []).getD j []) p.1.val m
        ((o.replay.levels.getD p.2 []).getD m 0 * f - f * (step v.P p.1.val).mask.elim 0 (point C v.toSeen ·.val m)) := by
  intro v o ⟨p, l⟩ hp m hm g
  obtain ⟨W, A, al, K⟩ := h.base
  obtain ⟨r, er⟩ := h.ring
  obtain ⟨h1, h2, h3, h4, -⟩ := h.ended.same
  have fo := (reached_good h.ended.reached).1.1
  have b := h.ended.done.2.1
  have T : TestIn x.plan (tallies x.plan)[0]! (testAt x.plan 0 i) := r.test fo
  have cnt := (test_facts T).2.1
  obtain ⟨hl, ep⟩ : l < (testAt x.plan 0 i).levels.val.length ∧ p.val = (nats (testAt x.plan 0 i).levels.val)[l]! := by
    obtain ⟨a, e⟩ := List.mem_zipIdx' (show (p, l) ∈ (testAt x.plan 0 i).levels.val.zipIdx from h1 ▸ hp)
    exact ⟨a, by rw [nats_get a, ← e]⟩
  obtain ⟨⟨⟨lp, kd, rg, ct⟩, sd, fm, sl⟩, ro⟩ := T.levels l (cnt ▸ hl)
  rw [← ep] at lp kd rg ct sd fm sl ro
  have wd := T.weighed.1
  have cm := (batch_tally fo b).2.1
  dsimp only at hm ⊢
  replace hm : m < (step x.plan p.val).count.val := h1 ▸ hm
  obtain ⟨u, eu, F, po⟩ := posted_of W A al K h.ended h.owed (s := (step x.plan p.val).round.val) (by omega) (by omega) C carried i
  obtain ⟨f, w⟩ := wraps_of (h1 ▸ h.laws.known) er
  obtain ⟨np, pk⟩ := no_parts fo lp fm
  obtain ⟨n, nd, fz⟩ := po.frozen
  obtain ⟨c, hc, c0, ci, lv, tw, σ, e1, e2, li⟩ := claims_end h.ended F ⟨rfl, rfl⟩ (h1 ▸ still_of (h1 ▸ fo) fz (by omega)) r w (by omega) (by omega)
  obtain ⟨f1, f2, -⟩ := F.same
  have me : o.me = u.me := h4.trans f2.symm
  have dl : u.done - (testAt x.plan 0 i).weighed.val = l := by omega
  rw [dl, min_eq_left (by omega)] at lv
  have hd := F.hands c hc p.val (c.claims.values x.plan (testAt x.plan 0 i) u.mem l u.me) (.inl (by rw [f1, c0, ci, dl]; exact ⟨hl, lv, ep, rfl⟩))
  obtain ⟨a, out, ea, eo⟩ := masked_of (fo.steps _ lp) (.inl kd)
  obtain ⟨pu, epu⟩ := Option.isSome_iff_exists.1 (has_public fo lp)
  have mv : (a, out) ∈ moves (step x.plan p.val) := mem_moves.2 (.inl ⟨ea, eo⟩)
  obtain ⟨w1, w2, -⟩ := (flows fo).wires _ lp _ mv
  have sn : Sends (step x.plan p.val) o.me := by
    have := (SeedEngine.Proof.mem_members.1 st.keys.1).2
    rw [Sends, sd]; exact h1 ▸ this
  -- the mask at the time of the message, and the reply
  obtain ⟨s1, S1⟩ := po.store
  obtain ⟨y1, ey1, l1⟩ := w.vec _ _ _ _ (by have := (h1 ▸ S1).point w1.1; rwa [w1.2.1, rg, er, w1.2.2] at this)
    ((po.there p.val (h1 ▸ (fo.mem_places (by omega) (by omega)).2 ⟨lp, eu.symm⟩) (h1 ▸ sn)).2 a (h1 ▸ ea))
  obtain ⟨s2, S2⟩ := h.store
  have sh := (public_in (fo.steps _ lp) pu epu).1
  obtain ⟨y2, ey2, l2⟩ := w.vec _ _ _ _ (by
    have := (h1 ▸ S2).publics.at sh.1 sh.2.2.2
    rwa [sh.2.1, rg, er, sh.2.2.1] at this) (h.shown _ (h1 ▸ sh.1))
  have mk := fz.masks p.val (h1 ▸ lp) (h1 ▸ eu.symm) (a, out) (h1 ▸ mv) pu (h1 ▸ epu)
  rw [if_pos (Nat.succ_le_of_lt nd), ey1, ey2, w.add] at mk
  have pt : point C d.b a.val m = y1.getD m 0 := by
    have k := st.points.2.2.2 (a.val, out.val, pu.val) (h1 ▸ mem_given.2 ⟨_, lp, _, mv, pu, epu, rfl⟩) m
    have no : maskOf d.b.P out.val = none := by
      rw [h1, maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
      intro z hz e
      obtain ⟨q, hq, c', hc', _, -, rfl⟩ := mem_given.1 hz
      exact ((flows fo).mask_op hq hc').1 ((show c'.1.val = out.val from of_decide_eq_true e) ▸ ((flows fo).wires _ lp _ mv).2.2.1)
    change point C d.b out.val m = point C d.b a.val m + C.lane (node d.b.P a.val).ring (d.b.x.publics pu.val) m at k
    rw [point, no] at k
    simp only [h1, w1.2.1, w2.2.1, rg, er, Dead.lane, if_pos w.whole.1, mk, ey2, w.back] at k
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith, List.getD_eq_getElem _ _ (by omega : m < y2.length)] at k
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (add_right_cancel k).symm
  have fg : g = C.weight x.plan.terms (preparers x.plan) o.me 0 := by
    have : (testAt x.plan 0 i).levels.val ≠ [] := List.ne_nil_of_length_pos (by omega)
    have z : 0 < x.plan.terms.slots.val := by rw [fo.senders.2.1]; omega
    simp only [g, factors, v, viewIn, View.t, h1, getD_range_map, if_pos z]
    erw [if_neg this, mul_one]
  convert plain_whole (v := v) (y := u) (i := m) h.laws h.facts (fun _ => po) (h1 ▸ eu.symm) (h1 ▸ ⟨lp, hm, .inl kd⟩) (h1 ▸ pk)
    (h1 ▸ rg.trans er) using 1
  rw [part_handed (f1 ▸ .inl kd) (f1 ▸ fm) (f1 ▸ np), hd, e2, f1, w.values, Slots.same_values li tw]
  have lV : (Slots.values C.toField x.plan (testAt x.plan 0 i) σ d.b.x l u.me).length = (step x.plan p.val).count.val := by simp [Slots.values, ct]
  simp only [Batch.term, Batch.masked, fm, ea, Option.elim_none, Option.elim_some, Vec.sub, ey1, w.neg, w.add, w.scale, rg, er, if_neg w.whole.2.1,
    w.whole.2.2, Dead.lane, if_pos w.whole.1, w.back, sl, sd, ← me]
  rw [List.getD_eq_getElem (List.map _ _) _ (by simp [← me] at lV ⊢; omega), List.getElem_map, List.getElem_zipWith, List.getElem_map, fg]
  rw [lv] at e1
  simp only [o, v, ownIn, viewIn, Slots.replay, h1, ea, Option.elim_some]
  erw [pt]
  rw [List.getD_eq_getElem (List.map _ _) [] (by simpa using hl), List.getElem_map, List.getElem_range, e1]
  simp only [preparers, h4, ← f2, Option.getD_some]
  rw [List.getD_eq_getElem _ _ (lV ▸ hm), List.getD_eq_getElem _ _ (l1 ▸ hm)]
  ring

end Refine.SeedEngineFirm.Dispute
