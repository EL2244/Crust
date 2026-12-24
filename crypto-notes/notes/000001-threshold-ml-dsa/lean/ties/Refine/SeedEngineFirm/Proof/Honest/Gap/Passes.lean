import Refine.SeedEngineFirm.Proof.Honest.Gap.Holds
import Refine.SeedEngineFirm.Proof.Honest.Gap.Wide
import Refine.SeedEngineFirm.Proof.Honest.Whole
/-! # An honest batch passes its tally -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends Blind stands Ringed)
open Refine.SeedEngine.Batch.Check (ListOn)
open Round (told_z)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {w : ℕ} {m : ℕ → Bytes} {t : Test} {L : Line}

/-! ## The lanes of a line -/
theorem list_on {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) (B : Batch.Reading A) {c s S d y v} (l : (B.lanes v).length = c)
    (h : B.Shares c s S d y ((B.lanes v).getD · 0)) : ((B.lanes v).map φ).length = c ∧
      ListOn (φ <| B.point ·) (φ <| B.slot ·) S s d (fun j => (B.lanes (y j)).map φ) ((B.lanes v).map φ) :=
  ⟨by simpa using l, fun j hj => by simp [h.1 j hj, l], fun i => by
    simpa only [getD_map0 _ (map_zero φ)] using (Later.each_lane (A := B) (V := B.lanes v) (l ▸ h) i).map φ⟩
theorem small_on (F : FirmOk P) : InRing P t fun C pt slot => ∀ ring, C.narrow ring → (∀ n, ring ≠ .Z n) → ∀ c s y v,
    Shared P ring c s (preparers P) P.terms.f.val y v → (C.lanes v).length = c ∧ AllOn pt slot P s (fun j => C.lanes (y j)) (C.lanes v) := by
  have hm := F.toFramed.degree
  unfold InRing
  split
  · rintro _ rfl - c s y v a
    have := list_on (.id _) (readE P) ((Round.Values.told (m := deg P) a.1 okBit).has hm).2 a.2.2
    simp only [RingHom.coe_id, List.map_id_fun, id] at this
    exact this
  · rintro _ rfl - c s y v a
    exact list_on toF readQ ((Round.Values.told (m := deg P) a.1 okQ).has hm).2 a.2.2
  · exact fun _ ⟨n, e, _⟩ c => absurd e (c n)
  · rintro _ rfl - c s y v a
    exact list_on Later.toT readS ((Round.Values.told (m := deg P) a.1 okS).has hm).2 a.2.2
theorem wide_on (F : FirmOk P) {c} (I : TestIn P c t) : InRing P t fun C pt slot => ∀ n, C.narrow (.Z n) → ∀ c s y v,
    let On (n : Usize) (v : Vec) := Shared P (.Z n) c s (preparers P) P.terms.f.val y v
    let Lies (a) (v : Vec) := (C.lanes v).length = c ∧ Under pt slot P a s (fun j => C.lanes (y j)) (C.lanes v)
    (∀ j ∈ members (preparers P), ∃ h l, y j = .two h l ∧ ∀ a ∈ l, Wide.Img (deg P) h a) → (On n v → Lies (C.shift (.Z n)) v) ∧
      ∀ u, On (Build.word (firmBits P)) u → (∀ e, On n e → v = e) →
        Lies 1 u ∧ ∀ r, C.shift (.Z n) * (C.lanes u).getD r 0 = C.shift (.Z n) * (C.lanes v).getD r 0 := by
  have hm := F.toFramed.degree
  have r := Track.rules F I
  unfold InRing
  split
  iterate 2 exact fun _ c => nomatch c
  swap
  · exact fun _ c => nomatch c
  rename_i N e
  simp only [e] at r
  have top := F.rings.1
  obtain rfl : Build.word (firmBits P) = N := UScalar.eq_of_val_eq ((Build.word_val (by omega)).trans r.1.symm)
  generalize Build.word (firmBits P) = N at r
  rintro n ⟨_, ⟨⟩, p, le⟩ c s y v On Lies H
  have held {k : Usize} {v} (a : On k v) j (hj : j ∈ members (preparers P)) : Held (deg P) k.val (y j) :=
    let ⟨h, l, q, i⟩ := H j hj; ⟨h, l, q, by have := (a.2.1 j hj).1; rwa [q] at this, i⟩
  refine ⟨fun a => under_wide hm p le (by omega) (held a) a, fun u a val => ⟨?_, fun i => ?_⟩⟩
  · have := under_wide hm r.2.1 le_rfl (by omega) (held a) a
    rwa [Nat.sub_self, pow_zero] at this
  obtain ⟨l, ll, rfl⟩ := told_z (Round.Values.told (m := deg P) a.1 (okZ r.2.1 (by omega)))
  rw [val _ (shared_down hm p le (by omega) a ll)]
  exact kill le (((lifted_down hm p le (held_numbers hm r.2.1 le l)).2 i).trans (Eq.trans (by rw [ls_numbers le, ls_numbers le_rfl])
    ((lifted_down hm p le (held_numbers hm p le_rfl l)).2 i).symm))
theorem row_ring (h : Slots.LineOk P L) (st : L.form.star = none) {s} (e : L.slot = some s) (hw : w ∈ rowWires L) : (node P w).ring = L.ring := by
  obtain ⟨-, a, b, c⟩ := h
  simp only [e] at c
  simp only [rowWires, reads, starWires, st, nats, List.mem_append, List.mem_map, List.mem_flatMap, Option.mem_toList, Option.toList_none,
    List.flatMap_nil, List.not_mem_nil, or_false, List.mem_cons] at hw
  rcases hw with q | ⟨u, (q | q) | ⟨d, q, rfl | rfl⟩, rfl⟩
  exacts [(c.2.1.2.2 w q).2.1, (c.2.2.2.1 u q).2.1, (b u q).1.2.1, (a d q).1.2.2.2.2.2.1, (a d q).2.1.2.1]
theorem row_cases (hw : w ∈ rowWires L) : w ∈ nats L.parts.val ∨ w ∈ rowWires { L with parts := .new _ } := by
  simp only [rowWires, nats, List.map_append, List.mem_append, show (alloc.vec.Vec.new Usize).val = [] by simp, List.map_nil, List.not_mem_nil, or_false] at hw ⊢
  tauto
/-- The test with one line of t. -/
def one (t : Test) (a : Usize) : Test := { t with small := Build.vec [a], whole := .new _, lasts := .new _ }
theorem order_one (a : Usize) : Slots.order (one t a) = [a.val] := by simp [Slots.order, one, Build.vec_val, nats]

/-! ## Values modulo 2^n in the bits in which their points are held -/
def Widened (T : Table) (P : Plan) (w : ℕ) (e : Vec) : Prop := (∃ n, (node P w).ring = .Z n) ∧
  Shared P (.Z (Build.word (firmBits P))) (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) e
def wide (T : Table) (P : Plan) : Table := { T with values := fun w => if h : ∃ e, Widened T P w e then h.choose else T.values w }
theorem wide_other (h : ∀ n, (node P w).ring ≠ .Z n) : (wide T P).mem.points w = T.values w := dif_neg fun ⟨_, ⟨n, e⟩, _⟩ => h n e
theorem together_wide {o} (h : Course aes k T P x D o) : Together aes k (wide T P) P x D o := by
  induction h with
  | start c s q held coins x m F lq e => exact .start P c s q held coins x m F lq e
  | send x D m y _ e ih => exact .send _ _ _ _ _ ih fun j hj => ⟨(e j hj).1, (within (e j hj).2 :)⟩
  | reply x D m b replies D' y _ a e ih => exact .reply _ _ _ _ b replies _ _ ih a fun j hj => ⟨(e j hj).1, (within (e j hj).2 :)⟩
  | alone x D j y _ hj a _ ih => exact .alone _ _ _ _ _ ih hj a
  | given x D o i v _ g ih => exact .given _ _ _ _ _ _ ih g
section
variable (W : Words64) {X : Ext} (A : Aes X aes) (S : Aligns X) (G : Goes aes k T P x D (some m))
  (hd : ∀ j ∈ members (preparers P), (x j).done + 1 = rounds P) {n : Usize} (r : (node P w).ring = .Z n) (s : StandsBy P w P.weighed.val)
include W A S G hd r s
theorem held_last {j} (hj : j ∈ members (preparers P)) : ∃ h l, T.points j w = .two h l ∧ ∀ a ∈ l, Wide.Img (deg P) h a := by
  have C := (stands W A S (together G.course) G.keys).1
  have b := in_a_batch G.course
  obtain ⟨c, -, q, late⟩ := commit_late C.firm b
  have := hd j hj
  rcases stage W A S G.keys G.course with J | ⟨d, u, pa, e, h | ⟨z, U, c⟩⟩
  · have := (((C.good hj).2 (now_eq (J j hj).1 nofun).1).1 (now_eq (J j hj).1 nofun).2).2.2.1
    omega
  · have := (h j hj).2.2; have := e j hj; omega
  have g := pa.common.good hj
  obtain ⟨p, dn, now, -⟩ := U.all.state j hj
  have Q := Whole.prepared g now (U.all.sent j hj).1
  obtain ⟨⟨_, R⟩, -⟩ := vector_length W A S (G.keys.2 j hj) (pa.common.each j hj).1 now (U.all.sent j hj).1 (U.each j hj).1
  have St := R.store
  have M := Q.after.mems
  have V := Q.after.waits
  have := e j hj
  rw [Q.keeps.1.1, p] at St M V
  rw [Q.keeps.2.1] at M V
  have th := Safe.there M V (Safe.free_stands b s) (by have := s.2.1; omega) (fun _ => by have := s.2.1; omega)
  obtain ⟨a, h, -, v, -⟩ := (r ▸ St.point s.1).z th
  refine ⟨h, _, ((cover_before g now (U.all.sent j hj).1 (U.each j hj).1 (c j hj)).points w (p ▸ free s) th).symm.trans v, fun _ q => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 q
  exact ⟨_, rfl⟩
/-- If the check folds, points are held in its bits and shared in them. -/
theorem widened (g : GivenOn T P) (f : P.parties.folds) : ∃ e, Widened T P w e := by
  have F := (Whole.together_plan (together G.course)).1
  have b := in_a_batch G.course
  have B := batch_of F b
  have top := F.rings.1
  have en := Build.word_val (n := firmBits P) (by omega)
  obtain ⟨rid, H⟩ := seen_last W A S G hd
  obtain ⟨setup, seed, O⟩ := G.keys.1
  have N := F.nodes w s.1
  rcases Safe.op_cases P w with e | e | ⟨Q, i, e⟩ | e
  · have gw : w ∈ givens P := by simp [givens, s.1, e]
    have own := (G.rules.given w gw).resolve_right fun ⟨d, hd, c⟩ => by
      have D := ((Parts.list_shown F hd).1.dealers d hd).rows
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl
      exacts [(nomatch r.symm.trans D.1.1.2.1), (nomatch r.symm.trans D.2.1.1.2.1), (nomatch r.symm.trans D.2.2.1.1.2.1), nomatch r.symm.trans D.2.2.2.1.2.1]
    have := (B.search.plain.2.2 w own).2.2 n r
    have q := g w gw own
    rw [SharedIn, r, (UScalar.eq_of_val_eq (by rw [en, this.1, this.2 e]) : n = Build.word (firmBits P))] at q
    exact ⟨_, ⟨n, r⟩, q⟩
  · obtain ⟨j, hj⟩ := Whole.someone F
    have := ((H j hj).2.2 w s.1 (node_eq s.1 ▸ B.ready.1 _ (List.getElem_mem s.1)) (by simp [e]) (by simp [e])).cases (firmMirrored_holds P F)
    simp only [e] at this
    obtain ⟨a, ha, -⟩ := this
    exact absurd r (((firmMirrored_holds P F).kept w a ha).2.2 n)
  · replace e := e.resolve_right (Safe.no_second F s.1 Q i)
    have q := N.2.2.2.2
    rw [e] at q
    have zero := (B.draw.2.regions _ (region_eq q.1 ▸ List.getElem_mem q.1 : region P Q.val ∈ _)).1
    have fr := F.rings.2 _ (node_eq s.1 ▸ List.getElem_mem s.1)
    simp only [r, FirmRing, PlainRing, ShortRing, reduceCtorEq, false_or, false_and, or_false, Ring.Z.injEq] at fr
    obtain ⟨_, p, rfl, le⟩ := fr
    refine ⟨_, ⟨n, r⟩, q.2.2.2.1.resolve_right (by simp [r]) ▸ Whole.shared_more ((drawsShare aes P setup seed _ k rid (fun _ => True) (fun _ => T.mem)
      F O w s.1 Q i e trivial).2.1 n _ r (by omega) ?_) (fun _ => id) le_rfl fun j hj => ?_⟩
    · simp only [en, heldBits, r, held, f, if_true, checkBits, F.kind.2.2.2.1, List.map_nil, List.foldr_nil]
      change firmBits P ≤ if _ then min 32 (max n.val (firmBits P)) else max n.val (firmBits P)
      split
      exacts [le_min (by omega) (le_max_right ..), le_max_right ..]
    · have := ((H j hj).2.2 w s.1 (node_eq s.1 ▸ B.ready.1 _ (List.getElem_mem s.1)) (by simp [e])
        fun a b c => s.2.2.2 a b (.inl c)).cases (firmMirrored_holds P F)
      simp only [e] at this
      simp [this, Rows.allDrawn_eq e, Rows.drawnAt, zero, drawnOn, e]
  · exact nomatch r.symm.trans (Batch.Proof.Safe.local_bit N e)
end

/-! ## Places -/
theorem backs (F : FirmOk P) (b : P.run = false) (R : Slotted P) (H : Wired T P) {s} (hs : s ∈ P.steps.val) :
    Backs T P s ∧ (s.form.isSome → ∀ o ∈ s.out, SharedIn T P s.slot.val o.val) := by
  have B := batch_of F b
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  have ok := F.steps p hp
  refine ⟨fun f hf => ?_, fun hf o ho => ?_⟩
  · obtain ⟨-, L, hL, rfl, e1, e2, e3⟩ := B.flow.forms _ hs f hf
    have st := (B.flow.lines L hL).1
    obtain ⟨a, c⟩ := R.places _ hs _ hf
    refine ⟨fun w hw => (a w hw).1 ▸ ?_, fun w hw => shared_in H (fun c => ?_) (st w (List.mem_append_right _ ?_)), ?_⟩
    · rcases List.mem_append.1 hw with q | q
      · rcases List.mem_append.1 q with q | q
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 q
          have hu := Option.mem_toList.1 hu
          refine (if_neg (a _ hw).2).mp (H _ (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1.1 fun _ _ e => .inr ?_)
          exact (B.flow.masks p hp u hu).1.resolve_right fun ⟨⟨_, c⟩, _⟩ => nomatch c.symm.trans e
        · exact shared_in H (a w hw).2 (st w (List.mem_append_left _ q))
      · refine shared_in H (a w hw).2 (st w (List.mem_append_right _ ?_))
        simp only [dotWires, e3, ← e1, Option.elim_none] at q
        simp only [nats, List.map_append, List.mem_append, List.map_flatMap]
        exact .inr q
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      obtain ⟨-, -, -, l, i, -⟩ := ok.2.2.2.2.2.2.2.2.2.2.1.2 u hu
      have := i.2.1.symm.trans (last_is F c).2
      rcases l with l | l | l <;> cases l.symm.trans this
    · simp only [nats, List.map_append, List.mem_append, e2]
      exact .inl (.inr hw)
    · simpa [e3, B.search.plain.2.1 L hL] using c
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨m, -, op, -⟩ := Batch.Proof.Safe.out_facts ok ho
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 m
    rw [← ((R.places _ hs f hf).1 a.val (by simp [nats, ha])).1, ← (R.masks _ hs).1 a ha o ho]
    exact (if_neg fun c => nomatch op.symm.trans (last_is F c).1).mp (H _ (ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o ho).1 (by simp [op]))

/-! ## The tally -/
theorem batch_passes : BatchPasses := fun W X aes A S P k T x D m G sited hd V g claims ties => by
  have F := (Whole.together_plan (together G.course)).1
  have b := in_a_batch G.course
  have B := batch_of F b
  have R := G.rules
  have H := wires_shared W X aes A S P k T x D m G hd V g
  obtain ⟨setup, seed, O⟩ := G.keys.1
  obtain ⟨c, ec, er, late⟩ := commit_late F b
  have past s (hs : s ∈ P.steps.val) j (hj : j ∈ members (preparers P)) : s.round.val ≤ (x j).done := by
    obtain ⟨c', e', -, -, -, q, -⟩ := B.tally
    cases e'.symm.trans ec
    have := q s hs; have := hd j hj; omega
  have link := link_holds W X aes A S P k T x D _ G (fun j hj => by have := hd j hj; omega) H 0 (by simp [ec])
  have sound : Sound (wide T P) P 0 x := fun i hi => by
    intro t
    have I := IsRing.test (z := (0, i)) ⟨by simp [ec], hi⟩ F
    have hc : (tallies P)[0]! ∈ tallies P := by simp [ec]
    have ht : t ∈ (tallies P)[0]!.tests.val := bang_mem (by simpa [ringsOf] using hi)
    obtain ⟨_, _, _, C, pt, slot, mk, Q⟩ := Whole.ring_cases F hc ht
    have small := (Q.inRing _).1 (small_on (t := t) F)
    have wideOn := (Q.inRing _).1 (wide_on F I)
    have hL n (hn : n ∈ Slots.order t) : line P n ∈ P.lines.val := line_mem ((Safe.test_facts I).1 n hn)
    have kind n (hn : n ∈ Slots.order t) : C.narrow (line P n).ring ∨ (line P n).ring = C.whole :=
      (List.mem_append.1 hn).imp (fun c => (Q.ok.small n c).2.1) fun c => (Q.ok.whole n c).2.1
    have st n hn := B.search.plain.2.1 _ (hL n hn)
    have wire n (hn : n ∈ Slots.order t) {s} (e : (line P n).slot = some s) w (hw : w ∈ rowWires (line P n)) : ¬ IsLast P w ∧
        (w ∈ rowWires { line P n with parts := .new _ } → (node P w).slot = s) := by
      have := R.lines _ (hL n hn)
      simp only [e] at this
      refine ⟨(row_cases hw).elim (fun q c => ?_) fun q => (this w q).2, fun q => (this w q).1⟩
      have l := (F.formed _ (hL n hn)).2.2 fun z => by simp [z, nats] at q
      have := (row_ring (Q.ok.lines n hn) (st n hn) e hw).symm.trans (last_is F c).2
      rcases l with l | l | l <;> cases l.symm.trans this
    have big n (hn : n ∈ Slots.order t) {s} (e : (line P n).slot = some s) {z} (r : (line P n).ring = .Z z) w (hw : w ∈ rowWires (line P n)) :
        ((C.lanes ((wide T P).mem.points w)).length = (node P w).count.val ∧ Under pt slot P (scale C t (line P n) w) (node P w).slot.val
          (fun j => C.lanes (T.points j w)) (C.lanes ((wide T P).mem.points w))) ∧
        ∀ q, C.shift (.Z z) * (C.lanes ((wide T P).mem.points w)).getD q 0 = C.shift (.Z z) * (C.lanes (T.values w)).getD q 0 := by
      have rw' := (row_ring (Q.ok.lines n hn) (st n hn) e hw).trans r
      have sb := (B.flow.lines _ (hL n hn)).1 w hw
      have nl := (wire n hn e w hw).1
      obtain ⟨a1, a2⟩ := wideOn z (r ▸ (kind n hn).resolve_right fun c => Q.sited.whole.2 z (c.symm.trans r)) (node P w).count.val (node P w).slot.val
        (T.points · w) (T.values w) fun j hj => held_last W A S G hd rw' sb hj
      by_cases ex : ∃ e, Widened T P w e
      · rw [show (wide T P).mem.points w = ex.choose from dif_pos ex]
        obtain ⟨⟨l, u⟩, q⟩ := a2 _ ex.choose_spec.2 fun e a => V w sb.1 e ((if_neg nl).mpr (rw' ▸ a))
        exact ⟨⟨l, Track.Under.mono u (one_dvd _)⟩, q⟩
      rw [show (wide T P).mem.points w = T.values w from dif_neg ex]
      refine ⟨?_, fun _ => rfl⟩
      rw [scale, if_neg, r]
      · exact a1 (by have := shared_in H nl sb; rwa [SharedIn, rw'] at this)
      rintro (⟨d, q, -⟩ | ⟨q, -⟩)
      · rcases ((Q.ok.lines n hn).2.1 d q).1.1 with c | c <;> cases r.symm.trans c
      · exact ex (widened W A S G hd rw' sb g (R.levels _ hc t ht q))
    have same n (hn : n ∈ Slots.order t) (nz : ∀ z, (line P n).ring ≠ .Z z) w (hw : w ∈ rowWires (line P n)) : (wide T P).mem.points w = T.values w := by
      refine wide_other ?_
      cases e : (line P n).slot with
      | some s => exact row_ring (Q.ok.lines n hn) (st n hn) e hw ▸ nz
      | none =>
        obtain ⟨-, d, p, q⟩ := Q.ok.lines n hn
        simp only [e] at q
        obtain ⟨-, q1, q2, q3, -, a, ha, i⟩ := q
        obtain ⟨-, q4, q5⟩ := whole_k I hn ((F.lines _ (hL n hn)).2.2.1 e)
        obtain rfl : w = a.val := by simpa [rowWires, reads, formWires, starWires, nats, q1, q2, q3, q4, q5, show _ = some a from ha] using hw
        exact i.2.1 ▸ nz
    refine (Q.inRing _).2 ⟨⟨fun n hn => ?_, fun a ha => ?_⟩, fun n hn => ?_, (Q.inRing _).1 ((link i hi).2 ties)⟩
    · dsimp only
      split
      · next s e =>
        refine ⟨fun w hw => ?_, fun w hw => (Classical.em _).symm.imp_right fun q => (wire n hn e w (List.mem_append_right _ ?_)).2 ?_, fun _ _ _ _ => rfl⟩
        · rw [show (if w ∈ nats (line P n).parts.val then (node P w).slot.val else s.val) = (node P w).slot.val from ite_eq_left_iff.2 fun q =>
            congrArg _ ((wire n hn e w hw).2 ((row_cases hw).resolve_left q)).symm]
          have sh := shared_in H (wire n hn e w hw).1 ((B.flow.lines _ (hL n hn)).1 w hw)
          rw [SharedIn, row_ring (Q.ok.lines n hn) (st n hn) e hw] at sh
          unfold WireOn lanesIn
          by_cases z : ∃ z, (line P n).ring = .Z z
          · obtain ⟨z, r⟩ := z
            simp only [if_neg fun c : (line P n).ring = C.whole => Q.sited.whole.2 z (c.symm.trans r)]
            exact (big n hn e r w hw).1
          rw [same n hn (not_exists.1 z) w hw]
          split
          · next q =>
            have := (Q.reads.lists (F.nodes w ((B.flow.lines _ (hL n hn)).1 w hw).1).2.1 (Q.ok.ring.trans q.symm ▸ sh)).2
            exact ⟨this.1, _, this.2, fun _ _ => rfl⟩
          · next q =>
            have := small _ ((kind n hn).resolve_right q) (not_exists.1 z) _ _ _ _ sh
            exact ⟨this.1, _, this.2, fun _ _ => rfl⟩
        · simp only [nats, List.map_append, List.mem_append]
          exact .inl (.inr hw)
        · simp only [rowWires, nats, List.map_append, List.mem_append] at q ⊢
          exact q.imp_right fun q => .inl (.inl q)
      · next e =>
        intro a ha s hs
        have r := (F.lines _ (hL n hn)).2.2.1 e
        have l := R.lines _ (hL n hn)
        simp only [e] at l
        have := ((if_pos (l a ha)).mp (H a.val ((B.flow.lines _ (hL n hn)).1 _ (Rows.row_linear ha)).1 (by simp [(last_is F (l a ha)).1]))).2 s hs
        rw [same n hn (by simp [r]) _ (Rows.row_linear ha)]
        refine (Q.inRing fun C pt slot => On pt slot P s P.terms.f.val (fun j => (C.values (T.points j a.val)).getD s 0) ((C.values (T.values a.val)).getD s 0)).1 ?_
        simp only [InRing, show t.ring = .K from (whole_k I hn r).1]
        exact this
    · obtain ⟨-, i, -⟩ := Q.ok.lasts.2.2.2 a ha
      obtain ⟨-, -, -, sl, dr, -⟩ := I.lasts a ha
      rw [b] at dr
      have sh := (if_neg fun c => by obtain ⟨_, _, e | e, -⟩ := dr <;> cases e.symm.trans (last_is F c).1).mp (H _ i.1 fun _ _ _ => .inr dr)
      rw [i.2.1, i.2.2, sl, ← Q.ok.ring] at sh
      simp only [Slots.head, wide_other (T := T) fun z => i.2.1 ▸ Q.sited.whole.2 z]
      exact (Q.reads.lists one_pos sh).2.2.2 0
    obtain ⟨a, rfl⟩ : ∃ a : Usize, a.val = n := by
      rcases List.mem_append.1 hn with c | c <;> exact let ⟨a, _, e⟩ := List.mem_map.1 c; ⟨a, e⟩
    have sole {p : ℕ → Prop} (h : p a.val) : ∀ n ∈ Slots.order (one t a), p n := by simpa [order_one] using h
    have hold : RowsHold C P (one t a) T.mem := by
      refine (Q.inRing fun C _ _ => RowsHold C P (one t a) T.mem).1 ?_
      by_cases c1 : ∃ s ∈ P.steps.val, Repeats (line P a.val) s
      · obtain ⟨s, hs, c⟩ := c1
        have f : s.form.isSome := by rw [c.1]; rfl
        exact placeRows W X aes A S P setup seed k T x D _ O G.keys.2 sited (together G.course) _ hc t ht _ (sole ⟨hn, s, hs, c, past s hs,
          (backs F b R H hs).1, repliesShow W X aes A S P setup seed k T x D _ O G.keys.2 (together G.course) (fun s hs => (backs F b R H hs).1) s hs f
            (past s hs), (backs F b R H hs).2 f⟩)
      by_cases c2 : ∃ d ∈ dealers P, OfDealer d (line P a.val)
      exacts [(link i hi).1 _ (sole ⟨hn, c2⟩), claims _ hc t ht _ (sole ⟨hn, by simpa using c1, by simpa using c2⟩)]
    by_cases z : ∃ z, (line P a.val).ring = .Z z
    swap
    · exact Whole.rowsHold_congr hold ⟨sole ⟨fun w hw => (same _ hn (not_exists.1 z) w hw).symm, fun _ _ => rfl⟩, by simp [one]⟩ _ (by simp [order_one])
    obtain ⟨z, r⟩ := z
    have := hold a.val (by simp [order_one])
    obtain ⟨q1, q2⟩ := (F.lines _ (hL _ hn)).2.2.2.2 z r
    have q3 : (line P a.val).dot = none := Option.eq_none_iff_forall_ne_some.2 fun d q => by
      rcases ((Q.ok.lines _ hn).2.1 d q).1.1 with c | c <;> cases r.symm.trans c
    dsimp only at this ⊢
    split at this
    swap
    · next e => exact nomatch r.symm.trans ((F.lines _ (hL _ hn)).2.2.1 e)
    next s e =>
    simp only [q2, q3, Option.elim_none, List.map_nil, List.sum_nil, add_zero] at this ⊢
    refine fun q hq => (row_under (a := (wide T P).mem) (b := T.mem) (st _ hn) q1 rfl fun w hw => ?_).trans (this q hq)
    simp only [Track.entry_eq Q.sited, lanesIn, if_neg fun c : (line P a.val).ring = C.whole => Q.sited.whole.2 z (c.symm.trans r)]
    exact r ▸ (big _ hn e r w (List.mem_append_left _ (List.mem_append_left _ hw))).2 q
  obtain ⟨replies, D', e1, e2, e3⟩ := tallyPasses W X aes A S P setup seed k _ x D m (rounds P) 0 [] O G.keys.2 sited (together_wide G.course) hd
    (by simp [revealIn, commitIn, ec, ← er]) sound (B.alone.2.2.1 _).symm
  refine ⟨replies, D', e1, e2, fun j hj a e => ((e3 B.alone.1 j hj a e).imp_right fun q => q.resolve_right ?_).symm⟩
  rintro ⟨c', hc', t, ht, -, q, -⟩
  have I := (Safe.tally_ok F hc').tests t ht
  obtain rfl : c' = 0 := by simpa [ec] using hc'
  have := I.weighed.1
  have := (Safe.test_facts I).2.1
  simp only [ec, List.getElem!_cons_zero] at *
  omega

end Refine.SeedEngineFirm.Honest.Gap
