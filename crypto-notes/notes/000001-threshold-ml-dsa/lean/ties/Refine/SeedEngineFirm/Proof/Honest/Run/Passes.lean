import Refine.SeedEngineFirm.Proof.Honest.Run.Wires
import Refine.SeedEngineFirm.Proof.Honest.Gap.Passes
/-! # Each tally of an honest run passes -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Run
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
open Gap (small_on wide_on row_cases one order_one)
variable {P : Plan} {w : ℕ} {L : Line}

/-- All wires of a line with a slot lie in its ring. -/
theorem row_ring (h : Slots.LineOk P L) {s} (e : L.slot = some s) (hw : w ∈ rowWires L) : (node P w).ring = L.ring := by
  obtain ⟨-, a, b, c⟩ := h
  simp only [e] at c
  simp only [rowWires, reads, starWires, nats, List.mem_append, List.mem_map, List.mem_flatMap, Option.mem_toList, List.not_mem_nil, or_false,
    List.mem_cons] at hw
  rcases hw with (q | ⟨u, hu, q⟩) | ⟨u, (q | q) | ⟨d, q, rfl | rfl⟩, rfl⟩
  · exact (c.2.1.2.2 w q).2.1
  · obtain ⟨_, w2, ⟨-, -, w1⟩ | ⟨-, -, -, w1⟩⟩ := c.2.1.1 u hu <;> rcases q with rfl | rfl
    exacts [w1.2.1, w2.2.1, w1.2.1, w2.2.1]
  exacts [(c.2.2.2.1 u q).2.1, (b u q).1.2.1, (a d q).1.2.2.2.2.2.1, (a d q).2.1.2.1]

theorem run_passes (rows : RunRowsHold) : RunPasses := fun W X aes A S P k T x D m r c b G hd rv V g copies lb => by
  obtain ⟨F, run⟩ := in_a_run G
  have B := online_of F run
  have H := wires_shared W X aes A S P k T x D m r G hd V g
  obtain ⟨names, d, -, held, th⟩ := held W A S G
  obtain ⟨setup, seed, O⟩ := G.keys.1
  refine tallyPasses W X aes A S P setup seed k T x D m r c b O G.keys.2 G.rules.1 G.together hd rv (fun i hi => ?_) lb
  intro t
  obtain ⟨lc, ec⟩ : c < (tallies P).length ∧ (tallies P)[c]!.commit.val + 1 = r := by
    unfold revealIn at rv
    split at rv
    · cases rv
    exact (Safe.commit_some rv).imp_right fun _ => by omega
  have I : TestIn P (tallies P)[c]! t := IsRing.test (z := (c, i)) ⟨lc, hi⟩ F
  have hc : (tallies P)[c]! ∈ tallies P := bang_mem lc
  have ht : t ∈ (tallies P)[c]!.tests.val := bang_mem (by simpa [ringsOf] using hi)
  have late : t.weighed.val + 1 < r := by have := I.weighed.1; omega
  obtain ⟨_, _, _, C, pt, slot, mk, Q⟩ := Whole.ring_cases F hc ht
  have small := (Q.inRing _).1 (small_on (t := t) F)
  have wideOn := (Q.inRing _).1 (wide_on F I)
  have hL n (hn : n ∈ Slots.order t) : line P n ∈ P.lines.val := line_mem ((Safe.test_facts I).1 n hn)
  have kind n (hn : n ∈ Slots.order t) : C.narrow (line P n).ring ∨ (line P n).ring = C.whole :=
    (List.mem_append.1 hn).imp (fun c => (Q.ok.small n c).2.1) fun c => (Q.ok.whole n c).2.1
  refine (Q.inRing _).2 ⟨⟨fun n hn => ?_, fun a ha => ?_⟩, fun n hn => ?_, fun _ => 0, by simp, fun s hs => ?_⟩
  · dsimp only
    have R := G.rules.2.1.lines _ (hL n hn)
    split
    swap
    · next e =>
      have := (Q.ok.lines n hn).2.2.2
      simp only [e] at this
      simpa [this.2.2.2.1, this.2.2.2.2.1] using (B.lines _ (hL n hn)).1
    next s e =>
    have at' w hw : (node P w).slot = s := Option.some.inj ((R w hw).symm.trans e)
    refine ⟨fun w hw => ?_, fun w hw => (Classical.em _).symm.imp_right fun q => at' w ?_, fun _ _ _ _ => rfl⟩
    swap
    · simp only [rowWires, nats, List.map_append, List.mem_append] at q ⊢
      exact q.imp_right fun q => .inl (.inl q)
    rw [show (if w ∈ nats (line P n).parts.val then (node P w).slot.val else s.val) = (node P w).slot.val from ite_eq_left_iff.2 fun q =>
      congrArg _ (at' w ((row_cases hw).resolve_left q)).symm]
    have st := (B.lines _ (hL n hn)).2.2 w hw
    have rd := ((I.rows n hn).2.1 w hw)
    have ring := row_ring (Q.ok.lines n hn) e hw
    have sh := H w st.1 (by omega) fun c => Safe.stays_not_drawn st (Safe.drawn_of c)
    rw [SharedIn, ring] at sh
    unfold WireOn lanesIn
    by_cases z : ∃ z, (line P n).ring = .Z z
    swap
    · split
      · next q =>
        have := (Q.reads.lists (F.nodes w st.1).2.1 (Q.ok.ring.trans q.symm ▸ sh)).2
        exact ⟨this.1, _, this.2, fun _ _ => rfl⟩
      · next q =>
        have := small _ ((kind n hn).resolve_right q) (not_exists.1 z) _ _ _ _ sh
        exact ⟨this.1, _, this.2, fun _ _ => rfl⟩
    obtain ⟨z, rz⟩ := z
    simp only [if_neg fun c : (line P n).ring = C.whole => Q.sited.whole.2 z (c.symm.trans rz)]
    have nd : (line P n).dot = none := Option.eq_none_iff_forall_ne_some.2 fun d q => by
      rcases ((Q.ok.lines n hn).2.1 d q).1.1 with c | c <;> cases rz.symm.trans c
    have nar := rz ▸ (kind n hn).resolve_right fun c => Q.sited.whole.2 z (c.symm.trans rz)
    have lies := (wideOn z nar (node P w).count.val (node P w).slot.val (T.points · w) (T.values w) fun j hj => by
      obtain ⟨-, cv, _, St⟩ := held.each j hj
      have there := (th j hj).2 w (Safe.free_stays F run st) (by have := hd j hj; have := (th j hj).1; omega)
      obtain ⟨a, h, -, v, -⟩ := ((ring.trans rz) ▸ St.point st.1).z there
      refine ⟨h, _, (cv.1 w there).trans v, fun _ q => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 q
      exact ⟨_, rfl⟩).1 (by rwa [rz] at sh)
    refine ⟨lies.1, ?_⟩
    rw [scale]
    split
    swap
    · exact rz ▸ lies.2
    next q =>
    rcases G.rules.2.2 _ (hL n hn) with ⟨s, hs, c⟩ | ⟨s, -, _, -, _, -, _, -, -, -, c, -⟩ | c
    · obtain ⟨p, hp, rfl⟩ := exists_step hs
      obtain ⟨-, e1, e2⟩ := (B.places p hp).2 z (c.2.2.2.2.1.symm.trans rz)
      suffices C.shift (.Z z) = 1 from this ▸ lies.2
      have r := Track.rules F I
      refine (Q.inRing fun C _ _ => C.narrow (.Z z) → C.shift (.Z z) = 1).1 ?_ nar
      unfold InRing
      split
      iterate 2 exact fun _ => rfl
      swap
      · exact fun _ => rfl
      rename_i N eN
      simp only [eN] at r
      exact fun _ => by simp [fieldL, r.1, e1, e2]
    · cases nd.symm.trans c
    · simp [nd, c.2.1, (B.lines _ (hL n hn)).2.1] at q
  · obtain ⟨-, i, -⟩ := Q.ok.lasts.2.2.2 a ha
    obtain ⟨-, -, -, sl, dr, -⟩ := I.lasts a ha
    rw [run] at dr
    have rd : (node P a.mask.val).ready.val = 0 := by
      obtain ⟨G, u, e, -⟩ := dr
      have n := (F.nodes _ i.1).2.2.2.2
      rw [e.resolve_right (Safe.no_second F i.1 G u)] at n
      exact n.2.2.1
    have sh := H _ i.1 (by omega) fun b => nomatch Whole.from_eq b dr
    rw [SharedIn, i.2.1, i.2.2, sl, ← Q.ok.ring] at sh
    exact (Q.reads.lists one_pos sh).2.2.2 0
  · obtain ⟨a, rfl⟩ : ∃ a : Usize, a.val = n := by
      rcases List.mem_append.1 hn with c | c <;> exact let ⟨a, _, e⟩ := List.mem_map.1 c; ⟨a, e⟩
    have sole {p : ℕ → Prop} (h : p a.val) : ∀ n ∈ Slots.order (one t a), p n := by simpa [order_one] using h
    refine (Q.inRing fun C _ _ => RowsHold C P (one t a) T.mem).1 ?_ a.val (by simp [order_one])
    rcases or_assoc.2 (G.rules.2.2 _ (hL _ hn)) with q | q
    exacts [rows W X aes A S P k T x D _ r G (fun j hj => (hd j hj).ge) H _ hc t ht (by omega) _ (sole ⟨hn, q⟩), copies t ht _ (sole ⟨hn, q⟩)]
  · obtain ⟨-, a, ha⟩ := Finset.mem_filter.1 hs
    rw [I.blinds.2.1.1.2 fun s ⟨i, q, _⟩ => by simpa [B.unlinked.2.1] using q.1] at ha
    cases ha

end Refine.SeedEngineFirm.Honest.Run
