import Refine.SeedEngineFirm.Proof.Probe.Whole
import Refine.SeedEngine.Proof.Terms.Base
/-! # Whole wires in a store -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem set_spec (s : store.Store) (w : Wire) (a b : store.Data) {m p ring c v} (h : IsVec m p ring c a v) (h1 : w.val < s.points.val.length) (h2 : w.val < s.values.val.length) :
    firm.probe.set s w (a, b) ⦃ s' _ => if v.There then ∃ y z, s' = { s with points := y, values := z } ∧ y.val = s.points.val.set w.val a ∧
      z.val = s.values.val.set w.val b else s' = s ⦄ := by
  unfold firm.probe.set
  refine spec_bind (Terms.there_spec h) fun c hc => ?_
  split <;> rename_i e
  · simp only [hc.1 e, if_true]
    step as ⟨_, b1, _, h1⟩
    step as ⟨_, b2, _, h2⟩
    exact ⟨_, _, rfl, by simp [h1], by simp [h2]⟩
  · simp [mt hc.2 e]
theorem probes : Probes := by
  intro W X aes A L P k names hP hk ek nm
  refine ⟨fun wanted hl hw => spec_mono (lanes_spec W A L hk ek hP hl hw) fun r ⟨l, g⟩ => List.forall₂_iff_get.2 ⟨l, fun i p q => ?_⟩, fun wanted s x hs hl hw => ?_⟩
  · simpa only [getElem!_pos r.val i p, getElem!_pos wanted.val i q, List.get_eq_getElem, namesOf, nm] using (g i q).1 trivial
  have := wanted.property
  unfold firm.probe.wires
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Wire × Usize × Usize) => v.val.length = wanted.val.length ∧
    ∀ i < wanted.val.length, v.val[i]! = (wanted.val[i]!, 0#usize, (node P (wanted.val[i]!).val).count)) ?_ fun v ⟨lv, gv⟩ => ?_
  · unfold firm.probe.whole firm.probe.whole_loop
    refine fill_list _ (fun i t => t = (wanted.val[i]!, 0#usize, (node P (wanted.val[i]!).val).count)) _ _ rfl ?_ ?_
    · intro i it it' y hi nx l
      have hi : i.val < wanted.val.length := hi
      simp only [firm.probe.whole_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_slice wanted i hi) fun w ew => spec_bind (at_slice wanted i hi) fun w' ew' => spec_bind (Batch.Proof.count_spec P w' (ew' ▸ (get_of_all hw hi).1)) fun c ec => ?_
      step as ⟨y', hy⟩
      exact ⟨_, _, rfl, hy, by rw [ec, ew, ew']⟩
    · intro it it' y nx
      simp only [firm.probe.whole_loop.body, nx, bind_tc_ok]; rfl
  refine spec_bind (lanes_spec (wanted := v.deref) W A L hk ek hP (by simpa [lv] using hl) (by
    rw [deref_val]; exact all_of_get fun i hi => gv i (lv ▸ hi) ▸ get_of_all hw (lv ▸ hi))) fun d ⟨ld, gd⟩ => ?_
  rw [deref_val] at ld gd
  have run (i) (hi : i < wanted.val.length) : let w := (wanted.val[i]!).val; let y := allDrawn aes P k nm
      IsVec (deg P) (deg P) (node P w).ring (node P w).count.val (d.val[i]!).1 (y.points w) ∧ IsVec (deg P) 1 (node P w).ring (node P w).count.val (d.val[i]!).2 (y.values w) ∧
        ∀ h l, y.points w = .two h l → h = heldBits P w := by
    have := (gd i (lv ▸ hi)).1 trivial
    rw [gv i hi, namesOf] at this
    by_cases c : ∃ r a, (node P (wanted.val[i]!).val).op = .Drawn r a
    · obtain ⟨r, a, e⟩ := c
      obtain ⟨-, -, -, f1, -, f2⟩ := run_facts hP (get_of_all hw hi) e
      have sv : Served (node P (wanted.val[i]!).val).ring := by
        rcases f2 with u | u | u | ⟨⟨b, u⟩, -⟩ | ⟨u, -⟩ <;> refine ⟨fun d => ?_, fun d => ?_⟩ <;> rw [d, u] at f1 <;> simp [FitsUnit] at f1
      simp only [IsRun, nm, drawn_points e, drawn_values e, apply_ite (lanesOf _ _), show (0#usize).val = 0 from rfl, lanes_all sv] at this ⊢
      refine ⟨this.1, this.2, fun h l => ?_⟩
      unfold total
      split <;> simp +contextual [eq_comm]
    · obtain ⟨e1, e2⟩ := not_drawn (aes := aes) (k := k) (nm := nm) fun r a e => c ⟨r, a, e⟩
      simp only [IsRun, nm, lanesOf] at this e1 e2 ⊢
      simp only [e1, e2] at this ⊢
      exact ⟨this.1, this.2, by simp⟩
  unfold firm.probe.wires_loop
  refine index_loop _ (fun n (z : store.Store × alloc.vec.Vec (store.Data × store.Data)) => (z.2.val.length = d.val.length ∧ ∀ i, n ≤ i → z.2.val[i]! = d.val[i]!) ∧
    let y := allDrawn aes P k nm; let Set (w : ℕ) := w ∈ (nats wanted.val).take n ∧ (y.points w).There
    Stands P z.1 { x with points := fun w => if Set w then y.points w else x.points w, values := fun w => if Set w then y.values w else x.values w })
    _ _ _ _ (by simp) ⟨by simp, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨t, u⟩ hi nx ⟨⟨g0, g1⟩, g⟩
    have hi : i.val < wanted.val.length := hi
    dsimp only at *
    simp only [firm.probe.wires_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice wanted i hi) fun w ew => ?_
    step as ⟨p, back, ep, hb⟩
    rw [← getElem!_pos u.val i.val (by omega), g1 _ le_rfl] at ep
    obtain ⟨r1, r2, r3⟩ := run _ hi
    rw [← ew, ← ep] at r1 r2
    rw [← ew] at r3
    have hw' : w.val < P.nodes.val.length := ew ▸ (get_of_all hw hi).1
    have hn : i.val < (nats wanted.val).length := by simpa using hi
    have tk : (nats wanted.val).take (i.val + 1) = (nats wanted.val).take i.val ++ [w.val] := by
      rw [List.take_succ_eq_append_getElem hn, ← getElem!_pos _ i.val hn, Gr.nats_at, ew]
    have fin (p' : store.Data × store.Data) : (back p').val.length = d.val.length ∧ ∀ j, i.val + 1 ≤ j → (back p').val[j]! = d.val[j]! :=
      ⟨by simp [hb, g0], fun j hj => by rw [hb, alloc.vec.Vec.set_val_eq, get_set _ (by omega), if_neg (by omega), g1 j (by omega)]⟩
    obtain ⟨p1, p2⟩ := p
    simp only [tk, List.mem_append, List.mem_singleton]
    refine spec_bind (set_spec t w p1 p2 r1 (g.points.1 ▸ hw') (g.values.1 ▸ hw')) fun ⟨t', p'⟩ h => (spec_ok _).2 ⟨_, rfl, (fin _).1, (fin _).2, ?_⟩
    rw [uncurry'_pair] at h
    split at h <;> rename_i c
    · obtain ⟨y, z, rfl, h1, h2⟩ := h
      refine ⟨⟨by simp [h1, g.points.1], fun a ha => ?_⟩, ⟨by simp [h2, g.values.1], fun a ha => ?_⟩, g.publics, g.handed, g.stars, fun a ha h l => ?_⟩ <;>
        by_cases e : a = w.val
      · subst e; simpa [h1, c] using r1
      · simpa [h1, e, Ne.symm e] using g.points.2 a (by simpa [h1] using ha)
      · subst e; simpa [h2, c] using r2
      · simpa [h2, e, Ne.symm e] using g.values.2 a (by simpa [h2] using ha)
      · subst e; simpa [c] using r3 h l
      · simpa [e] using g.held a ha h l
    · subst h
      have e (a : ℕ) : ((a ∈ (nats wanted.val).take i.val ∨ a = w.val) ∧ ((allDrawn aes P k nm).points a).There) ↔
          a ∈ (nats wanted.val).take i.val ∧ ((allDrawn aes P k nm).points a).There :=
        and_congr_left fun q => or_iff_left fun d => c (d ▸ q)
      simpa only [e] using g
  · rintro it it' ⟨t, u⟩ nx ⟨_, g⟩
    simp only [firm.probe.wires_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g⟩

end Refine.SeedEngineFirm.Proof.Pass
