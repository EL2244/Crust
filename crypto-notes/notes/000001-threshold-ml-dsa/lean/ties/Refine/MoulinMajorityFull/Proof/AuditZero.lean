import Refine.MoulinMajorityFull.Proof.AuditFit
import Refine.MoulinMajorityFull.Proof.AuditTest
open Common MoulinMajority
open _root_.Rust moulin_majority_full.quorum moulin_majority_full.shamir
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

theorem failing_spec {d : audit.Drawn} {T K A rows} (hd : DrawnOf d T K A rows) {c R no} (hr : Rounders c R no) (first : link.received.Received)
    (s : Slice (alloc.vec.Vec U8)) {seeds} (hs : Audited s R K seeds) {nonce hashes : ℕ → Bytes}
    (hn : ∀ i : Usize, i.val < R → first.entry 0#usize i ⦃ x => bytes x.val = nonce i.val ⦄)
    (hh : link.received.Received.impl.held first 1#usize ⦃ h => Audited h R (3 * (T + K)) hashes ⦄) :
    d.failing c first s ⦃ v => nats v.val = (List.range R).filter fun i => ¬ ∀ k < K, let c := (A.sort (· ≤ ·)).getD k 0
      (X.gOf "seed" [seedAt (seeds i) k, nonce i, MoulinMajority.le 2 (no i), MoulinMajority.le 2 c]).read 0 192 = ((hashes i).drop (192 * c)).take 192 ⦄ := by
  unfold audit.Drawn.failing
  step with hh as ⟨h, eh⟩
  have pl := hr.places
  step with pl as ⟨r, ha, hb⟩
  obtain ⟨a, b⟩ := r
  dsimp only at ha hb
  have most := hr.most
  unfold audit.Drawn.failing_loop
  generalize eP : (fun i => decide (¬ ∀ k < K, let c := (A.sort (· ≤ ·)).getD k 0
    (X.gOf "seed" [seedAt (seeds i) k, nonce i, MoulinMajority.le 2 (no i), MoulinMajority.le 2 c]).read 0 192 = ((hashes i).drop (192 * c)).take 192)) = P
  refine Scan.span_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = (List.range p).filter P) _ _ _ _ (by omega)
    (by rw [ha]; rfl) ?_ ?_
  · intro i it it' v _ hi e I
    rw [hb] at hi
    obtain ⟨h1, s1, s2⟩ := hs i.val hi
    obtain ⟨h2, s3, s4⟩ := eh i.val hi
    simp only [audit.Drawn.failing_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩
    step with hn i hi as ⟨x, ex⟩
    step with hr.number i hi as ⟨seat, es⟩
    step as ⟨w, ew⟩
    have eu : bytes (alloc.vec.Vec.deref u).val = seeds i.val := by rw [deref_val, eu, s1]
    have ew : bytes (alloc.vec.Vec.deref w).val = hashes i.val := by rw [deref_val, ew, s3]
    step with bound_spec hd (alloc.vec.Vec.deref u) x seat (alloc.vec.Vec.deref w) (by rw [← bytes_length, eu, s2])
      (by rw [← bytes_length, ew, s4]; omega) as ⟨t, ht⟩
    rw [eu, ew, ex, es] at ht
    have p : P i.val = !t := by
      rw [← eP]
      cases t
      · exact decide_eq_true fun c => absurd (ht.2 c) (by decide)
      · exact decide_eq_false (not_not.2 (ht.1 rfl))
    have l : v.val.length ≤ i.val := by
      rw [← nats_length, I]; exact (List.length_filter_le ..).trans (by simp)
    cases t
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, ← I, ev, nats_append]
      simp [p, nats]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, ← I]
      simp [p]
  · intro it it' v e I
    simp only [audit.Drawn.failing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb ▸ I⟩
def Fits40 {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (c : quorum.Quorum) : Prop :=
  ∀ s : Slice U8, s.val = c.old.val.take c.w.val → Fit.at_zero I s c.f ⦃ F => ∀ rows : Slice _, (∀ x ∈ rows.val, L.good x) →
    rows.val.length = 40 * c.w.val → Fit.read I F rows ⦃ r =>
      let y := (FitL.atZero (nats (c.old.val.take c.w.val)) c.f.val).read (rows.val.map L.val)
      (∀ x ∈ r.1.val, L.good x) ∧ r.1.val.map L.val = y.1 ∧ r.2.map (·.val) = y.2 ⦄ ⦄
structure Opens40 {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (c : quorum.Quorum) (w : ℕ) (rd : Bytes → ℕ → ZMod m) : Prop where
  size : ∀ n : Usize, n.val = 40 → wire.Vector.of I n ⦃ v => v.len ⦃ k => k.val = w ⦄ ⦄
  read : ∀ (s : Slice U8) (v : alloc.vec.Vec F), s.val.length = w → v.val.length ≤ 40 * 128 →
    wire.read_into I s v ⦃ r => ∃ l, r.val = v.val ++ l ∧ Tab (Is L) l 40 (rd (bytes s.val)) ⦄
  fit : Fits40 L c
omit X in
theorem at_zero_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {c w rd} (h : Opens40 L c w rd) (hw : w ≤ 220)
    (entries : Slice (alloc.vec.Vec U8)) (start : Usize) (hs : start.val ≤ 220) (hn : c.w.val ≤ entries.val.length)
    (ho : c.w.val ≤ c.old.val.length) (hm : c.w.val ≤ 128) (hl : ∀ e ∈ entries.val.take c.w.val, start.val + w ≤ e.val.length) :
    audit.at_zero I c entries start ⦃ r =>
      let y := (FitL.atZero (nats (c.old.val.take c.w.val)) c.f.val).read (rowsL (owned (entries.val.take c.w.val)) fun e => rd ((e.drop start.val).take w))
      (∀ x ∈ r.1.val, L.good x) ∧ r.1.val.map L.val = y.1 ∧ r.2.map (·.val) = y.2 ⦄ := by
  unfold audit.at_zero audit.ROWS
  step as ⟨i1, h1⟩
  refine spec_bind (h.size 40#usize rfl) fun v hv => spec_bind hv fun n en => ?_
  step as ⟨stop, es⟩
  have loop : audit.at_zero_loop I ⟨0#usize, c.w⟩ entries start (alloc.vec.Vec.with_capacity F i1) stop ⦃ r =>
      (∀ x ∈ r.val, L.good x) ∧ r.val.length = 40 * c.w.val ∧
        r.val.map L.val = rowsL (owned (entries.val.take c.w.val)) fun e => rd ((e.drop start.val).take w) ⦄ := by
    unfold audit.at_zero_loop
    refine Scan.span_loop _ (fun p (r : alloc.vec.Vec F) => (∀ x ∈ r.val, L.good x) ∧ r.val.length = 40 * p ∧
      r.val.map L.val = rowsL (owned (entries.val.take p)) fun e => rd ((e.drop start.val).take w)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, rowsL, owned]) ?_ ?_
    · intro i it it' r _ hi e ⟨g, l, J⟩
      have hw' : i.val < c.w.val := hi
      have hi : i.val < entries.val.length := by omega
      simp only [audit.at_zero_loop.body, e, bind_tc_ok]
      step as ⟨u, eu⟩
      have := hl u (eu ▸ List.mem_take_iff_getElem.2 ⟨i.val, by omega, rfl⟩)
      step as ⟨s, e1, e2⟩
      have e3 : bytes s.val = ((bytes u.val).drop start.val).take w := by
        rw [e1, List.slice, bytes_take, bytes_drop, show stop.val - start.val = w by omega]
      step with h.read s r (by scalar_tac) (by omega) as ⟨z, r', ez, tz⟩
      refine ⟨_, rfl, fun x hx => ?_, by rw [ez, List.length_append, tz.len]; omega, ?_⟩
      · rcases List.mem_append.1 (ez ▸ hx) with c | c
        · exact g x c
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem c; exact (tz.get j hj).1
      · have : z.map L.val = (List.range 40).map (rd (bytes s.val)) :=
          List.ext_getElem (by simp [tz.len]) fun j h1 h2 => by simpa using (tz.get j (by simpa using h1)).2
        rw [ez, List.map_append, J, this, e3, List.take_add_one, List.getElem?_eq_getElem hi, ← eu]
        simp [rowsL, owned]
    · intro it it' r e J
      simp only [audit.at_zero_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J⟩
  step with loop as ⟨r, g, l, J⟩
  step as ⟨s, hs, _⟩
  refine spec_bind (h.fit s (by simpa [List.slice] using hs)) fun f hf => ?_
  have := hf (alloc.vec.Vec.deref r) (by rwa [deref_val]) (by rw [deref_val, l])
  rwa [deref_val, J] at this
end Refine.MoulinMajorityFull.Audit
