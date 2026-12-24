import Refine.MoulinCore.Proof.Stream.Draw
import Refine.MoulinMajority.Proof.Prepare.Program
import Refine.MoulinMajority.Proof.Rounding.Base
import Refine.MoulinMajority.Proof.Rounding.Math
import MoulinMajority.Proof.ByteAudit
open MoulinMajority
/-! # The draw of the audit -/
noncomputable section
namespace Refine.Moulin.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {t : MoulinMajority.Task G}
attribute [local irreducible] Stream.kept Stream.keptIn Stream.Unspent audited
omit X in
theorem head_lt {g : MoulinMajority.Stream} {m start : ℕ} (u : g.Unspent m start 1) :
    ((g.kept m start).headD 0).1 < m ∧ ((g.kept m start).headD 0).2 < 1026 := by
  obtain ⟨x, hx, h⟩ := unspent_one.1 u
  rw [List.headD_eq_head?_getD, hx]
  exact ⟨Byte.kept_lt g m start x (List.mem_of_mem_head? hx), h⟩
omit X in
theorem place_spec {s : hash.Stream} {a : MoulinMajority.Stream} {start : ℕ} (h : ReadsAt s a start) (hs : start ≤ 2 ^ 16) (left all : Usize)
    (hl : 0 < left.val ∧ left.val ≤ 64) (ha : all.val < 256) : rounding.place s left all ⦃ r =>
      if a.Unspent left.val start 1 then r.1.val = ((a.kept left.val start).headD 0).1 ∧ ReadsAt r.2 a (start + ((a.kept left.val start).headD 0).2 + 1)
      else r.1 = left ∧ ReadsAt r.2 a (start + 1026) ⦄ := by
  unfold rounding.place
  have lg : left.val.log2 < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  have hw : 32 ≤ System.Platform.numBits ∧ System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with e | e <;> omega
  have z : (core.num.Usize.leading_zeros left).val = System.Platform.numBits - left.val.log2 - 1 := by
    show (BitVec.ofNat 32 (Std.BitVec.leadingZeros left.bv)).toNat = _
    rw [Std.BitVec.leadingZeros, if_neg (fun c => hl.1.ne' (show left.bv.toNat = 0 by rw [c]; rfl)), BitVec.toNat_ofNat, Nat.log2_eq_log_two,
      Nat.mod_eq_of_lt (by show System.Platform.numBits - _ - 1 < _; omega)]
    rfl
  have b : core.num.Usize.BITS.val = System.Platform.numBits := by simp [UScalarTy.numBits]
  simp only [Std.lift, bind_tc_ok]
  step as ⟨bits, e⟩
  have eb : bits.val = left.val.log2 + 1 := by change bits.val = System.Platform.numBits - _ at e; omega
  have c : (UScalar.cast .U64 left).val = left.val := by
    simpa only [Std.lift, spec_ok] using UScalar.cast_inBounds_spec .U64 left (by scalar_tac)
  have back (x : U64) (hx : x.val ≤ 64) : (UScalar.cast .Usize x).val = x.val := by
    simpa only [Std.lift, spec_ok] using UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
  rw [if_pos (by scalar_tac)]
  split_ifs with u
  · step with draw_spec 1#usize h (UScalar.cast .U64 left) bits (by rw [c, eb]) (by rw [eb]; simp; omega) (by simp; omega) (c ▸ u) as ⟨x, s', ex, es⟩
    rw [c] at ex es
    exact ⟨by rw [back x (by have := (head_lt u).1; omega), ex], by simpa [Nat.add_assoc] using es⟩
  · step with draw_spent 1#usize h (UScalar.cast .U64 left) bits (by rw [c, eb]) (by rw [eb]; simp; omega) (by simp; omega) (c ▸ u) as ⟨x, s', ex, es⟩
    exact ⟨UScalar.eq_of_val_eq (by rw [back x (by rw [ex, c]; omega), ex, c]), by simpa using es⟩
omit X in
theorem unaudited_spec {T : ℕ} (hT : 1 ≤ T ∧ T ≤ 32) (all K : Usize) (hK : K.val ≤ 32) (hall : all.val = T + K.val) {a : MoulinMajority.Stream} {s : hash.Stream}
    (hs : ReadsAt s a 0) : rounding.unaudited s all K ⦃ r => if Served a K.val (T + K.val) 0 then
      ∃ live A start, r.1 = some live ∧ Midway a T K.val 0 A start ∧ ReadsAt r.2 a start ∧ nats live.val = outside (T + K.val) A else r.1 = none ⦄ := by
  unfold rounding.unaudited
  step as ⟨live, hl⟩
  have hl : nats live.val = outside (T + K.val) ∅ := by rw [hl, outside_empty, hall, List.range_eq_range']; simp
  have loop : rounding.unaudited_loop ⟨0#usize, K⟩ s all live true ⦃ r => if Served a K.val (T + K.val) 0 then
      r.2.2 = true ∧ ∃ A start, Midway a T K.val 0 A start ∧ ReadsAt r.1 a start ∧ nats r.2.1.val = outside (T + K.val) A else r.2.2 = false ⦄ := by
    unfold rounding.unaudited_loop
    refine index_loop _ (fun p (r : hash.Stream × alloc.vec.Vec Usize × Bool) => ∃ A start, start ≤ 1026 * p ∧ ReadsAt r.1 a start ∧
      nats r.2.1.val = outside (T + K.val) A ∧ T + K.val ≤ r.2.1.val.length + p ∧ r.2.1.val.length ≤ 64 ∧
      if r.2.2 then r.2.1.val.length + p = T + K.val ∧ (Served a K.val (T + K.val) 0 ↔ Served a (K.val - p) (T + (K.val - p)) start) ∧
        (Served a K.val (T + K.val) 0 → Midway a T K.val (K.val - p) A start) else ¬ Served a K.val (T + K.val) 0) _ _ _ _ (by simp) ?_ ?_ ?_
    · have : live.val.length = T + K.val := by simpa [nats, outside_empty] using congrArg List.length hl
      exact ⟨∅, 0, by simp, hs, hl, by simp [this], by dsimp only; omega, by simpa [this] using midway_start⟩
    · rintro p it it' ⟨s, live, served⟩ hp e ⟨A, start, h1, h2, h3, h4, h5, h6⟩
      dsimp only at h2 h3 h4 h5 h6
      simp only [rounding.unaudited_loop.body, e, bind_tc_ok]
      have ll : live.len.val = live.val.length := by simp
      step with place_spec h2 (by omega) live.len all (by omega) (by omega) as ⟨x, s', hx⟩
      rw [ll] at hx
      obtain ⟨k, hk⟩ : ∃ k, K.val - p.val = k + 1 := ⟨K.val - p.val - 1, by omega⟩
      have hk' : K.val - (p.val + 1) = k := by omega
      split_ifs at hx with u
      · obtain ⟨a1, a2⟩ := head_lt u
        obtain ⟨ex, es⟩ := hx
        generalize hy : (a.kept live.val.length start).headD 0 = y at a1 a2 ex es
        obtain ⟨y, i⟩ := y
        dsimp only at a1 a2 ex es
        subst ex
        rw [if_pos (by scalar_tac)]
        step as ⟨c, ec⟩
        step as ⟨w, ew⟩
        have lo : (outside (T + K.val) A).length = live.val.length := by rw [← h3]; simp [nats]
        have hx : x.val < (outside (T + K.val) A).length := by omega
        have cv : c.val = (outside (T + K.val) A)[x.val] := by simp only [← h3, nats, List.getElem_map, ec]
        have ew : nats w.val = outside (T + K.val) (insert (outside (T + K.val) A)[x.val] A) := by
          rw [ew, deref_val, h3, cv, ← outside_erase hx, ← (outside_nodup _ A).erase_getElem _ hx, (outside_nodup _ A).erase_eq_filter]
          exact List.filter_congr fun y _ => by by_cases y = (outside (T + K.val) A)[x.val] <;> simp [*]
        have lw : w.val.length + 1 = live.val.length := by
          have := congrArg List.length ew
          rw [← outside_erase hx, List.length_eraseIdx_of_lt hx] at this
          simp only [nats, List.length_map] at this; omega
        refine ⟨_, rfl, _, _, by omega, es, ew, by dsimp only; omega, by dsimp only; omega, ?_⟩
        dsimp only
        split_ifs at h6 ⊢
        · obtain ⟨b1, b2, b3⟩ := h6
          have m : live.val.length = T + (k + 1) := by omega
          rw [hk, served_succ, ← m, hy] at b2
          rw [hk']
          refine ⟨by omega, by rw [b2, and_iff_right u, m, show T + (k + 1) - 1 = T + k from rfl], fun v => ?_⟩
          exact (hk ▸ b3 v).step (by omega) (m ▸ hy) hx a2
        · exact h6
      · obtain ⟨rfl, es⟩ := hx
        rw [if_neg (by simp)]
        refine (spec_ok _).2 ⟨_, rfl, A, _, by omega, es, h3, by dsimp only; omega, h5, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        split_ifs at h6
        · rw [h6.2.1, hk, served_succ, show T + (k + 1) = live.val.length by omega]; exact fun c => u c.1
        · exact h6
    · rintro it it' ⟨s, live, served⟩ e ⟨A, start, h1, h2, h3, h4, h5, h6⟩
      simp only [rounding.unaudited_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      dsimp only at *
      cases served
      · rw [if_neg (by simpa using h6)]
      · simp only [if_true, Nat.sub_self] at h6
        rw [if_pos (h6.2.1.2 trivial)]
        exact ⟨rfl, A, start, h6.2.2 (h6.2.1.2 trivial), h2, h3⟩
  step with loop as ⟨s', live', served, h⟩
  split_ifs at h with v
  · obtain ⟨rfl, A, start, m⟩ := h
    exact (spec_ok _).2 (by rw [if_pos v]; exact ⟨_, A, start, rfl, m⟩)
  · subst h
    exact (spec_ok _).2 (by rw [if_neg v])
/-- The draw of the audit is that of the model, if each draw finds its byte, and else there is none. -/
theorem draw_spec' (s : Sound t) {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) (session : Array U8 64#usize) (word : Slice U8) :
    rounding.Audit.draw (X := X.ext) c session word ⦃ o => let a := X.gOf "audit" [bytes session.val, bytes word.val]
      let drawn := audited a t.audits (List.range t.candidates) 0
      if Served a t.audits t.candidates 0 then ∃ d ∈ o, ∀ r : Broadcast G, r.audited = drawn.1 →
        (r.rows = fun g n => (nth a (drawn.2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8)) → AuditIs d t r
      else o = none ⦄ := by
  unfold rounding.Audit.draw rounding.audit_stream rounding.candidates
  have hT := s.attempts_le; have hK := s.audits_le; have e1 := hc.attempts; have e2 := hc.audits
  have T1 : 1 ≤ t.attempts := by obtain ⟨S, key, K, rfl⟩ := hc.batch; have := s.task.2.2.2.1; show 1 ≤ K.attempts; omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.g_spec label_audit _) fun u hu => ?_
  replace hu : Opens u (X.gOf "audit" [bytes session.val, bytes word.val]) := by simpa [Rust.parts, Array.make] using hu
  generalize X.gOf "audit" [bytes session.val, bytes word.val] = a at *
  step as ⟨all, ea⟩
  step with unaudited_spec ⟨T1, hT⟩ all c.audits (by omega) (by omega) hu.at as ⟨o, u', h⟩
  rw [e2] at h
  unfold Task.candidates
  split_ifs at h ⊢ with v
  · obtain ⟨live, A, start, rfl, m, r, l⟩ := h
    have r40 := rows_val; have co := coordinates_val
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨rows, hr1, hr2⟩
    have marked : rounding.Audit.draw_loop ⟨0#usize, all⟩ live (alloc.vec.Vec.new Usize) ⦃ v => nats v.val = (List.range all.val).filter (· ∈ A) ⦄ := by
      unfold rounding.Audit.draw_loop
      refine index_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = (List.range p).filter (· ∈ A)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
      · intro p it it' v hp e I
        have lv : v.val.length ≤ p.val := by
          have := congrArg List.length I; simp only [nats, List.length_map] at this
          exact this ▸ (List.length_filter_le ..).trans (by simp)
        simp only [rounding.Audit.draw_loop.body, e, bind_tc_ok]
        step as ⟨b, eb⟩
        rw [deref_val, l, outside, List.mem_filter, List.mem_range, and_iff_right (by omega), decide_eq_true_iff] at eb
        split
        · exact (spec_ok _).2 ⟨_, rfl, by rw [I, List.range_succ, List.filter_append]; simp [eb.1 ‹_›]⟩
        · step as ⟨w, ew⟩
          exact ⟨_, rfl, by rw [ew, List.range_succ, List.filter_append, ← I]; simp [not_not.1 (mt eb.2 ‹_›), nats]⟩
      · intro it it' v e I
        simp only [rounding.Audit.draw_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, I⟩
    step with marked as ⟨aud, ha⟩
    have len : rows.val.length = 14080 * t.audits := by scalar_tac
    have st : start ≤ 1026 * 32 := m.2.2.1.trans (by omega)
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind (r.fill rows.slice (by show start + rows.val.length ≤ _; omega)) ?_
    rintro ⟨_, o⟩ ⟨eo, -⟩
    replace eo : bytes o.val = a.read start (14080 * t.audits) := len ▸ eo
    have lo : o.val.length = 14080 * t.audits := by simpa [Stream.read] using congrArg List.length eo
    refine (spec_ok _).2 ⟨_, rfl, fun r ra rr => ?_⟩
    rw [m.end] at ra rr
    have card : #A = t.audits := by
      have h1 := m.1
      have h2 := List.length_eq_length_filter_add (l := List.range (t.attempts + t.audits)) (· ∈ A)
      rw [inside_sort m.2.1, length_sort, List.length_range] at h2
      simp only [outside, decide_not] at h1
      omega
    refine ⟨ra ▸ ⟨card, m.2.1⟩, by rw [ra, ha, show all.val = t.attempts + t.audits by omega, inside_sort m.2.1], ra ▸ l, lo, fun g hg n hn => ?_⟩
    have lt : 352 * t.audits * g + n / 8 < 14080 * t.audits := by
      have : 352 * t.audits * g ≤ 352 * t.audits * 39 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [rr]
    dsimp only
    show _ = ((bytes o.val).getD _ 0).val.testBit _
    rw [eo, Stream.read, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range,
      show (2816 * t.audits * g + n) / 8 = 352 * t.audits * g + n / 8 by rw [show 2816 * t.audits * g = 8 * (352 * t.audits * g) by ring]; omega]
  · subst h
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
end Refine.Moulin.Audit
