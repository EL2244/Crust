import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.AuditMath
import Refine.MoulinMajorityFull.Proof.StreamDraw
import Rust.MoulinMajorityFull.Funs.Audit
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

omit X
theorem extend_any {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem bits_of_spec (x : Usize) (h : 0 < x.val) : audit.bits_of x ⦃ r => r.val = x.val.log2 + 1 ⦄ := by
  unfold audit.bits_of
  have hl : x.val.log2 < System.Platform.numBits := (Nat.log2_lt h.ne').2 x.bv.isLt
  have hw : System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with e | e <;> omega
  have z : (core.num.Usize.leading_zeros x).val = System.Platform.numBits - x.val.log2 - 1 := by
    show (BitVec.ofNat 32 (Std.BitVec.leadingZeros x.bv)).toNat = _
    rw [Std.BitVec.leadingZeros, if_neg (fun c => h.ne' (show x.bv.toNat = 0 by rw [c]; rfl)), BitVec.toNat_ofNat, Nat.log2_eq_log_two,
      Nat.mod_eq_of_lt (by show System.Platform.numBits - _ - 1 < _; omega)]
    rfl
  have b : core.num.Usize.BITS.val = System.Platform.numBits := by simp [UScalarTy.numBits]
  simp only [Std.lift, bind_tc_ok]
  step as ⟨r, e⟩
  change r.val = System.Platform.numBits - _ at e
  omega
theorem all_spec (n : Usize) :
    audit.Drawn.counted_loop0 ⟨0#usize, n⟩ (alloc.vec.Vec.new Usize) ⦃ v => nats v.val = List.range n.val ⦄ := by
  unfold audit.Drawn.counted_loop0
  refine Scan.span_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = List.range p) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro p it it' v _ hp e I
    have l : v.val.length = p.val := by simpa using congrArg List.length I
    simp only [audit.Drawn.counted_loop0.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    exact ⟨_, rfl, by rw [ew, nats_append, I, List.range_succ]; rfl⟩
  · intro it it' v e I
    simp only [audit.Drawn.counted_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
def Marks (taken : alloc.vec.Vec Bool) (n : ℕ) (A : Finset ℕ) : Prop := Tab (fun b (c : Prop) => (b = true ↔ c)) taken.val n (· ∈ A)
theorem marked_spec (n : Usize) {taken A} (h : Marks taken n.val A) : audit.Drawn.counted_loop2 ⟨0#usize, n⟩ taken (alloc.vec.Vec.new Usize)
    ⦃ v => nats v.val = (List.range n.val).filter (· ∈ A) ⦄ := by
  unfold audit.Drawn.counted_loop2
  refine Scan.span_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = (List.range p).filter (· ∈ A)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro p it it' v _ hp e I
    have l : v.val.length ≤ p.val := by
      rw [← nats_length, I]; exact (List.length_filter_le ..).trans (by simp)
    simp only [audit.Drawn.counted_loop2.body, e, bind_tc_ok]
    refine spec_bind (tab_vec taken p h hp) fun b eb => ?_
    split
    · step as ⟨w, ew⟩
      exact ⟨_, rfl, by rw [ew, nats_append, I, List.range_succ, List.filter_append]; simp [eb.1 ‹_›, nats]⟩
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [I, List.range_succ, List.filter_append]; simp [mt eb.2 ‹_›]
  · intro it it' v e I
    simp only [audit.Drawn.counted_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem head_lt {g : MoulinMajority.Stream} {m start : ℕ} (u : g.Unspent' m start 1) :
    ((g.kept m start).headD 0).1 < m ∧ ((g.kept m start).headD 0).2 < 1026 := by
  have u : 0 < (g.keptIn' m start 1026).length := u
  have p := kept_getD (g := g) (m := m) (start := start) (n := 1026) (k := 0) (by omega) u
  generalize g.kept m start = a at p ⊢
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, p, List.getD_eq_getElem _ _ u]
  have := List.getElem_mem u
  generalize (g.keptIn' m start 1026)[0] = y at this ⊢
  unfold Stream.keptIn' at this
  generalize 1026 = N at this ⊢
  obtain ⟨a, b⟩ := List.mem_filter.1 this
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 a
  exact ⟨by simpa using b, List.mem_range.1 hi⟩
theorem draws_spec {T : ℕ} (hT : T ≤ 32) (K : Usize) (hK : K.val ≤ 32) {a : MoulinMajority.Stream} (s : hash.Stream) (live : alloc.vec.Vec Usize) (taken : alloc.vec.Vec Bool)
    (hs : ReadsAt s a 0) (hv : Served a K.val (T + K.val) 0) (hl : nats live.val = List.range (T + K.val)) (ht : Marks taken (T + K.val) ∅) :
    audit.Drawn.counted_loop1 ⟨0#usize, K⟩ s live taken ⦃ r => ∃ A start, Midway a T K.val 0 A start ∧ ReadsAt r.1 a start ∧
      nats r.2.1.val = outside (T + K.val) A ∧ Marks r.2.2 (T + K.val) A ⦄ := by
  unfold audit.Drawn.counted_loop1
  refine Scan.span_loop _ (fun p (r : hash.Stream × alloc.vec.Vec Usize × alloc.vec.Vec Bool) => ∃ A start,
    Midway a T K.val (K.val - p) A start ∧ ReadsAt r.1 a start ∧ nats r.2.1.val = outside (T + K.val) A ∧ Marks r.2.2 (T + K.val) A)
    _ _ _ _ (by simp) ⟨∅, 0, midway_start hv, hs, hl.trans (outside_empty _).symm, ht⟩ ?_ ?_
  · rintro p it it' ⟨s, live, taken⟩ _ hp e ⟨A, start, m, hs, hl, ht⟩
    dsimp only at hs hl ht
    obtain ⟨k, hk⟩ : ∃ k, K.val - p.val = k + 1 := ⟨K.val - p.val - 1, by omega⟩
    rw [hk] at m
    have l : live.val.length = T + (k + 1) := by rw [← nats_length, hl, m.1]
    have st : start ≤ 1026 * 32 := m.2.2.1.trans (by omega)
    have u := m.2.2.2.1.1
    have c : (UScalar.cast .U64 live.len).val = T + (k + 1) := by rw [Code.usize_cast_u64, Code.vec_len_val, l]
    have lg : (T + (k + 1)).log2 < 8 := (Nat.log2_lt (by omega)).2 (by omega)
    simp only [audit.Drawn.counted_loop1.body, e, bind_tc_ok, Std.lift]
    step with bits_of_spec live.len (by rw [Code.vec_len_val]; omega) as ⟨b, eb⟩
    rw [Code.vec_len_val, l] at eb
    step with draw_spec 1#usize hs (UScalar.cast .U64 live.len) b (by rw [c, eb]) (by rw [eb]; simp; omega) (by simp; omega)
      (c ▸ u) as ⟨x, s', ex, es⟩
    rw [c] at ex es
    obtain ⟨h1, h2⟩ := head_lt u
    generalize hy : (a.kept (T + (k + 1)) start).headD 0 = y at ex es h1 h2
    obtain ⟨y, i⟩ := y
    dsimp only at ex es h1 h2
    have cx : (UScalar.cast .Usize x).val = y := by
      rw [UScalar.cast_val_eq, ex]
      exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with c | c <;> simp [UScalarTy.numBits, c] <;> omega)
    generalize UScalar.cast .Usize x = z at cx ⊢
    have hx : y < (outside (T + K.val) A).length := by rw [m.1]; exact h1
    step as ⟨c, ec⟩
    have cv : c.val = (outside (T + K.val) A)[y] := by
      simp only [← hl, nats, List.getElem_map, ec, cx]
    have ct : c.val < taken.val.length := by rw [ht.1, cv]; exact outside_lt (List.getElem_mem hx)
    step as ⟨old, back, _, eback⟩
    step as ⟨t, et, _⟩
    step as ⟨rest, erest⟩
    have erest : rest.val = t.val := by rw [erest]; rfl
    step as ⟨z1, ez1⟩
    step as ⟨t1, et1, _⟩
    have := Code.usize_big
    step with extend_any core.clone.CloneUsize (fun _ => rfl) rest t1 (by
      rw [et1, erest, et]; simp [List.slice]; omega) as ⟨w, ew⟩
    refine ⟨_, rfl, insert (outside (T + K.val) A)[y] A, start + i + 1, ?_, by simpa [Nat.add_assoc] using es, ?_, ?_⟩
    · rw [show K.val - (p.val + 1) = k by omega]; exact m.step (by omega) hy hx h2
    · rw [← outside_erase hx, ← hl, ew, et1, erest, et, ez1, cx, List.eraseIdx_eq_take_drop_succ]
      simp [nats, List.slice, List.map_take, List.map_drop]
    · rw [Marks, eback, alloc.vec.Vec.set_val_eq, ← cv]
      exact Tab.set ht (by simp) fun j _ hj => by simp [hj]
  · rintro it it' ⟨s, live, taken⟩ e ⟨A, start, m, I⟩
    simp only [audit.Drawn.counted_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, A, start, by simpa using m, I⟩
end Refine.MoulinMajorityFull.Audit
