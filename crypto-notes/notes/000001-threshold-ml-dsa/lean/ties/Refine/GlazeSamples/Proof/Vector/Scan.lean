import Refine.GlazeSamples.Proof.Vector.Four
import Refine.MoulinUnaided.Proof.CoreScan
/-! # The scan of moulin-core on the streams of leaves -/
noncomputable section
namespace Refine.GlazeSamples.Vector.Scanned
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open Glaze (Flow)
open GlazeLasting (Sponges.Laws)
open Refine.Moulin.Scan (Ends bit biased drawAt drawIn wide_spec digits_spec sizes_spec values_spec ones four)
open moulin_core (Xof secret.Secret.new secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut secret.Secret.Insts.CoreOpsDerefDeref.deref)

def At (s : gauss.scan.Scan) (g : ℕ → Flow) (t : ℕ) : Prop := Ends s.room.below ∧ s.at.val ≤ 64 ∧
  (∃ f n, (∀ l, g l = after (f l) (8 * n)) ∧ Reads s.streams f (n + 2 * (t + (64 - s.at.val)))) ∧ ∀ j < 4, ∀ d < 64, s.at.val ≤ d →
    ((show Array U64 512#usize from s.room.bits).val[4 * (d % 16) + j]!).val / 2 ^ (d / 16 * 16) % 512 = biased (drawAt g j (t + (d - s.at.val)))

theorem start_spec (x f n) (h : Reads x f n) : gauss.scan.Scan.new x ⦃ s => At s (fun l => after (f l) (8 * n)) 0 ⦄ := by
  unfold gauss.scan.Scan.new
  refine spec_bind wide_spec fun _ _ => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have : gauss.scan.Scan.new_loop ⟨i1, i2⟩ (Array.repeat 2176#usize 0#u64) ⦃ Ends ⦄ := by
    unfold gauss.scan.Scan.new_loop
    refine Refine.Moulin.Scan.span_loop _ (fun p r => ∀ n < 2176, r.val[n]! = if 2048 ≤ n ∧ n < p then core.num.U64.MAX else 0#u64) _ _ _ _
      (by omega) (fun n hn => ?_) ?_ ?_
    · rw [if_neg (by omega)]; simp_lists [Array.repeat_val]
    · intro p it it' r h1 hp e hI
      unfold gauss.scan.Scan.new_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨a, ha⟩
      refine ⟨_, rfl, fun n hn => ?_⟩
      by_cases c : n = p.val
      · subst c; rw [if_pos (by omega)]; simp_lists [ha]
      · rw [show a.val[n]! = r.val[n]! by simp_lists [ha], hI n hn]; exact if_congr (by omega) rfl rfl
    · intro it it' r e hI
      unfold gauss.scan.Scan.new_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun n hn d hd => ⟨?_, ?_⟩⟩
      · rw [bit, hI n (by omega), if_neg (by omega)]; simp
      · rw [bit, hI _ (by omega), if_pos (by omega)]; exact ones hd
  step with this as ⟨b, hb⟩
  simp only [secret.Secret.new, bind_tc_ok, spec_ok]
  exact ⟨hb, by simp, ⟨f, n, fun _ => rfl, by simpa using h⟩, fun j _ d hd h => absurd h (by simp; omega)⟩
theorem scan_spec (s : gauss.scan.Scan) (h : Ends s.room.below) : gauss.scan.Scan.scan s ⦃ r => Ends r.room.below ∧ r.at.val = 0 ∧
    r.streams = s.streams ∧ ∀ j < 4, ∀ d < 64, ((show Array U64 512#usize from r.room.bits).val[4 * (d % 16) + j]!).val /
      2 ^ (d / 16 * 16) % 512 = biased (drawIn (show Array U64 512#usize from s.room.bits).val j d) ⦄ := by
  unfold gauss.scan.Scan.scan
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with digits_spec _ _ h as ⟨a, b, h1, h2, h3⟩
  step with wide_spec as ⟨t, ht⟩
  have hx (j d) : drawIn (show Array U64 512#usize from s.room.bits).val j d < 2 ^ 128 := by
    unfold drawIn; scalar_tac
  step with sizes_spec ht h2 hx as ⟨z, hz⟩
  step with values_spec hz h3 as ⟨v, hv⟩
  simp_all
theorem draw_words (f : Flow) (n t : ℕ) : Xof.lead (Xof.past (after f (8 * n)) (16 * t)) 16 = word f (n + 2 * t) + 2 ^ 64 * word f (n + 2 * t + 1) := by
  simp only [Xof.lead, Xof.past, after, word, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Mldsa.read, List.ofFn_succ, List.ofFn_zero, number,
    List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, Fin.val_zero, Fin.val_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceMul, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  omega
variable [Sponges.Laws]
theorem refill_spec (s : gauss.scan.Scan) {g t} (h : At s g t) (e : s.at.val = 64) : gauss.scan.Scan.refill s ⦃ r => At r g t ∧ r.at.val = 0 ⦄ := by
  obtain ⟨ends, -, ⟨f, n, eg, rd⟩, -⟩ := h
  unfold gauss.scan.Scan.refill
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut]
  have l : (Array.to_slice s.room.bits).length = 512 := by simp [Array.to_slice]
  step with Four.words_spec (Array.to_slice s.room.bits) rd as ⟨x, b, h1, h2, h3⟩
  rw [l] at h1 h2 h3
  refine spec_mono (scan_spec _ ends) fun r ⟨e1, e2, e3, e4⟩ => ⟨⟨e1, by omega, ⟨f, n, eg, ?_⟩, fun j hj d hd _ => ?_⟩, e2⟩
  · rw [e3, e2]; rw [e] at h1; convert h1 using 1
  · rw [e4 j hj d hd, e2]
    refine congrArg biased ?_
    have : (Array.from_slice s.room.bits b).val = b.val := by simp [Array.from_slice, show b.val.length = 512 from h2]
    have w1 := h3 (8 * d + j) (by omega); have w2 := h3 (8 * d + 4 + j) (by omega)
    rw [if_pos (by omega)] at w1 w2
    rw [drawIn, this, w1, w2, drawAt, eg, draw_words, e, show (8 * d + j) % 4 = j by omega, show (8 * d + 4 + j) % 4 = j by omega,
      show n + 2 * (t + (64 - 64)) + (8 * d + j) / 4 = n + 2 * (t + (d - 0)) by omega,
      show n + 2 * (t + (64 - 64)) + (8 * d + 4 + j) / 4 = n + 2 * (t + (d - 0)) + 1 by omega]
theorem next_spec (s : gauss.scan.Scan) {g t} (h : At s g t) :
    gauss.scan.Scan.next s ⦃ r => At r.2 g (t + 1) ∧ ∀ j < 4, (r.1.val[j]!).val = biased (drawAt g j t) ⦄ := by
  unfold gauss.scan.Scan.next
  have : (if s.at = 64#usize then gauss.scan.Scan.refill s else ok s) ⦃ r => At r g t ∧ r.at.val < 64 ⦄ := by
    split
    · exact spec_mono (refill_spec s h (by scalar_tac)) fun r e => ⟨e.1, by omega⟩
    · exact (spec_ok _).2 ⟨h, by have := h.2.1; scalar_tac⟩
  step with this as ⟨r, hr, lt⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  have v (j) (hj : j < 4) {k : Usize} (hk : k.val = «at».val + j) {x y z : U64} (hb) (ex : x = r.room.bits.val[k.val]'hb)
      (ey : y.val = x.val >>> field1.val) (ez : z.val = (y &&& 511#u64).val) : z.val = biased (drawAt g j t) := by
    have := hr.2.2.2 j hj r.at.val lt le_rfl
    rw [Nat.sub_self, Nat.add_zero, show 4 * (r.at.val % 16) + j = k.val by omega, getElem!_pos r.room.bits.val k.val hb, ← ex,
      show r.at.val / 16 * 16 = field1.val by omega] at this
    rw [← this, ez, UScalar.val_and, ey, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 9
  obtain ⟨f, n, eg, rd⟩ := hr.2.2.1
  refine ⟨⟨hr.1, by dsimp only; omega, ⟨f, n, eg, ?_⟩, fun j hj d hd le => ?_⟩, ?_⟩
  · convert rd using 1; dsimp only; omega
  · dsimp only at le ⊢; rw [hr.2.2.2 j hj d hd (by omega)]; exact congrArg (biased <| drawAt g j ·) (by omega)
  refine four ?_ ?_ ?_ ?_
  · exact v 0 (by decide) rfl _ i3_post i4_post i5_post
  · exact v 1 (by decide) i6_post _ i7_post i8_post i9_post
  · exact v 2 (by decide) i10_post _ i11_post i12_post i13_post
  · exact v 3 (by decide) i14_post _ i15_post i16_post i17_post
theorem scans : ∃ At : gauss.scan.Scan → (ℕ → Flow) → ℕ → Prop,
    (∀ x f n, Reads x f n → gauss.scan.Scan.new x ⦃ s => At s (fun l => after (f l) (8 * n)) 0 ⦄) ∧
    ∀ s g t, At s g t → s.next ⦃ r => At r.2 g (t + 1) ∧ ∀ l < 4, (r.1.val[l]!.val : ℤ) = MoulinUnaided.Engine.gauss 13.2 155 (g l) t + 256 ⦄ := by
  have tab (k) (hk : 1 ≤ k) : MoulinMajority.Run.gaTab k = _root_.Moulin.Sampler.c 13.2 155 16 k := by
    rw [← MoulinUnaided.Tables.wide_eq k hk, show MoulinUnaided.Tables.wide = MoulinMajority.Run.gaList by
      unfold MoulinUnaided.Tables.wide moulin_core.gauss.tables.WIDE; decide +kernel]; rfl
  exact ⟨At, start_spec, fun s g t h => spec_mono (next_spec s h) fun r hr =>
    ⟨hr.1, fun j hj => by rw [hr.2 j hj]; exact (MoulinUnaided.biased_draw le_rfl tab g j t).1⟩⟩

end Refine.GlazeSamples.Vector.Scanned
