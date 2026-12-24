import Refine.Pingo.Proof.Steering.Vector
import Refine.Pingo.Proof.Draws.Latent.Apply
import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Hash
/-! # The rotation -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical pingo Finset
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs retry roundedUp draws firstKept two)
open Refine.Glaze.Rotation

namespace Turn
open latent.rotation
open La (place_succ)
open _root_.Pingo.Squares (Vectors)

def Good (m : ℕ) (x : List ℤ) : Prop := x.length = m ∧ Glaze.Rotation.Short x ∧ Long m x ∧ Glaze.sq x ≤ ((m + 1) / 2 : ℕ) * (63 * 2 ^ 56)
theorem good {m f j y} (h : retry (entries m f) (Long m) j = some y) : Good m y.1 := by
  obtain ⟨k, j', e⟩ := Glaze.retry_mem h
  exact ⟨(entries_le e).1, (entries_le e).2, k, entries_sq e⟩
/-- The state holds the mirrors of the first k vectors l. -/
def Made (k : ℕ) (v : List I64) (q : List I128) (n : U128) (l : List (List ℤ)) : Prop := l.length = k ∧ v.length = 33154 ∧
  (∀ t < k, Good (257 - t) l[t]! ∧ ∀ i < 257 - t, (v[La.place t + i]!).val = (lifted l[t]!)[i]!) ∧
  ints q = l.map (fun x => Glaze.sq (lifted x)) ∧ (n.val : ℤ) = (l.map Glaze.sq).sum ∧ n.val ≤ k * 2 ^ 70
theorem place_mono {s t : ℕ} (h : s < t) (ht : t ≤ 257) : La.place s + (257 - s) ≤ La.place t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have := place_succ t (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h (by omega); omega
    · omega
def turn (f : Flow) (p : List (List ℤ) × ℕ) (t : ℕ) : Option (List (List ℤ) × ℕ) :=
  (retry (entries (257 - t) f) (Long (257 - t)) p.2).map fun x => (p.1 ++ [x.1], x.2)

theorem read_runs [Ext] (hp : Proposes) (hx : Laws) {fs P j} (h : At fs P j) : Runs (Rotation.read src P)
    ((List.range 257).foldlM (turn (laced fs)) ([], j)) fun r p => Made 257 r.1.vectors.val r.1.squares.val r.1.norms p.1 := by
  have dim : params.DIM.val = 257 := by simp [params.DIM]
  have big := @usize_big
  unfold Rotation.read
  refine Glaze.Runs.step ?_; step with La.start_spec params.DIM dim.le as ⟨i, hi⟩
  have e0 : i.val = 33153 := by rw [hi, dim]; rfl
  refine Glaze.Runs.step ?_; step as ⟨i1, h1⟩
  refine Glaze.Runs.step ?_; step as ⟨v, hv⟩
  have lv : v.val.length = 33154 := by rw [hv]; simp; omega
  have lp : Runs (Rotation.read_loop0 src ⟨0#usize, params.DIM⟩ P v (alloc.vec.Vec.with_capacity I128 params.DIM) 0#u128)
      ((List.range 257).foldlM (turn (laced fs)) ([], j)) fun r p => Made 257 r.2.1.val r.2.2.1.val r.2.2.2 p.1 := by
    rw [show List.range 257 = List.range' (0#usize).val (params.DIM.val - (0#usize).val) by rw [dim, List.range_eq_range']; rfl]
    unfold Rotation.read_loop0
    refine Glaze.Runs.index_loop _ _ (fun k (s : Pairs stream.Four × alloc.vec.Vec I64 × alloc.vec.Vec I128 × U128) p =>
      At fs s.1 p.2 ∧ Made k s.2.1.val s.2.2.1.val s.2.2.2 p.1) _ _ _ _ _ (by simp) ⟨h, rfl, lv, by simp, rfl, rfl, by simp⟩ ?_ ?_
    · rintro t it it' ⟨Q, w, q, n⟩ ⟨l, j⟩ - ht e ⟨g, m1, m2, m3, m4, m5, m6⟩
      dsimp only at g m1 m2 m3 m4 m5 m6
      rw [dim] at ht
      have ps := place_succ t.val ht
      have lq : q.val.length = t.val := by simpa [ints, m1] using congrArg List.length m4
      simp only [Rotation.read_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      refine Glaze.Runs.step ?_; step with La.start_spec t ht.le as ⟨a, ha⟩
      refine Glaze.Runs.step ?_; step as ⟨m, hm⟩
      rw [dim] at hm
      rw [turn, ← hm]
      refine long_runs hp hx g w a m (by omega) (by show _ ≤ w.val.length; omega) _ _ _ ?_
      rintro ⟨Q', u, n2⟩ ⟨x, j'⟩ hy c1 c2 ⟨w1, w2, w3⟩
      obtain ⟨lx, sh, lg, up⟩ := good hy
      dsimp only at c1 c2 w1 w2 w3 lx sh lg up ⊢
      obtain ⟨n0, n1⟩ := norm_le sh (by omega)
      obtain ⟨s0, s1⟩ := lifted_le sh (by omega) (by omega)
      have q0 := sq_nonneg' x
      have hd := head_le x
      have hd' := abs_le.1 hd
      have a0 := abs_nonneg x[0]!
      have up' : Glaze.sq x ≤ 2 ^ 70 := by omega
      step as ⟨x0, e0⟩
      have e0' : x0.val = x[0]! := by rw [← w3 0 (by omega), e0, getElem!_pos _ _ (by omega)]; rfl
      step as ⟨i4, f1⟩
      step with isqrt_val i4 as ⟨i5, f2⟩
      step with half_up i5 as ⟨r, f3⟩
      have er : (r.val : ℤ) = Glaze.Rotation.norm x := by
        rw [f3, f2, f1, Glaze.Rotation.norm, ← c1, show (4 * (n2.val : ℤ)).toNat = 4 * n2.val by omega]; push_cast; rfl
      have er' : (UScalar.hcast .I64 r).val = Glaze.Rotation.norm x := by
        rw [UScalar.hcast_val_eq, er]; exact bmod_small (k := 63) (by rw [abs_lt]; omega)
      generalize UScalar.hcast .I64 r = r' at er'
      have top : (if x0 ≥ 0#i64 then x0 + r' else x0 - r') ⦃ z => z.val = x[0]! + Glaze.Rotation.sign x * Glaze.Rotation.norm x ⦄ := by
        rw [Glaze.Rotation.sign, ← e0', ← er']
        split
        · step as ⟨z, ez⟩; rw [if_pos (by scalar_tac), ez]; ring
        · step as ⟨z, ez⟩; rw [if_neg (by scalar_tac), ez]; ring
      refine spec_bind top fun z ez => ?_
      step as ⟨y0, back, _, eb⟩
      have ab : core.num.I64.abs x0 ⦃ z => z.val = |x[0]!| ⦄ := by
        unfold core.num.I64.abs
        split
        · step as ⟨z, ez⟩; rw [ez, e0', abs_of_neg (by omega)]
        · rw [spec_ok, e0', abs_of_nonneg (by omega)]
      step with ab as ⟨i7, f7⟩
      have c4 : (UScalar.hcast .I128 n2).val = Glaze.sq x := by
        rw [UScalar.hcast_val_eq, c1]; exact small128 (by rw [abs_lt]; omega)
      have c5 := (wide r').trans er'
      have c8 := (wide i7).trans f7
      have ls := lifted_sq (x := x) (by omega)
      generalize UScalar.hcast .I128 n2 = u4, IScalar.cast .I128 r' = u5, IScalar.cast .I128 i7 = u8 at c4 c5 c8
      step as ⟨i9, f9⟩
      step as ⟨i10, f10⟩
      have pr : u5.val * i10.val = Glaze.sq (lifted x) - Glaze.sq x := by rw [f10, f9, c5, c8, ls]; ring
      step as ⟨i11, f11⟩
      step as ⟨i12, f12⟩
      step as ⟨q', fq⟩
      step as ⟨n', fn⟩
      refine ⟨_, rfl, c2, by simp [m1], by simp [eb]; omega, fun s hs => ?_, ?_, ?_, by dsimp only; omega⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
        · have ms := place_mono hs ht.le
          rw [show (l ++ [x])[s]! = l[s]! by simp_lists]
          refine ⟨(m3 s hs).1, fun i hi => ?_⟩
          rw [← (m3 s hs).2 i hi, ← w2 _ (by omega), eb]; simp_lists
        · rw [show (l ++ [x])[t.val]! = x by simp_lists, ← hm, ← ha]
          refine ⟨⟨lx, sh, lg, up⟩, fun i hi => ?_⟩
          rw [eb, lifted]
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · rw [← ez]; simp_lists
          · rw [show (x.set 0 (x[0]! + Glaze.Rotation.sign x * Glaze.Rotation.norm x))[i]! = x[i]! by simp_lists, ← w3 i (by omega)]
            simp_lists
      · simp only [ints] at m4 ⊢; simp [fq, m4, f12, f11, pr, c4]
      · simp [fn, m5, c1]
    · rintro it it' ⟨Q, w, q, n⟩ p e ⟨-, g⟩
      simp only [Rotation.read_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, dim ▸ g⟩
  rw [← Option.map_id' (x := (List.range 257).foldlM (turn (laced fs)) ([], j))]
  refine Glaze.Runs.map lp ?_
  rintro ⟨Q, w, q, n⟩ p - g
  exact (spec_ok _).2 g

theorem tail_sum (x : List ℤ) (t : Fin 257) (h : x.length = 257 - t.val) :
    ∑ i : Fin 257, (if t ≤ i then x[i.val - t.val]! else 0) ^ 2 = Glaze.sq x := by
  have := t.2
  simp only [Fin.le_def]
  rw [sq_eq_sum, h, Fin.sum_univ_eq_sum_range (fun i => (if t.val ≤ i then x[i - t.val]! else 0) ^ 2),
    show range 257 = range (t.val + (257 - t.val)) by congr 1; omega, sum_range_add, sum_eq_zero fun i hi => by rw [if_neg (by simpa using hi)]; rfl]
  simp
def vectorsOf (l : List (List ℤ)) : Vectors := ⟨fun t i => if t ≤ i then (l[t.val]!)[i.val - t.val]! else 0⟩
theorem vectors_eq (f : Flow) : vectorsAt f = ((List.range 257).foldlM (turn f) ([], 16)).map fun p => vectorsOf p.1 := by
  unfold vectorsAt vectorsOf turn Long
  with_reducible rfl
theorem made_is {r : Rotation} {l} (h : Made 257 r.vectors.val r.squares.val r.norms l) :
    IsRotation r (vectorsOf l) ∧ (r.norms.val : ℤ) = ∑ t, (vectorsOf l).square t := by
  obtain ⟨m1, m2, m3, m4, m5, -⟩ := h
  have part (t i : Fin 257) : (vectorsOf l).part t i = if t ≤ i then (l[t.val]!)[i.val - t.val]! else 0 := by
    simp only [Vectors.part, vectorsOf]; split <;> rfl
  have sq (t : Fin 257) : (vectorsOf l).square t = Glaze.sq l[t.val]! := by
    simp only [Vectors.square, part]; exact tail_sum _ t (m3 t t.2).1.1
  have mir (t i : Fin 257) : (vectorsOf l).mirror t i = if t ≤ i then (lifted l[t.val]!)[i.val - t.val]! else 0 := by
    have lx := (m3 t t.2).1.1
    have := t.2; have := i.2
    rw [Vectors.mirror, part, sq, lifted]
    by_cases c : i = t
    · subst c
      rw [if_pos le_rfl, if_pos rfl, if_pos le_rfl, Nat.sub_self, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; omega), List.getElem_set_self]
      simp only [Vectors.sign, vectorsOf, le_refl, if_true, Nat.sub_self]
      rfl
    · rw [if_neg c, add_zero]
      split
      · rename_i le
        have : t.val < i.val := lt_of_le_of_ne le fun e => c (Fin.ext e.symm)
        simp_lists
      · rfl
  have sum (g : List ℤ → ℤ) : ∑ t : Fin 257, g l[t.val]! = (l.map g).sum := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by rw [List.length_ofFn, List.length_map, m1]) fun i h1 h2 => by
      rw [List.getElem_ofFn, List.getElem_map, getElem!_pos l i (by rwa [List.length_map] at h2)]
  refine ⟨⟨fun t => ?_, ?_, ?_, by show 33153 ≤ r.vectors.val.length; omega, fun t i le => ?_⟩, by simp only [sq]; rw [sum, m5]⟩
  · have := (m3 t t.2).1.2.2.1
    rw [sq]; rwa [Long, Nat.cast_sub t.2.le] at this
  · refine (sum_le_sum fun t _ => (sq t).le.trans (m3 t t.2).1.2.2.2).trans ?_
    rw [← sum_mul]
    have : ∑ t : Fin 257, (((257 - t.val + 1) / 2 : ℕ) : ℤ) = 16641 := by decide +kernel
    rw [this]; norm_num
  · rw [IntsAre, m4]
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, m1]) fun i h1 h2 => ?_
    have hi : i < 257 := by rwa [List.length_ofFn] at h2
    simp only [List.getElem_map, List.getElem_ofFn, mir]
    rw [tail_sum _ ⟨i, hi⟩ (by simpa [lifted] using (m3 i hi).1.1), getElem!_pos l i (by omega)]
  · have := i.2
    rw [mir, if_pos le]; exact (m3 t t.2).2 _ (by have : t.val ≤ i.val := le; omega)
theorem at_new {x fs} (h : Ahead x fs (2 * 0)) (a b) : At fs ⟨x, a, b, CHUNK⟩ 0 := by
  have ch := chunk_val
  exact ⟨0, h, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun c => absurd c (by dsimp only; omega)⟩
theorem four_parts {α : Type} (z t a b c : List α) (hz : z.length = 38) (ht : t.length = 32) (ha : a.length = 2) (hb : b.length = 2)
    (hc : c.length = 2) : (((z.setSlice! 0 t).setSlice! 32 a).setSlice! 34 b).setSlice! 36 c = t ++ a ++ b ++ c := by
  simp [List.setSlice!, hz, ht, ha, hb, hc, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]

end Turn
open Turn in
theorem twists : Twists := by
  intro _ hp hw tr b k p f
  have hx := laws hw
  have nm : Named (Rust.toStr "pingo/twist") "pingo/twist" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  have tl : tr.val.length = 64 := tr.property
  rw [show vectorsAt f = ((List.range 257).foldlM (turn f) ([], 0 + 16)).map fun p => vectorsOf p.1 from vectors_eq f]
  unfold latent.twist
  simp only [lift, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨s1, e1, l1⟩
  refine Glaze.Runs.step ?_; step as ⟨s2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨s3, b3, e3, l3⟩
  refine Glaze.Runs.step ?_; step as ⟨s4, e4, l4⟩
  refine Glaze.Runs.step ?_; step as ⟨s5, e5⟩
  refine Glaze.Runs.step ?_; step as ⟨s6, b6, e6, l6⟩
  refine Glaze.Runs.step ?_; step as ⟨a, ea⟩
  refine Glaze.Runs.step ?_; step as ⟨s8, e8⟩
  refine Glaze.Runs.step ?_; step as ⟨s9, b9, e9, l9⟩
  refine Glaze.Runs.step ?_; step as ⟨a1, ea1⟩
  refine Glaze.Runs.step ?_; step as ⟨s11, e11⟩
  refine Glaze.Runs.step ?_; step as ⟨s12, b12, e12, l12⟩
  obtain ⟨s12, back⟩ := s12
  dsimp only at e12 l12 ⊢
  refine Glaze.Runs.step ?_; step as ⟨a2, ea2⟩
  have l14 : s12.length = a2.to_slice.length := by rw [e12]; simp
  refine Glaze.Runs.step ?_; step as ⟨s14, e14⟩
  refine Glaze.Runs.step ?_; step with Four.new_spec nm as ⟨lb, hl⟩
  have inp : (back s14).val = tr.val.drop 32 ++ a.val ++ a1.val ++ a2.val := by
    rw [l12, l9, l6, l3, e14, e11, e8, e5, e4]
    simp only [to_slice_val]
    exact four_parts _ (tr.val.drop 32) a.val a1.val a2.val (by simp) (by simp) a.property a1.property a2.property
  refine Glaze.Runs.step ?_
  step with four_new_spec hx hl nm.2.1 nm.2.2 as ⟨x, h0⟩
  obtain ⟨fs, hf, ha⟩ : ∃ fs, f = laced fs ∧ Ahead x fs (2 * 0) := by
    refine ⟨_, rfl, fun l hl => ?_⟩
    obtain ⟨Z, z1, z2⟩ := h0 l hl
    refine ⟨Z, fun j => ?_, z2⟩
    rw [← z1 j]
    have g1 : bytes ((Array.repeat 4#usize ((Array.repeat 32#usize 0#u8).from_slice s2)).val[l]!).val = (bytes tr.val).take 32 := by
      rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate, Array.from_slice_val _ _ (by simpa [e2] using l1), e2, e1]
      simp [bytes, List.slice, List.map_take]
    have g2 : ((Array.make 4#usize [0#u64, 1#u64, 2#u64, 3#u64]).val[l]!).val = l := by interval_cases l <;> rfl
    have g3 : bytes (back s14).to_slice.val = (bytes tr.val).drop 32 ++ two b.val ++ two k.val ++ two p.val := by
      rw [to_slice_val, inp, bytes_append, bytes_append, bytes_append, ea, ea1, ea2]; simp [bytes, List.map_drop]
    beta_reduce
    rw [g1, g2, g3]
  clear_value f
  subst hf
  simp only [latent.rotation.Pairs.new, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (word_spec hp hx (at_new ha _ _)) ?_)
  rintro ⟨w, Q⟩ ⟨q1, q2, -⟩
  simp only [uncurry_apply_pair]
  have rb : params.RANK_BITS.val = 32 := by simp [params.RANK_BITS]
  refine Glaze.Runs.step ?_; step as ⟨i1, f1⟩
  have f1' : i1.val = 2 ^ 32 := by rw [f1, rb]; simp [U64.size, U64.numBits]
  refine Glaze.Runs.step ?_; step as ⟨i2, f2⟩
  refine Glaze.Runs.map (read_runs hp hx q2) ?_
  rintro ⟨r, Q'⟩ y - g
  obtain ⟨g1, g2⟩ := made_is g
  refine (spec_ok _).2 ⟨?_, g1, ?_⟩
  · show (w &&& i2).val = _
    rw [UScalar.val_and, f2, f1', Nat.and_two_pow_sub_one_eq_mod, q1]; rfl
  · have : latent.rotation.VOID ⦃ u => u.val = 37600 * 2 ^ 56 ⦄ := by
      have eb : latent.rotation.ENTRY_BITS.val = 28 := by simp [latent.rotation.ENTRY_BITS]
      unfold latent.rotation.VOID
      step as ⟨i, hi⟩
      step as ⟨u, hu⟩
      rw [hu, hi, eb]; simp [U128.size, U128.numBits]
    obtain ⟨u, e, hu⟩ := spec_imp_exists this
    simp only [latent.Twist.void, latent.rotation.Rotation.void, e, bind_tc_ok, Pingo.Squares.Vectors.Void, ← g2]
    congr 1
    rw [decide_eq_decide]
    dsimp only at *
    scalar_tac

end Refine.Pingo
