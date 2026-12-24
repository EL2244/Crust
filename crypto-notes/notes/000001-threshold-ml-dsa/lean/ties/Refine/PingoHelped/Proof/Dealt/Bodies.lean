import Refine.PingoHelped.Statement.DealtProofs
import Refine.PingoHelped.Proof.Dealt.Prime
import Refine.Pingo.Proof.Names.Tree
/-! # The readers of bodies -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open ControlFlow
open pingo.wire (Reader)
variable {r : Reader} {s : Bytes}

theorem residues_reads (hw : Words64) (h : Left r s) (n : Usize) (hn : n.val < 2 ^ 56) :
    Reading (fun a b => AreFp a.val b ∧ b.length = n.val) (relation.residues r n) r (residues n.val) s := by
  have m := hw.max
  have ten := bytes_val
  unfold relation.residues Reading residues
  refine Runs.step ?_
  step as ⟨i, hi⟩
  rw [ten] at hi
  rw [run_bind, ← hi]
  refine (take_reads h i).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_orElse, relation.residues_loop]
    have lu : u.val.length = 10 * n.val := by rw [← hi, ← b2.2, ← b2.1, bytes_length]
    refine Runs.some (spec_bind (index_loop _ (fun k (x : alloc.vec.Vec fp.Fp × Bool) => x.1.length ≤ k ∧ (x.2 = true ↔ (getAll k v).isSome) ∧
      ∀ l ∈ getAll k v, AreFp x.1.val l) (fun x : Slice U8 × Usize × alloc.vec.Vec fp.Fp × Bool => x.1 = r'.b ∧ x.2.1 = r'.at ∧
      (x.2.2.2 = true ↔ (getAll n.val v).isSome) ∧ ∀ l ∈ getAll n.val v, AreFp x.2.2.1.val l) _ _ _ (by simp)
      ⟨by simp, by simp [getAll], by rintro _ ⟨⟩; exact .nil⟩ ?_ ?_) ?_)
    · rintro k it it' ⟨o, fine⟩ hk q ⟨h0, h1, h2⟩
      simp only [relation.residues_loop.body, q, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair, getAll_succ] at h0 h1 h2 ⊢
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      step as ⟨c, hc⟩
      rw [ten] at ha hc
      step as ⟨t, ht, lt⟩
      have l2 : (Array.repeat 10#usize 0#u8).to_slice.length = t.length := by simp at lt ⊢; omega
      step as ⟨t2, ht2⟩
      step with decode_spec as ⟨d, hd⟩
      have e : bytes ((Array.repeat 10#usize 0#u8).from_slice t2).val = (v.drop (10 * k.val)).take 10 := by
        rw [Array.from_slice_val _ _ (by rw [ht2]; simp at lt ⊢; omega), ht2, ht, ← b2.1, ← bytes_drop, ← bytes_take, List.slice, ha, hc, hj]
        congr 2; omega
      rw [e] at hd
      generalize getFp _ = y at hd ⊢
      rcases hd with g | _
      · step as ⟨o1, ho1⟩
        refine ⟨_, rfl, by simp [ho1] at h0 ⊢; omega, by rw [h1]; cases getAll k.val v <;> simp, fun l hl => ?_⟩
        obtain ⟨w, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 hl
        rw [ho1]; exact (h2 w e).snoc g
      · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by cases getAll k.val v <;> simp, by cases getAll k.val v <;> simp⟩
    · rintro it it' ⟨o, fine⟩ q h
      simp only [relation.residues_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, rfl, h.2⟩
    · rintro ⟨_, _, o, fine⟩ ⟨rfl, rfl, h1, h2⟩
      simp only [uncurry_apply_pair] at h1 h2 ⊢
      rcases e : getAll n.val v with _ | l <;> rw [e] at h1 h2
      · rw [if_neg (by simpa using h1)]; exact (spec_ok _).2 ⟨b1, rfl⟩
      · rw [if_pos (by simpa using h1)]; exact (spec_ok _).2 ⟨b1, h2 l rfl, getAll_length e, b3⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
theorem AreK.snoc {l v a x} (h : AreK l v) (ha : IsK a x) : AreK (l ++ [a]) (v ++ [x]) := List.rel_append h (.cons ha .nil)
theorem AreK.length {l v} (h : AreK l v) : l.length = v.length := h.length_eq
theorem elements_reads (hw : Words64) (h : Left r s) (n : Usize) (hn : n.val < 2 ^ 50) :
    Reading (fun a b => AreK a.val ((List.range n.val).map fun i => kAt b (3 * i))) (relation.elements r n) r (residues (3 * n.val)) s := by
  have m := hw.max
  unfold relation.elements Reading
  refine Runs.step ?_
  step as ⟨i, hi⟩
  rw [← hi, ← Option.map_id' (x := (residues i.val s).run)]
  refine (residues_reads hw h i (by omega)).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, relation.elements_loop]
    have lu := b2.1.length
    refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec fp.Ext) => AreK o.val ((List.range k).map fun i => kAt v (3 * i)))
      (fun x : Slice U8 × Usize × alloc.vec.Vec fp.Ext => x.1 = r'.b ∧ x.2.1 = r'.at ∧ AreK x.2.2.val ((List.range n.val).map fun i => kAt v (3 * i)))
      _ _ _ (by simp) .nil ?_ ?_) ?_
    · intro k it it' o hk q ho
      have : o.val.length = k.val := by simpa using ho.length
      simp only [relation.elements_loop.body, q, bind_tc_ok, uncurry_apply_pair]
      step as ⟨j, hj⟩
      step with kat_spec u.deref j (by rw [deref_val]; exact b2.1) (by simp only [Slice.length, deref_val]; omega) as ⟨e, he⟩
      step as ⟨o1, ho1⟩
      exact ⟨_, rfl, by rw [ho1, List.range_succ, List.map_append, List.map_singleton, ← hj]; exact ho.snoc he⟩
    · intro it it' o q ho
      simp only [relation.elements_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, rfl, ho⟩
    · rintro ⟨_, _, o⟩ ⟨rfl, rfl, ho⟩
      exact (spec_ok _).2 ⟨b1, ho, b3⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨b1, trivial⟩

/-- The code's scale holds these numbers. -/
def IsScale (c : relation.rows.Scale) (y : Scale) : Prop := c.b0.val = y.b0 ∧ c.bits.val = y.bits ∧ 0 < y.b0 ∧ y.b0 ≤ 2 ^ 24 ∧ y.bits ≤ 30
theorem rows_count : relation.rows.ROWS.val = 96 := by simp [relation.rows.ROWS]
theorem tests_count : link.TESTS.val = 160 := by simp [link.TESTS]
theorem proof_scale : relation.SCALE ⦃ c => IsScale c proofScale ⦄ := by
  unfold relation.SCALE
  step as ⟨i, hi, _⟩
  exact ⟨by rw [hi]; simp [I64.size, I64.numBits, proofScale]; decide, rfl, by decide, by decide, by decide⟩
theorem link_scale : IsScale link.SCALE linkScale := by unfold link.SCALE; exact ⟨rfl, rfl, by decide, by decide, by decide⟩
theorem scale_len_spec {c y} (h : IsScale c y) : relation.rows.Scale.len c ⦃ n => n.val = 12 * y.bits ⦄ := by
  unfold relation.rows.Scale.len
  have := rows_count
  have := @usize_big
  have := h.2.1
  have := h.2.2.2.2
  have e : (UScalar.cast .Usize c.bits).val = c.bits.val := by scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, e, rows_count]; omega
theorem scale_read_spec (hw : Words64) {c y} (h : IsScale c y) (b : Slice U8) : relation.rows.Scale.read c b ⦃ r =>
    Res (fun a z => ints a.val = z) r ((getBits (.replicate 96 y.bits) (bytes b.val)).elim (.error .Malformed) fun z =>
      if ∀ x ∈ z, (x : ℤ) ≤ 46 * y.b0 then .ok (z.map fun x : ℕ => (x : ℤ) - 23 * y.b0) else .error .Test) ⦄ := by
  unfold relation.rows.Scale.read relation.rows.Scale.read_loop
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have n := rows_count
  have m := hw.max
  step with unpack_spec hw c.bits (by omega) b relation.rows.ROWS (by omega) as ⟨u, hu⟩
  rw [n, h2] at hu
  rcases e : getBits (.replicate 96 y.bits) (bytes b.val) with _ | z <;> rw [e] at hu <;> rcases u with u | u <;> try exact hu.elim
  · cases hu; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  have hu : nats u.val = z := hu
  have lz : u.val.length = 96 := by simpa [← hu] using (getBits_some e).2.1
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec I64 × Bool) => ints x.1.val = (z.take k).map (fun x : ℕ => (x : ℤ) - 23 * y.b0) ∧
    (x.2 = true ↔ ∀ v ∈ z.take k, (v : ℤ) ≤ 46 * y.b0)) (fun x : alloc.vec.Vec I64 × Bool =>
    ints x.1.val = z.map (fun x : ℕ => (x : ℤ) - 23 * y.b0) ∧ (x.2 = true ↔ ∀ v ∈ z, (v : ℤ) ≤ 46 * y.b0)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, fine⟩ hk q ⟨g1, g2⟩
    have lo := congrArg List.length g1
    simp only [ints_length, List.length_map, List.length_take] at lo
    simp only [relation.rows.Scale.read_loop.body, q, bind_tc_ok, uncurry_apply_pair, lift] at g1 g2 ⊢
    step as ⟨a, ha⟩
    have c1 : (UScalar.hcast .I64 a).val = a.val := by
      have : a.val < 2 ^ 32 := a.hBounds
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    step as ⟨i3, e3⟩
    step as ⟨a', ha'⟩
    obtain rfl : a' = a := ha'.trans ha.symm
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨o1, ho1⟩
    have t : z.take (k.val + 1) = z.take k.val ++ [a'.val] := by
      rw [List.take_succ_eq_append_getElem (by rw [← hu]; simp; omega)]; simp [← hu, nats, ha]
    refine ⟨_, rfl, by rw [ho1, t, List.map_append, ← g1]; simp [ints, e7, c1, e6, h1], ?_⟩
    simp only [t, Bool.and_eq_true, g2, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_singleton, IScalar.le_equiv, c1, e3, h1]
  · rintro it it' ⟨o, fine⟩ q h
    simp only [relation.rows.Scale.read_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by rw [← hu]; simp; omega)] at h⟩
  · rintro ⟨o, fine⟩ ⟨g1, g2⟩
    simp only [uncurry_apply_pair, Option.elim] at g1 g2 ⊢
    split <;> rename_i c <;> rw [g2] at c
    · rw [if_pos c]; exact (spec_ok _).2 g1
    · rw [if_neg c]; exact (spec_ok _).2 rfl

/-! ## The sizes of a link -/

theorem width_small {m : ℕ} (h : m < 2 ^ 20) : width m ≤ 20 := by
  have : Nat.clog 2 (m + 2) ≤ 21 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
  unfold width; omega
theorem levels_small {m : ℕ} (h : m < 2 ^ 20) : levels m ≤ 21 := by
  have := width_small h
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by unfold tested; omega)
variable (hw : Words64) (m : Usize) (hm : m.val < 2 ^ 20)
include hw hm
theorem width_spec : link.width m ⦃ n => n.val = width m.val ⦄ := by
  unfold link.width
  have := hw.max
  step as ⟨i, hi⟩
  step with depth_spec hw i (by omega) as ⟨d, hd⟩
  have : 0 < d.val := by rw [hd]; exact Nat.clog_pos (by norm_num) (by omega)
  step as ⟨n, hn⟩
  rw [hn, hd, hi]; rfl
theorem bits_spec : link.bits m ⦃ n => n.val = tested m.val ⦄ := by
  unfold link.bits
  have := hw.max; have := width_small hm; have t := tests_count
  step as ⟨i, hi⟩
  step with width_spec hw m hm as ⟨w, e⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  rw [hn, hi, hj, e, t]; rfl
theorem levels_spec : link.levels m ⦃ n => n.val = levels m.val ⦄ := by
  unfold link.levels
  have := hw.max; have := width_small hm
  step with bits_spec hw m hm as ⟨b, e⟩
  have : b.val < 2 ^ 21 := by rw [e, tested]; omega
  step as ⟨i, hi⟩
  refine spec_mono (depth_spec hw i (by omega)) fun d hd => by rw [hd, hi, e]; rfl
theorem entries_spec' : link.entries m ⦃ n => n.val = entries m.val ⦄ := by
  unfold link.entries
  have := hw.max; have := width_small hm; have t := tests_count; have r := rows_count
  step with width_spec hw m hm as ⟨w, e⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  rw [hn, hj, e, t, r]; rfl
omit hw hm

/-! ## Both readers -/

/-- What body gives after its reads. -/
theorem run_end (y : Scale) (g : List ℤ → Body) (sums s : Bytes) : ((do
    Refine.Pingo.done
    let z ← orElse .Malformed (getBits (.replicate 96 y.bits) sums)
    need (∀ x ∈ z, (x : ℤ) ≤ 46 * y.b0) .Test
    pure (g (z.map fun x : ℕ => (x : ℤ) - 23 * y.b0)) : P Body) s).run = some (if s = [] then
      (getBits (.replicate 96 y.bits) sums).elim (.error .Malformed) fun z =>
        if ∀ x ∈ z, (x : ℤ) ≤ 46 * y.b0 then .ok (g (z.map fun x : ℕ => (x : ℤ) - 23 * y.b0), []) else .error .Test else .error .Malformed) := by
  rw [run_bind, run_done]
  split
  · subst s
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_orElse]
    rcases getBits _ _ with _ | z
    · rfl
    · simp only [Option.elim, Option.bind_eq_bind, Option.bind_some]
      rw [run_bind, run_need]; split <;> rfl
  · rfl
theorem proof_runs (hw : Words64) (x : Slice U8) : Runs (relation.read x) (proofBody (bytes x.val)).run (Res fun a y => IsBody a y.1) := by
  suffices h : Runs (relation.read x) (proofBody (bytes x.val)).run (Res fun a y => (bytes a.bytes.val = y.1.bytes ∧ AreFp a.masked.val y.1.masked ∧
      ints a.sums.val = y.1.sums ∧ AreK a.folding.val y.1.folding) ∧ y.1.bytes = bytes x.val ∧ y.2 = []) from h.mono fun a y hy ha => by
    rcases a with a | a <;> rcases y with y | ⟨y, s⟩ <;> try exact ha
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, rfl⟩ := ha
    exact ⟨h1, h2, h3, h4, by rw [h5]; exact hy⟩
  unfold relation.read proofBody body
  refine Runs.step (spec_mono (reader_new_spec x) fun r ⟨_, l0⟩ => ?_)
  have n1 : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  have n3 : relation.FOLD.val = 19 := by simp [relation.FOLD]
  rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [run_bind, run_take, if_pos (Nat.zero_le _), Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [List.drop_zero, run_bind, ← n1, ← n3]
  refine (residues_reads hw l0 _ (by omega)).bind (fun u1 r1 v1 s1 _ b1 l1 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono proof_scale fun c hc => Runs.step (spec_mono (scale_len_spec hc) fun i hi => ?_))
  rw [run_bind, ← hi]
  refine (take_reads l1 i).bind (fun u2 r2 v2 s2 _ b2 l2 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  refine (elements_reads hw l2 _ (by omega)).bind (fun u3 r3 v3 s3 _ b3 l3 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  erw [run_end proofScale (fun z => ⟨bytes x.val, v1, z, (List.range relation.FOLD.val).map fun i => kAt v3 (3 * i)⟩) v2 s3]
  refine Runs.some ?_
  step with done_spec l3 as ⟨d, hd⟩
  rw [hd]
  split
  swap; · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok, to_vec_eq]
  step with proof_scale as ⟨c', hc'⟩
  step with scale_read_spec hw hc' u2 as ⟨w, hw'⟩
  rw [b2.1] at hw'
  rcases e : getBits _ v2 with _ | z <;> rw [e] at hw' <;> dsimp only [Option.elim] at hw' ⊢
  · rcases w with w | w <;> cases hw'; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  split <;> rename_i c
  · rw [if_pos c] at hw'
    rcases w with w | w
    · simp only [branch_ok, bind_tc_ok, spec_ok]; exact ⟨rfl, b1.1, hw', b3, rfl, rfl⟩
    · exact hw'.elim
  · rw [if_neg c] at hw'
    rcases w with w | w <;> cases hw'; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
theorem link_runs (hw : Words64) (x : Slice U8) (m : Usize) (hm : m.val < 2 ^ 20) :
    Runs (link.read m x) (linkBody m.val (bytes x.val)).run (Res fun a y => IsLinkBody m.val a y.1) := by
  suffices h : Runs (link.read m x) (linkBody m.val (bytes x.val)).run (Res fun a y => (a.m.val = m.val ∧ bytes a.bytes.val = y.1.bytes ∧
      AreFp a.masked.val y.1.masked ∧ ints a.sums.val = y.1.sums ∧ AreK a.folding.val y.1.folding) ∧ y.1.bytes = bytes x.val ∧ y.2 = []) from
    h.mono fun a y hy ha => by
      rcases a with a | a <;> rcases y with y | ⟨y, s⟩ <;> try exact ha
      obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5, rfl⟩ := ha
      exact ⟨h0, h1, h2, h3, h4, by rw [h5]; exact hy⟩
  unfold link.read linkBody body
  have t := tests_count
  have := hw.max; have := width_small hm; have := levels_small hm
  refine Runs.step (spec_mono (reader_new_spec x) fun r ⟨_, l⟩ => Runs.step ?_)
  step as ⟨i0, h0⟩
  rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [run_bind, show 20 = i0.val by omega]
  refine (take_reads l i0).bind (fun u0 r0 v0 s0 _ _ l0 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (entries_spec' hw m hm) fun n1 e1 => ?_)
  rw [run_bind, ← e1]
  refine (residues_reads hw l0 _ (by rw [e1, entries]; omega)).bind (fun u1 r1 v1 s1 _ b1 l1 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (scale_len_spec link_scale) fun i hi => ?_)
  rw [run_bind, ← hi]
  refine (take_reads l1 i).bind (fun u2 r2 v2 s2 _ b2 l2 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (levels_spec hw m hm) fun k hk => Runs.step ?_)
  step as ⟨k2, g2⟩
  refine Runs.step ?_
  step as ⟨n3, g3⟩
  rw [run_bind, show 2 * levels m.val + 1 = n3.val by omega]
  refine (elements_reads hw l2 _ (by omega)).bind (fun u3 r3 v3 s3 _ b3 l3 _ => ?_) fun e _ _ => ?_
  swap; · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  erw [run_end linkScale (fun z => ⟨bytes x.val, v1, z, (List.range n3.val).map fun i => kAt v3 (3 * i)⟩) v2 s3]
  refine Runs.some ?_
  step with done_spec l3 as ⟨d, hd⟩
  rw [hd]
  split
  swap; · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok, to_vec_eq]
  step with scale_read_spec hw link_scale u2 as ⟨w, hw'⟩
  rw [b2.1] at hw'
  rcases e : getBits _ v2 with _ | z <;> rw [e] at hw' <;> dsimp only [Option.elim] at hw' ⊢
  · rcases w with w | w <;> cases hw'; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  split <;> rename_i c
  · rw [if_pos c] at hw'
    rcases w with w | w
    · simp only [branch_ok, bind_tc_ok, spec_ok]; exact ⟨rfl, rfl, b1.1, hw', b3, rfl, rfl⟩
    · exact hw'.elim
  · rw [if_neg c] at hw'
    rcases w with w | w <;> cases hw'; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
/-- The lengths in a body that was read, and the bound on its sums. -/
theorem body_facts {y h e f b v s} (q : (body y h e f b).run = some (.ok (v, s))) : v.bytes.length = h + 10 * e + 12 * y.bits + 30 * f ∧
    v.masked.length = e ∧ v.sums.length = 96 ∧ v.folding.length = f ∧ ∀ z ∈ v.sums, |z| ≤ 23 * y.b0 := by
  have two {β δ} {p : P β} {g : β → P δ} {s w} (q : ((p >>= g) s).run = some (.ok w)) : ∃ a t, (p s).run = some (.ok (a, t)) ∧ (g a t).run = some (.ok w) := by
    rw [run_bind] at q
    obtain ⟨_ | ⟨a, t⟩, e, q⟩ := Option.bind_eq_some_iff.1 q
    · cases q
    · exact ⟨a, t, e, q⟩
  have res {n s a t} (q : (residues n s).run = some (.ok (a, t))) : a.length = n ∧ s.length = 10 * n + t.length := by
    obtain ⟨u, t', e1, e2⟩ := two q
    obtain ⟨-, -, rfl, k⟩ := take_length e1
    rw [run_orElse] at e2
    rcases g : getAll n u with _ | l <;> rw [g] at e2 <;> cases e2
    exact ⟨getAll_length g, by simp; omega⟩
  obtain ⟨_, _, e0, q⟩ := two q
  cases e0
  obtain ⟨_, s1, e1, q⟩ := two q
  obtain ⟨m, s2, e2, q⟩ := two q
  obtain ⟨sums, s3, e3, q⟩ := two q
  obtain ⟨w, s4, e4, q⟩ := two q
  erw [run_end y (fun z => ⟨b, m, z, (List.range f).map fun i => kAt w (3 * i)⟩) sums s4] at q
  obtain ⟨-, -, g1, k1⟩ := take_length e1
  obtain ⟨-, -, g3, k3⟩ := take_length e3
  have := res e2; have := res e4
  have := congrArg List.length g1; have := congrArg List.length g3
  split at q
  swap; · cases q
  subst s4
  rcases g : getBits (.replicate 96 y.bits) sums with _ | z <;> rw [g] at q
  · cases q
  dsimp only [Option.elim] at q
  by_cases c : ∀ x ∈ z, (x : ℤ) ≤ 46 * y.b0
  swap; · rw [if_neg c] at q; cases q
  rw [if_pos c] at q; cases q
  refine ⟨by simp only [List.length_drop, List.length_nil] at *; show b.length = _; omega, (res e2).1, by simpa using (getBits_some g).2.1, by simp, fun x hx => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  have := c n hn
  rw [abs_le]; omega
theorem bodies : Bodies := fun hw x => ⟨proof_runs hw x, link_runs hw x⟩

end Refine.PingoHelped.Dealt
