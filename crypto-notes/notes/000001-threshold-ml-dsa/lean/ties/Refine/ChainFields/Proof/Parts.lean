import Refine.ChainFields.Proof.PartsBase
/-! # The module parts -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

theorem spread_call (w : Words64) (part n : Usize) (hp : part.val < 2 ^ 32) (h : 1 ≤ n.val) (h' : n.val ≤ 1024)
    (keys sigs : Slice U8) (count : ℕ) (hc : count ≤ 1024) (hs : sigs.val.length = 3309 * count) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 40) :
    parts.spread part n keys sigs out ⦃ r => octets r =
      (spread part.val n.val count (Rust.bytes keys.val) (Rust.bytes sigs.val)).map (Rust.bytes out.val ++ ·) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have sg := signature_val
  unfold parts.spread parts.spread_loop
  generalize ht : (spread part.val n.val count (Rust.bytes keys.val) (Rust.bytes sigs.val)).map (Rust.bytes out.val ++ ·) = target
  refine loop.spec_decr_nat (fun (_, a, _) => sigs.val.length - a.val)
    (fun (x, a, f) => ∃ k ≤ count, a.val + 3309 * k = sigs.val.length ∧ f.val ≤ keys.val.length ∧
      x.val.length ≤ 2 ^ 40 + (count - k) * 2 ^ 32 ∧
      (spread part.val n.val k ((Rust.bytes keys.val).drop f.val) ((Rust.bytes sigs.val).drop a.val)).map (Rust.bytes x.val ++ ·) = target)
    _ _ _ ?_ ⟨count, le_rfl, by simp [hs], by simp, by omega, by simpa using ht⟩
  rintro ⟨x, a, f⟩ ⟨k, hk, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold parts.spread_loop.body
  dsimp only
  split
  swap
  · rename_i c
    have c : sigs.val.length ≤ a.val := by simpa using c
    obtain rfl : k = 0 := by omega
    simpa [spread, octets] using h4
  rename_i c
  have c : a.val < sigs.val.length := by simpa using c
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  step as ⟨s, es, _⟩
  refine spec_bind (next_call n h h' s) fun len hl => ?_
  rw [es, Rust.bytes_drop] at hl
  have le := next_le n.val ((Rust.bytes keys.val).drop f.val)
  rw [← hl, List.length_drop, Rust.bytes_length] at le
  have small : len.val < 2 ^ 32 := by
    rw [hl, next]; have : faults n.val ≤ 341 := by unfold faults; omega
    split <;> [(unfold long; omega); omega]
  have := keys.property
  rw [spread, ← hl] at h4
  step as ⟨i2, e2⟩
  refine spec_bind (min_call _ _) fun z hz => ?_
  have hz : z.val = a.val + 3309 := by rw [hz, e2, sg]; simp; omega
  step as ⟨i3, e3⟩
  split
  · rename_i d
    have d : part.val < len.val + 3309 := by rw [← sg, ← e3]; exact d
    rw [if_pos d] at h4
    simpa [octets] using h4
  rename_i d
  have d : ¬ part.val < len.val + 3309 := by rw [← sg, ← e3]; exact d
  rw [if_neg d] at h4
  have : (count - (k + 1)) * 2 ^ 32 ≤ 1024 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i4, e4⟩
  step as ⟨s1, es1, l1⟩
  have l1 : s1.val.length = len.val := by have : s1.val.length = i4.val - f.val := l1; omega
  step as ⟨x1, ex1⟩
  have lx1 : x1.val.length = x.val.length + len.val := by simp [ex1, l1]
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have e8 : i8.val = x1.val.length + (part.val - len.val - 3309) := by simpa [e7, e6, sg] using e8
  step as ⟨x2, ex2⟩
  have ex2 : x2.val = x1.val ++ List.replicate (part.val - len.val - 3309) 0#u8 := by
    rw [ex2, List.resize, if_pos (by omega), List.take_of_length_le (by omega), e8]; simp
  step as ⟨s2, es2, l2⟩
  have l2 : s2.val.length = 3309 := by have : s2.val.length = z.val - a.val := l2; omega
  have lx2 : x2.val.length = x.val.length + (part.val - 3309) := by simp [ex2, lx1]; omega
  have fit : x2.val.length + s2.val.length ≤ Usize.max := by omega
  refine spec_bind (Rust.extend_spec x2 s2 fit) fun x3 ex3 => ?_
  step as ⟨f1, ef1⟩
  refine ⟨⟨k, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
  · have : (count - k) * 2 ^ 32 = (count - (k + 1)) * 2 ^ 32 + 2 ^ 32 := by
      rw [show count - k = count - (k + 1) + 1 by omega, Nat.add_mul]; simp
    simp only [ex3, List.length_append, lx2, l2]; omega
  · rw [← h4, Option.map_map, List.drop_drop, List.drop_drop, ef1, hz]
    congr 1
    funext y
    have z0 : Rust.bytes (List.replicate (part.val - len.val - 3309) 0#u8) = zeros (part.val - len.val - 3309) := by
      simp [zeros, Rust.bytes]; exact .inr rfl
    simp only [ex3, ex2, ex1, es1, es2, List.slice, Rust.bytes_append, Rust.bytes_take, Rust.bytes_drop, z0, e4, hz,
      Function.comp, Nat.add_sub_cancel_left, List.append_assoc]

theorem gather_call (w : Words64) (part n : Usize) (hp : 3309 ≤ part.val) (hp' : part.val < 2 ^ 32) (h : 1 ≤ n.val)
    (h' : n.val ≤ 1024) (seeded : Bool) (b : Slice U8) (count : ℕ) (hc : count ≤ 1024)
    (hb : b.val.length = count * part.val) (room : Usize) :
    parts.gather part n seeded b room ⦃ r => (Rust.bytes r.1.val, Rust.bytes r.2.val) =
      gather part.val n.val seeded count (Rust.bytes b.val) ∧ r.1.val.length ≤ 1024 * 10960 ∧ r.2.val.length ≤ 1024 * 3309 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have sg := signature_val
  have top : count * part.val ≤ 1024 * 2 ^ 32 := Nat.mul_le_mul hc hp'.le
  unfold parts.gather parts.gather_loop
  generalize ht : gather part.val n.val seeded count (Rust.bytes b.val) = target
  refine loop.spec_decr_nat (fun (_, _, a) => b.val.length - a.val)
    (fun (x, y, a) => ∃ k ≤ count, a.val + k * part.val = b.val.length ∧ x.val.length + k * 10960 ≤ count * 10960 ∧
      y.val.length + k * 3309 ≤ count * 3309 ∧
      (Rust.bytes x.val ++ (gather part.val n.val seeded k ((Rust.bytes b.val).drop a.val)).1,
        Rust.bytes y.val ++ (gather part.val n.val seeded k ((Rust.bytes b.val).drop a.val)).2) = target)
    _ _ _ ?_ ⟨count, le_rfl, by simp [hb], by simp, by simp [alloc.vec.Vec.with_capacity],
      by simpa [alloc.vec.Vec.with_capacity] using ht⟩
  rintro ⟨x, y, a⟩ ⟨k, hk, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold parts.gather_loop.body
  dsimp only
  rcases k with _ | k
  · rw [if_neg (by simp; omega)]
    exact (spec_ok _).2 ⟨by simpa [gather] using h4, (Nat.le_add_right _ _).trans (h2.trans (Nat.mul_le_mul_right _ hc)),
      (Nat.le_add_right _ _).trans (h3.trans (Nat.mul_le_mul_right _ hc))⟩
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [if_pos (by simp; omega)]
  rw [gather] at h4
  step as ⟨i1, e1⟩
  step as ⟨mid, em⟩
  have em : mid.val = a.val + (part.val - 3309) := by rw [em, e1, sg]
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun x' => x'.val.length ≤ x.val.length + 10960 ∧ Rust.bytes x'.val = Rust.bytes x.val ++
    if seeded then kept n.val (((Rust.bytes b.val).drop a.val).take (part.val - 3309)) else []) ?_ ?_
  · cases seeded with
    | false => simp
    | true =>
      simp only [if_true]
      step as ⟨s, es, ls⟩
      have ls : s.val.length = part.val - 3309 := by have : s.val.length = mid.val - a.val := ls; omega
      refine spec_bind (kept_call n h h' s) fun j ⟨k1, k2⟩ => ?_
      have k3 : j.val ≤ 10960 := by
        have := kept_le h' (Rust.bytes s.val)
        rw [← k2, List.length_take, Rust.bytes_length] at this
        omega
      step as ⟨i5, e5⟩
      step as ⟨s1, es1, l1⟩
      have l1 : s1.val.length = j.val := by have : s1.val.length = i5.val - a.val := l1; omega
      step as ⟨v, ev⟩
      refine ⟨by simp [ev, l1]; omega, ?_⟩
      rw [es, List.slice, Rust.bytes_take, Rust.bytes_drop, em, Nat.add_sub_cancel_left] at k2
      rw [ev, Rust.bytes_append, ← k2, es1, List.slice, Rust.bytes_take, Rust.bytes_drop, e5, Nat.add_sub_cancel_left,
        List.take_take, min_eq_left (by omega)]
  rintro x' ⟨lx, ex⟩
  step as ⟨s, es, ls⟩
  have ls : s.val.length = 3309 := by have : s.val.length = z.val - mid.val := ls; omega
  step as ⟨y', ey⟩
  refine ⟨⟨k, by omega, by omega, by omega, by simp [ey, ls]; omega, ?_⟩, by omega⟩
  have sig : Rust.bytes s.val = (((Rust.bytes b.val).drop a.val).take part.val).drop (part.val - 3309) := by
    rw [es, List.slice, Rust.bytes_take, Rust.bytes_drop, List.drop_take, List.drop_drop, ← em, List.take_eq_take_iff]
    simp; omega
  rw [← h4, List.drop_drop, ← hz, ex, ey, Rust.bytes_append, sig]
  simp

theorem plain_call (w : Words64) (n count : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) (hc : count.val ≤ 1024) (b : Slice U8)
    (hb : b.val.length < 2 ^ 32) : parts.plain n count b ⦃ r => r = true ↔ Plain n.val count.val (Rust.bytes b.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have k32 := key32
  have s16 := set16
  have f341 : faults n.val ≤ 341 := by unfold faults; omega
  have lg : 48 ≤ long (faults n.val) ∧ long (faults n.val) ≤ 11000 := by unfold long; omega
  unfold parts.plain Plain
  have : varve.wire.KEY.val * count.val ≤ 32 * 1024 := by rw [k32]; omega
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun r => r.val = starts n.val (Rust.bytes b.val) ∧ r.val ≤ 2 ^ 33) ?_ ?_
  · unfold parts.starts parts.starts_loop
    refine loop.spec_decr_nat (fun (_, a) => b.val.length - a.val)
      (fun (x, a) => x.val ≤ a.val ∧ a.val ≤ b.val.length + 16 ∧
        x.val + starts n.val ((Rust.bytes b.val).drop a.val) = starts n.val (Rust.bytes b.val)) _ _ _ ?_ ⟨by simp, by simp, by simp⟩
    rintro ⟨x, a⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold parts.starts_loop.body
    dsimp only
    rw [starts] at h3
    split
    swap
    · rename_i c
      have c : b.val.length ≤ a.val := by simpa using c
      rw [if_pos (List.drop_of_length_le (by simpa using c))] at h3
      exact (spec_ok _).2 ⟨h3, by omega⟩
    rename_i c
    have c : a.val < b.val.length := by simpa using c
    rw [if_neg (by intro z; have := congrArg List.length z; simp at this; omega), List.drop_drop] at h3
    step as ⟨s, es, _⟩
    refine spec_bind (next_call n h h' s) fun len hl => ?_
    rw [es, Rust.bytes_drop, next] at hl
    step as ⟨i2, e2⟩
    refine spec_bind (Pₘ := fun y => y.val = x.val + if Helped n.val ((Rust.bytes b.val).drop a.val) then 1 else 0) ?_ ?_
    · split
      · rename_i d
        have d : len.val = long (faults n.val) := by rw [d, e2]
        step as ⟨y, ey⟩
        rw [if_pos (by by_contra q; rw [if_neg q] at hl; omega), ey]
      · rename_i d
        rw [spec_ok, if_neg fun q => d (UScalar.eq_of_val_eq (by rw [hl, if_pos q, e2]))]; rfl
    intro y ey
    have : y.val ≤ x.val + 1 := by rw [ey]; split <;> omega
    step as ⟨a1, ea⟩
    exact ⟨by omega, by omega, by rw [ea, s16, ey]; omega, by omega⟩
  rintro i2 ⟨e2, l2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have : i2.val * i4.val ≤ 2 ^ 33 * 11000 := Nat.mul_le_mul l2 (by omega)
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  rw [Rust.bytes_length, ← e2, ← e3, ← k32, ← e4, ← e5, ← e1, ← e6, decide_eq_true_eq]
  exact ⟨fun q => by rw [← q]; simp, fun q => UScalar.eq_of_val_eq (by simpa using q)⟩

section
variable [Ext]

theorem encoded_call (hc : Codec) {n : ℕ} (c : votes.Certificate) (h : (toCert c).Fits n) (keys : bytes.bytes.Bytes)
    (hk : keys.val.length < 2 ^ 32) : codec.encoded { c with fields := keys } ⦃ r =>
      Rust.bytes r.val = { toCert c with fields := Rust.bytes keys.val }.bytes ∧ r.val.length < 2 ^ 34 ⦄ := by
  have ht : c.tail.val.length ≤ 308 := by simpa [toCert] using h.2.1
  refine spec_mono (hc.1 { c with fields := keys } (by show c.tail.val.length < _; omega) hk) fun r hr => ⟨hr, ?_⟩
  have := bytes_le (toCert { c with fields := keys }) h.1
  rw [← hr] at this
  simp [toCert] at this; omega

theorem before_call (w : Words64) (hc : Codec) (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.before n b ⦃ r => r.map (·.val) = before n.val (Rust.bytes b.val) ⦄ := by
  unfold parts.before before
  refine spec_bind (cut_call w hc n h h' b) fun o ho => ?_
  rcases o with _ | ⟨c, a, z, k⟩
  · have ho : cut _ _ = none := ho
    exact Rust.try_none rfl (by simp [ho])
  obtain ⟨e, -, ha, -⟩ := ho
  refine Rust.try_some ?_
  simp only [uncurry_apply_pair, bytes.bytes.Bytes.is_empty, bind_tc_ok, e, Option.bind_some]
  by_cases q : c.fields.val = [] <;> simp [q, toCert, ha, Rust.bytes]

theorem restore_call (w : Words64) (hc : Codec) (part n : Usize) (hp : 3309 ≤ part.val) (hp' : part.val < 2 ^ 32) (h : 1 ≤ n.val)
    (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.restore part n b ⦃ r => octets r = restore part.val n.val (Rust.bytes b.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have sg := signature_val
  have hh : head n.val ≤ 130 := by unfold head; omega
  unfold parts.restore restore
  refine spec_bind (cut_call w hc n h h' b) fun o ho => ?_
  rcases o with _ | ⟨c, a, z, k⟩
  · have ho : cut _ _ = none := ho
    exact Rust.try_none rfl (by simp [ho, octets])
  obtain ⟨e, fits, ha, hz, le, hk, hk'⟩ := ho
  rw [Rust.bytes_length] at le
  refine Rust.try_some ?_
  simp only [uncurry_apply_pair, e, Option.bind_some, ← hk, List.length_drop, Rust.bytes_length]
  have : k.val * part.val ≤ 1024 * 2 ^ 32 := Nat.mul_le_mul hk' hp'.le
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e1 : i1.val = b.val.length - z.val := by simpa using e1
  split
  · rename_i d
    rw [if_neg fun q => by simp [bne_iff_ne] at d; exact d (by omega)]
    simp [octets]
  rename_i d
  have d : b.val.length - z.val = k.val * part.val := by simp [bne_iff_ne] at d; omega
  rw [if_pos d]
  step as ⟨s, es, ls⟩
  have ls : s.val.length = b.val.length - z.val := ls
  have : k.val * chain_fields.chain_core.SIGNATURE.val ≤ 1024 * 3309 := Nat.mul_le_mul hk' (by omega)
  step as ⟨i, _⟩
  refine spec_bind (gather_call w part n hp hp' h h' c.seed.isSome s k.val hk' (by omega) i) ?_
  rintro ⟨keys, sigs⟩ ⟨r1, l1, l2⟩
  have sd : c.seed.isSome = (toCert c).seed.isSome := by simp [toCert]
  rw [es, Rust.bytes_drop, sd] at r1
  rw [← r1]
  dsimp only at l1 l2
  simp only [uncurry_apply_pair, bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from, bind_tc_ok]
  refine spec_bind (encoded_call hc c fits keys.slice (by show keys.val.length < _; omega)) fun out ⟨o1, o2⟩ => ?_
  step as ⟨s1, es1, l3⟩
  have l3 : s1.val.length = z.val - a.val := l3
  refine spec_bind (Rust.extend_spec out s1 (by omega)) fun x1 e1 => ?_
  have : x1.val.length = out.val.length + s1.val.length := by simp [e1]
  have : (alloc.vec.Vec.deref sigs).val.length = sigs.val.length := by simp
  refine spec_bind (Rust.extend_spec x1 _ (by omega)) fun x2 e2 => (spec_ok _).2 ?_
  simp only [octets, Option.map_some, e2, e1, es1, Rust.bytes_append, o1, List.slice, Rust.bytes_take, Rust.bytes_drop, hz,
    Nat.add_sub_cancel_left, Rust.deref_val]
  rfl

theorem arrange_call (w : Words64) (hc : Codec) (part n : Usize) (hp' : part.val < 2 ^ 32) (h : 1 ≤ n.val)
    (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.arrange part n b ⦃ r => octets r = arrange part.val n.val (Rust.bytes b.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have hh : head n.val ≤ 130 := by unfold head; omega
  unfold parts.arrange arrange
  refine spec_bind (cut_call w hc n h h' b) fun o ho => ?_
  rcases o with _ | ⟨c, a, z, k⟩
  · have ho : cut _ _ = none := ho
    exact Rust.try_none rfl (by simp [ho, octets])
  obtain ⟨e, fits, ha, hz, le, hk, -⟩ := ho
  rw [Rust.bytes_length] at le
  refine Rust.try_some ?_
  simp only [uncurry_apply_pair, e, Option.bind_some]
  step as ⟨s, es, ls⟩
  have ls : s.val.length = b.val.length - a.val := ls
  refine spec_bind (signers_call n k s) fun o1 ⟨g1, g2⟩ => ?_
  have whole : ((Rust.bytes b.val).drop a.val).take (head n.val) ++ (Rust.bytes b.val).drop z.val = Rust.bytes s.val := by
    rw [es, Rust.bytes_drop, hz, ← List.drop_drop, List.take_append_drop]
  rw [← hk, whole, ← g1]
  rcases o1 with _ | who
  · exact Rust.try_none rfl (by simp [octets])
  obtain ⟨w1, w2, w3, w4⟩ := g2 _ rfl
  refine Rust.try_some ?_
  simp only [lift, bind_tc_ok, Option.map_some, Option.bind_some]
  refine spec_bind (set_call _ n (by simp)) fun o2 g3 => ?_
  have vt : Rust.bytes (Array.to_slice c.voters).val = (toCert c).voters := by simp [toCert]
  rw [vt] at g3
  rcases o2 with _ | voters
  · have : ¬ ∀ j ∈ parties (toCert c).voters, j ≤ n.val := fun q => by simp [if_pos q] at g3
    exact Rust.try_none rfl (by rw [if_neg fun q => this q.1]; simp [octets])
  have all : ∀ j ∈ parties (toCert c).voters, j ≤ n.val := by
    by_contra q; simp [if_neg q] at g3
  rw [if_pos all] at g3
  have g3 : Rust.nats voters.val = parties (toCert c).voters := Option.some.inj g3
  have rest : (do
      let b2 ← bytes.bytes.Bytes.new
      let out ← codec.encoded { c with fields := b2 }
      let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := a, «end» := z }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
      let s5 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref c.fields
      let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b { start := z }
      parts.spread part n s5 s6 out1) ⦃ r => octets r =
        (spread part.val n.val (Rust.nats who.val).length (toCert c).fields ((Rust.bytes b.val).drop z.val)).map
          ({ toCert c with fields := [] }.bytes ++ ((Rust.bytes b.val).drop a.val).take (head n.val) ++ ·) ⦄ := by
    step as ⟨b2, e2⟩
    refine spec_bind (encoded_call hc c fits b2 (by simp [e2])) fun out ⟨o1, o2⟩ => ?_
    step as ⟨s4, e4, l4⟩
    have l4 : s4.val.length = z.val - a.val := l4
    step as ⟨out1, e1⟩
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    step as ⟨s6, e6, l6⟩
    have l6 : s6.val.length = b.val.length - z.val := l6
    refine spec_mono (spread_call w part n hp' h h' c.fields s6 k.val (by omega) (by omega) out1 (by simp [e1, l4]; omega))
      fun r hr => ?_
    rw [hr, Rust.nats_length, w1, e6, e1, e4, Rust.bytes_append, o1, e2, List.slice, Rust.bytes_take, Rust.bytes_drop,
      Rust.bytes_drop, hz, Nat.add_sub_cancel_left]
    rfl
  have sd : c.seed.isSome = (toCert c).seed.isSome := by simp [toCert]
  refine Rust.try_some ?_
  dsimp only
  rw [sd]
  split
  · rename_i q
    refine spec_bind (same_call _ _ fun i hi => by have := w4 i (by simpa using hi); omega) fun t ht => ?_
    rw [Rust.deref_val, Rust.deref_val, g3] at ht
    split
    · rename_i q'
      have small : c.fields.val.length < 2 ^ 32 := by
        have := fields_small h' fits
        simp only [toCert, Rust.bytes_length] at this; omega
      refine spec_bind (Refine.Maps.bytes_deref_spec c.fields) ?_
      rintro _ rfl
      refine spec_bind (plain_call w n k h h' (by omega) c.fields small) fun y hy => ?_
      rw [← w1, ← Rust.nats_length] at hy
      split
      · rename_i q2
        rw [if_pos ⟨all, fun _ => ⟨ht.1 q', hy.1 q2⟩⟩]
        exact rest
      · rename_i q2
        rw [if_neg fun y => q2 (hy.2 (y.2 q).2)]
        simp [octets]
    · rename_i q'
      rw [if_neg fun y => q' (ht.2 (y.2 q).1)]
      simp [octets]
  · rename_i q
    rw [if_pos ⟨all, fun y => absurd y q⟩]
    exact rest

end

theorem parts_refine (w : Words64) [Ext] : Parts := fun hc part n b hp hp' => by
  by_cases q : 1 ≤ n.val ∧ n.val ≤ 1024
  · simp only [sized, if_pos q]
    exact ⟨arrange_call w hc part n hp' q.1 q.2 b, restore_call w hc part n hp hp' q.1 q.2 b, before_call w hc n q.1 q.2 b⟩
  · simp only [sized, if_neg q]
    unfold parts.arrange parts.restore parts.before
    rw [cut_out n q b]
    simp only [bind_tc_ok]
    exact ⟨Rust.try_none rfl (by simp [octets]), Rust.try_none rfl (by simp [octets]), Rust.try_none rfl (by simp)⟩

end Refine.ChainFields
