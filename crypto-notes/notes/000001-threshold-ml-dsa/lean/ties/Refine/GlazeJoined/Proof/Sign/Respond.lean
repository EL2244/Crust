import Refine.GlazeJoined.Proof.Sign.ProveTop
import Refine.Glaze.Proof.Link.Ring
/-! # The masked response -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem number_ten (l : List U8) (h : l.length = 10) : number (bytes l) = number (bytes (l.take 5)) + 2 ^ 40 * number (bytes (l.drop 5)) := by
  conv_lhs => rw [← List.take_append_drop 5 l]
  rw [bytes_append, number, List.map_append, Nat.ofDigits_append, List.length_map, bytes_length, List.length_take, h]
  rfl
theorem number_snoc (l : List U8) (i : ℕ) (h : i < l.length) :
    number (bytes (l.take (i + 1))) = number (bytes (l.take i)) + l[i].val * 2 ^ (8 * i) ∧ number (bytes (l.take i)) < 2 ^ (8 * i) := by
  have lt := number_lt (bytes (l.take i))
  rw [bytes_length, List.length_take, min_eq_left h.le, show 256 ^ i = 2 ^ (8 * i) by rw [pow_mul]; norm_num] at lt
  refine ⟨?_, lt⟩
  rw [List.take_succ_eq_append_getElem h, bytes_append, number, List.map_append, Nat.ofDigits_append, List.length_map, bytes_length, List.length_take, min_eq_left h.le,
    pow_mul]
  simp [number, bytes, mul_comm]
variable [Ext]
theorem halves_spec (b : Std.Array U8 10#usize) : sign.add_mask_loop0_loop0 ⟨0#usize, 5#usize⟩ b 0#u64 0#u64 ⦃ r =>
    r.1.val = number (bytes (b.val.take 5)) ∧ r.2.val = number (bytes (b.val.drop 5)) ⦄ := by
  have := usize_big
  have lb : b.val.length = 10 := by simp
  unfold sign.add_mask_loop0_loop0
  refine index_loop _ (fun k s => s.1.val = number (bytes (b.val.take k)) ∧ s.2.val = number (bytes ((b.val.drop 5).take k))) _ _ _ _ (by simp)
    (by simp [number]) ?_ ?_
  · rintro i it it' ⟨lo, hi⟩ h nx ⟨h1, h2⟩
    have h : i.val < 5 := h
    have sh (x : U8) (n : Usize) (e : n.val = 8 * i.val) : (UScalar.cast .U64 x) <<< n ⦃ r => r.val = x.val * 2 ^ (8 * i.val) ⦄ := by
      step as ⟨r, er⟩
      have : x.val * 2 ^ (8 * i.val) < 2 ^ 8 * 2 ^ 40 := Nat.mul_lt_mul_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
      rw [er, e, Nat.shiftLeft_eq, show (UScalar.cast .U64 x).val = x.val by simp, Nat.mod_eq_of_lt (this.trans (by simp [U64.size, U64.numBits]))]
    obtain ⟨a1, a2⟩ := number_snoc b.val i.val (by omega)
    obtain ⟨a3, a4⟩ := number_snoc (b.val.drop 5) i.val (by simp; omega)
    simp only [sign.add_mask_loop0_loop0.body, nx, bind_tc_ok, lift]
    refine spec_bind (Array.index_usize_spec b i (by simp; omega)) fun x ex => spec_bind (Usize.mul_spec (by scalar_tac)) fun n en =>
      spec_bind (sh x n en) fun u eu => spec_bind (Usize.add_spec (by scalar_tac)) fun j ej => ?_
    have ej : j.val = 5 + i.val := ej
    refine spec_bind (Array.index_usize_spec b j (by simp; omega)) fun y ey => spec_bind (Usize.mul_spec (by scalar_tac)) fun m em =>
      spec_bind (sh y m em) fun v ev => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [a1, ← h1, ← ex]; exact Scalar.or_high (h1 ▸ a2) eu
    · rw [a3, ← h2, List.getElem_drop, show b.val[5 + i.val] = y by simp [ey, ej]]; exact Scalar.or_high (h2 ▸ a4) ev
  · rintro it it' ⟨lo, hi⟩ nx ⟨h1, h2⟩
    simp only [sign.add_mask_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h2, List.take_of_length_le (by simp)]⟩
/-- The words v hold the residues m, and they are at most B in size. -/
def Near (v : List I64) (m : ℕ → Residue) (B : ℤ) : Prop := ∀ x (h : x < v.length), (v[x].val : Residue) = m x ∧ |v[x].val| ≤ B
def maskOf (pair label : Bytes) (x : ℕ) : Residue := (number (read (stream cshake "glaze-joined/mask" [pair, label]) (10 * x) 10) : ℕ)
theorem add_mask_spec (v : Slice I64) (m B) (h : Near v.val m B) (hB : B ≤ 2 ^ 40) (pair : Bytes32) (label : Digest) (up : Bool) :
    sign.add_mask v pair label up ⦃ r => r.val.length = v.val.length ∧ Near r.val (fun x => m x + if up then maskOf (bytes pair.val) (bytes label.val) x
      else -maskOf (bytes pair.val) (bytes label.val) x) (B + 2 ^ 21) ⦄ := by
  unfold sign.add_mask
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.draw_new_spec (named "glaze-joined/mask" (by simp)) _ (by simp)) fun d hd => ?_
  rw [show parts _ = [bytes pair.val, bytes label.val] by simp [parts]] at hd
  step as ⟨i, ei⟩
  refine spec_bind (reduce_spec i) fun top et => spec_bind (?_ : WP.spec _ fun r => r.1.val.length = v.val.length ∧ Near r.1.val (fun x => m x +
    if up then maskOf (bytes pair.val) (bytes label.val) x else -maskOf (bytes pair.val) (bytes label.val) x) (B + 2 ^ 21)) ?_
  swap
  · rintro ⟨r, b⟩ hr
    exact spec_bind (array_zero _ 0#u8 (fun _ => rfl) b) fun _ _ => (spec_ok _).2 hr
  have et : (top.val : Residue) = 2 ^ 40 := by rw [et, ei, ZMod.natCast_mod]; simp [U64.size, U64.numBits]
  unfold maskOf
  generalize stream _ _ _ = f at hd ⊢
  unfold sign.add_mask_loop0
  refine index_loop _ (fun k (s : Slice I64 × glaze.draw.Draw × Std.Array U8 10#usize) => Gives s.2.1 f (10 * k) ∧ s.1.val.length = v.val.length ∧ ∀ x (h : x < s.1.val.length),
    if x < k then (s.1.val[x].val : Residue) = m x + (if up then ((number (read f (10 * x) 10) : ℕ) : Residue) else -(number (read f (10 * x) 10) : ℕ)) ∧
      |s.1.val[x].val| ≤ B + 2 ^ 21 else (s.1.val[x].val : Residue) = m x ∧ |s.1.val[x].val| ≤ B) _ _ _ _ (by simp) ⟨hd, rfl, fun x hx => by rw [if_neg (by simp)]; exact h x hx⟩ ?_ ?_
  · rintro k it it' ⟨s, d, b⟩ hk nx ⟨h1, h2, h3⟩
    have hk : k.val < s.val.length := by simpa [← h2] using hk
    dsimp only at h1 h2 h3
    simp only [sign.add_mask_loop0.body, nx, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
    refine spec_bind (Glaze.fill_spec d _ h1) ?_
    rintro ⟨d', y⟩ ⟨l1, e1, g1⟩
    simp only [Array.length_to_slice, show (10#usize).val = 10 from rfl] at l1 e1 g1
    refine spec_bind (halves_spec _) ?_
    rintro ⟨lo, hi⟩ ⟨e2, e3⟩
    rw [Glaze.back_val _ _ l1] at e2 e3
    have e4 := number_ten y.val l1
    rw [← e2, ← e3, e1] at e4
    simp only [uncurry_apply_pair]
    refine spec_bind (reduce_spec hi) fun a ea => spec_bind (prime_mul_spec a top) fun a1 ea1 => spec_bind (reduce_spec lo) fun a2 ea2 => ?_
    have c1 : (UScalar.hcast .I64 a1).val = a1.val := Glaze.Steer.hcast32 a1
    have c2 : (UScalar.hcast .I64 a2).val = a2.val := Glaze.Steer.hcast32 a2
    have b1 : a1.val < 1048573 := ea1 ▸ Nat.mod_lt _ (by norm_num)
    have b2 : a2.val < 1048573 := ea2 ▸ Nat.mod_lt _ (by norm_num)
    step as ⟨w, ew⟩
    rw [c1, c2] at ew
    have ew' : (w.val : Residue) = (number (read f (10 * k.val) 10) : ℕ) := by
      rw [ew, e4, ea1, ea2, Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, et, ea, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_comm, mul_comm]; rfl
    refine spec_bind (?_ : WP.spec _ fun z : I64 => z.val = if up then w.val else -w.val) fun z ez => ?_
    · split
      · exact (spec_ok _).2 rfl
      · step as ⟨z, ez⟩; exact ez
    have old := h3 _ hk
    rw [if_neg (Nat.lt_irrefl _)] at old
    have := abs_le.1 old.2
    have bz : |z.val| ≤ 2 ^ 21 := by rw [ez, abs_le]; split <;> omega
    have := abs_le.1 bz
    refine spec_bind (Slice.index_usize_spec s k hk) fun o eo => ?_
    rw [← eo] at old
    have := abs_le.1 old.2
    step as ⟨n, en⟩
    refine spec_bind (Slice.update_spec s k n hk) fun s' es => (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mul_succ], by simp [es, h2], fun x hx => ?_⟩
    simp only [es, Slice.set_val_eq, List.getElem_set]
    by_cases q : k.val = x
    · subst q
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), en, abs_le]
      refine ⟨?_, by omega, by omega⟩
      rw [Int.cast_add, old.1, ez, ← ew']; cases up <;> simp
    · rw [if_neg q]; exact (if_congr (by omega) rfl rfl).mp (h3 x (by simpa [es] using hx))
  · rintro it it' ⟨s, d, b⟩ nx ⟨-, h2, h3⟩
    simp only [sign.add_mask_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, fun x hx => by have := h3 x hx; rwa [if_pos (show x < v.len.val by simpa [← h2] using hx)] at this⟩

variable {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem masks_spec (label : Digest) (z : zeroize.Zeroizing (Vec I64)) (n : ℕ) (hz : z.val.val = .replicate n 0#i64) :
    sign.respond_loop0 ⟨0#usize, K.set.len⟩ K label z ⦃ r => r.val.val.length = n ∧ Near r.val.val (fun x => ((nats K.set.val).map fun j =>
      if K.id.val < j then maskOf (strs K.pairs.val)[j]! (bytes label.val) x else if j < K.id.val then -maskOf (strs K.pairs.val)[j]! (bytes label.val) x
      else 0).sum) (2 ^ 26) ⦄ := by
  obtain ⟨l1, l2⟩ := E.lengths
  have := E.sizes.signers
  simp only [alloc.vec.Vec.length] at l1 l2
  unfold sign.respond_loop0
  refine index_loop _ (fun k r => r.val.val.length = n ∧ Near r.val.val (fun x => (((nats K.set.val).take k).map fun j =>
    if K.id.val < j then maskOf (strs K.pairs.val)[j]! (bytes label.val) x else if j < K.id.val then -maskOf (strs K.pairs.val)[j]! (bytes label.val) x
    else 0).sum) (k * 2 ^ 21)) _ _ _ _ (by simp) ⟨by simp [hz], fun x h => by simp [hz]⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨h1, h2⟩
    have hi : i.val < K.set.val.length := by simpa using hi
    simp only [sign.respond_loop0.body, nx, bind_tc_ok, kd, zm, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (vec_at _ i hi) fun j ej => ?_
    have lt := E.tested.set.2 j (ej ▸ List.getElem_mem _)
    simp only [List.take_succ_eq_append_getElem (show i.val < (nats K.set.val).length by simpa using hi), List.map_append, List.sum_append,
      show (nats K.set.val)[i.val]'(by simpa using hi) = j.val by simp [nats, ej], List.map_singleton, List.sum_singleton]
    split
    · rename_i c
      have c : j.val ≠ K.id.val := by scalar_tac
      refine spec_bind (vec_at _ j (by omega)) fun a ea => spec_bind (add_mask_spec r.val.slice _ _ h2 (by omega) a label _) fun s ⟨e1, e2⟩ =>
        (spec_ok _).2 ⟨_, rfl, e1.trans h1, fun x hx => ?_⟩
      refine ⟨(e2 x hx).1.trans ?_, (e2 x hx).2.trans_eq (by push_cast; ring)⟩
      rw [Glaze.strs_index _ _ (by omega), ← ea]
      by_cases q : K.id.val < j.val
      · simp [q]
      · simp [q, show j.val < K.id.val by omega]
    · rename_i c
      have c : j.val = K.id.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h1, fun x hx => ⟨by simpa [c] using (h2 x hx).1, (h2 x hx).2.trans (by push_cast; omega)⟩⟩
  · rintro it it' r nx ⟨h1, h2⟩
    simp only [sign.respond_loop0.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.trans (by simp; omega)⟩⟩

theorem respond_spec (label : Digest) (c : Glaze.Ints) (hc : Small 1 (ip c)) (y : Slice Glaze.Ints)
    (hy : y.val.length = (setting g A Φ).l ∧ ∀ v ∈ y.val, Small 45 (ip v)) :
    sign.respond g K label c y ⦃ r => text r = Pool.respond cshake (setting g A Φ) (keyOf g A K) (bytes label.val) (ip c) (y.val.map ip) ⦄ := by
  have w := E.max
  have hN := Glaze.N_val
  obtain ⟨-, kl⟩ := E.kl
  have sc := E.sizes.scale
  have pl : K.share.val.length = (par (setOf g.row.core.format)).l + (par (setOf g.row.core.format)).k := E.tested.share.1
  unfold sign.respond Pool.respond
  simp only [gd, kd, zn, bind_tc_ok]
  refine spec_bind (Glaze.format_l_spec _) fun l el => spec_bind (Usize.mul_spec (by rw [hN]; scalar_tac)) fun n en =>
    spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨ev, _⟩ => spec_bind (masks_spec E label ⟨v⟩ _ ev) fun ms ⟨lm, hm⟩ =>
    spec_bind (prime_inverse_spec _ (by rw [E.tested.rest.1, abs_lt]; omega)) fun inv ⟨_, ei⟩ => spec_bind (Usize.mul_spec (by rw [hN]; scalar_tac)) fun n' _ => ?_
  rw [l_eq, ← el] at hy ⊢
  rw [hN] at en
  generalize hF : (fun x : ℕ => ZMod.val (n := 1048573) _) = F
  refine spec_bind (?_ : WP.spec _ fun r => nats r.val = (List.range (l.val * 256)).map F) fun vals e1 => spec_bind (response_bytes_spec E.made) fun rb _ => ?_
  swap
  · have lv : vals.val.length = l.val * 256 := by simpa using congrArg List.length e1
    have hb : wire.RESPONSE_BITS.val = 20 := by simp [wire.RESPONSE_BITS]
    refine spec_mono (pack_bits_spec E.w64 _ _ (by omega) (fun x hx => ?_) _ (by simp; omega)) fun r ⟨e, _⟩ => by rw [e, hb, deref_val, e1]; rfl
    have : x.val ∈ nats vals.val := List.mem_map_of_mem (by simpa using hx)
    rw [e1, ← hF] at this
    obtain ⟨_, _, e⟩ := List.mem_map.1 this
    rw [hb, ← e]; exact (ZMod.val_lt _).trans (by norm_num)
  unfold sign.respond_loop1
  refine index_loop _ (fun j r => nats r.val = (List.range (j * 256)).map F) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  swap
  · rintro it it' r nx h
    simp only [sign.respond_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro j it it' r hj nx h
  simp only [sign.respond_loop1.body, nx, bind_tc_ok, kd]
  refine spec_bind (vec_at _ j (by omega)) fun sh es => spec_bind (Glaze.mul_sparse_spec c sh hc fun v hv =>
    (E.tested.share.2 _ (es ▸ List.getElem_mem _) v hv).trans (by norm_num)) fun cs ⟨e2, s2⟩ =>
    spec_bind (?_ : WP.spec _ fun r => nats r.val = (List.range ((j.val + 1) * 256)).map F) fun r' h' =>
    spec_bind (array_zero _ 0#i64 (fun _ => rfl) cs) fun _ _ => (spec_ok _).2 ⟨_, rfl, h'⟩
  unfold sign.respond_loop1_loop0
  refine index_loop _ (fun i r => nats r.val = (List.range (j.val * 256 + i)).map F) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  swap
  · rintro it it' r nx h
    simp only [sign.respond_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, hN, Nat.succ_mul]⟩
  rintro i it it' r hi nx h
  rw [hN] at hi
  have lr : r.val.length = j.val * 256 + i.val := by simpa using congrArg List.length h
  simp only [sign.respond_loop1_loop0.body, nx, bind_tc_ok, zd, lift]
  have at' (a : Glaze.Ints) (e : ℕ) (s : Small e (ip a)) : (ip a)[i.val]! = a.val[i.val]!.val ∧ |a.val[i.val]!.val| < 2 ^ e := by
    have : (ip a)[i.val]! = a.val[i.val]!.val := by simp [ip, hi]
    exact ⟨this, this ▸ s _ (by rw [getElem!_pos (ip a) _ hi]; exact Vector.getElem_mem _)⟩
  obtain ⟨a1, a2⟩ := at' cs 49 s2
  refine spec_bind (Mldsa.read_spec cs i hi) fun x ex => spec_bind (reduce_signed_spec x (ex ▸ a2.trans (by norm_num))) fun x1 e3 =>
    spec_bind (prime_mul_spec x1 inv) fun x2 e4 => spec_bind (Slice.index_usize_spec y j (by scalar_tac)) fun yj ey =>
    spec_bind (Mldsa.read_spec yj i hi) fun u eu => ?_
  obtain ⟨a3, a4⟩ := at' yj 45 (hy.2 _ (ey ▸ List.getElem_mem _))
  rw [← eu] at a3 a4
  have c2 : (UScalar.hcast .I64 x2).val = x2.val := Glaze.Steer.hcast32 x2
  have b2 : x2.val < 1048573 := e4 ▸ Nat.mod_lt _ (by norm_num)
  have := abs_lt.1 a4
  step as ⟨t, et⟩
  refine spec_bind (Usize.mul_spec (by rw [hN]; scalar_tac)) fun p ep => ?_
  rw [hN] at ep
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun q eq => spec_bind (vec_at' _ q (by omega)) fun mk em => ?_
  obtain ⟨m1, m2⟩ := hm q.val (by omega)
  rw [← em] at m1 m2
  have := abs_le.1 m2
  step as ⟨t', et'⟩
  refine spec_bind (reduce_signed_spec t' (by rw [abs_lt]; omega)) fun z ez => spec_bind (alloc.vec.Vec.push_spec r z (by omega)) fun r' er =>
    (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [← Nat.add_assoc, List.range_succ, List.map_append, ← h, er, nats_append]
  refine congrArg (_ ++ [·]) ?_
  have e5 : ((z.val : ℤ) : Residue) = (t'.val : Residue) := by rw [ez]; exact ZMod.intCast_mod _ 1048573
  have e6 : (x1.val : Residue) = (x.val : Residue) := by rw [← Int.cast_natCast, e3]; exact ZMod.intCast_mod _ 1048573
  refine hF ▸ (ZMod.val_cast_of_lt (n := 1048573) (a := z.val) (by omega)).symm.trans (congrArg ZMod.val ?_)
  rw [← Int.cast_natCast, e5, et', et, c2, Int.cast_add, Int.cast_add, m1, e4,
    Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul, e6, ei, eq, ep]
  simp only [show (j.val * 256 + i.val) / 256 = j.val by omega, show (j.val * 256 + i.val) % 256 = i.val by omega, keyOf, keyWith]
  rw [at_map ip _ (by omega), at_map ip _ (by omega), ← ey, ← es, ← e2, a1, a3, ex]
  rfl

end Refine.GlazeJoined.Sign
