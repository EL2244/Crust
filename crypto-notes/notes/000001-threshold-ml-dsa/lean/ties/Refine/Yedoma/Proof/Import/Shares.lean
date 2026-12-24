import Refine.Yedoma.Statement.Import
import Refine.Yedoma.Proof.Short
import Refine.SeedEngine.Proof.Hash
import Refine.Mldsa.Proof.Scalar
/-! # The sharings of the import -/
noncomputable section
namespace Refine.Yedoma.Import
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical ControlFlow
open Refine.SeedEngine (Matches Words64 Tape manyBelowQ manyBelowP pack digest oracle)
open Refine.Mldsa (Gives read)
open Common (Bytes q)

/-- The modulus. -/
def modulus (short : Bool) : ℕ := if short then 1021 else q
theorem key_val : profile.KEY.val = 2816 := by simp [profile.KEY]
theorem modulus_pos (short : Bool) : 0 < modulus short := by cases short <;> simp [modulus, q]
theorem wipes {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  have each : ∀ l : List Z, zeroize.each inst.zeroize l ⦃ _ => True ⦄ := fun l => by
    induction l with
    | nil => simp [zeroize.each]
    | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => by simp
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (each _) fun _ _ => by simp
theorem wipes32 (v : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipes _ (fun _ => by simp [zeroize.Zeroize.Blanket.zeroize]) v

theorem clone32 (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem points_length (m x rows) : (points m x rows).length = 2816 := by simp [points]
theorem points_lt (short x rows) : ∀ a ∈ points (modulus short) x rows, a < modulus short := by
  simp only [points, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  exact Nat.mod_lt _ (modulus_pos short)
theorem points_get (m x rows) {i} (h : i < 2816) : (points m x rows)[i]! = rows.foldl (fun sum r => sum * x + r[i]!) 0 % m := by
  simp [points, h]
theorem points_snoc (m x rows r) {i} (h : i < 2816) : (points m x (rows ++ [r]))[i]! = ((points m x rows)[i]! * x + r[i]!) % m := by
  rw [points_get _ _ _ h, points_get _ _ _ h, List.foldl_append]
  simp [Nat.add_mod, Nat.mul_mod]
theorem nats_ext {l : List U32} {m : List ℕ} (h : l.length = m.length) (e : ∀ i < l.length, (l[i]!).val = m[i]!) : nats l = m := by
  refine List.ext_getElem (by simpa) fun i h1 h2 => ?_
  have := e i (by simpa using h1)
  rw [getElem!_pos l i (by simpa using h1), getElem!_pos m i h2] at this
  simpa [nats] using this
theorem nats_get (l : List U32) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  by_cases h : i < l.length
  · simp [nats, h]
  · simp [nats, getElem!_neg, h]
theorem residues_get {m n l} (h : Residues m n l) {i} (hi : i < n) : l[i]! < m := by
  rw [getElem!_pos l i (h.1 ▸ hi)]; exact h.2 _ (List.getElem_mem _)

theorem step_spec (short : Bool) (a x b : U32) (ha : a.val < modulus short) (hx : x.val < 1021) (hb : b.val < modulus short) :
    (if short then do let i ← seed_engine.fp.mul a x; seed_engine.fp.add i b else do let i ← mldsa.ring.mul a x; mldsa.ring.add i b)
      ⦃ r => r.val = (a.val * x.val + b.val) % modulus short ⦄ := by
  cases short <;> simp only [modulus, if_true, if_false, Bool.false_eq_true] at *
  · have hx' : x.val < q := hx.trans (by decide)
    refine spec_bind (Mldsa.mul_spec a x ha hx') fun i ⟨h1, h2⟩ => spec_mono (Mldsa.add_spec i b h1 hb) fun r ⟨h3, h4⟩ => ?_
    rw [h2] at h4
    have : (r.val : ZMod q) = ((a.val * x.val + b.val : ℕ) : ZMod q) := by push_cast; exact h4
    rw [← Nat.mod_eq_of_lt h3]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · refine spec_bind (fp_mul_spec a x ha hx) fun i h1 => spec_mono (fp_add_spec i b (by omega) hb) fun r h => ?_
    rw [h, h1, Nat.mod_add_mod]

theorem horner_spec (short : Bool) (sums next : Slice U32) (x : U32) (rows : List (List ℕ)) (hx : x.val < 1021)
    (hs : nats sums.val = points (modulus short) x.val rows) (hn : Residues (modulus short) 2816 (nats next.val)) :
    yedoma.import.horner sums x next short ⦃ r => nats r.val = points (modulus short) x.val (rows ++ [nats next.val]) ⦄ := by
  have ls : sums.val.length = 2816 := by rw [← nats_length, hs, points_length]
  have ln : next.val.length = 2816 := by simpa using hn.1
  unfold yedoma.import.horner yedoma.import.horner_loop
  refine index_loop _ (fun k (s : Slice U32) => s.val.length = 2816 ∧ ∀ i < 2816,
    (s.val[i]!).val = if i < k then (points (modulus short) x.val (rows ++ [nats next.val]))[i]! else (sums.val[i]!).val) _ _ _ _
    (by simp) ⟨ls, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    rw [key_val] at hi
    simp only [yedoma.import.horner_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have a1 : (s.val[i.val]!).val = (points (modulus short) x.val rows)[i.val]! := by rw [h2 _ hi, if_neg (by omega), ← hs, nats_get]
    have a2 : (s.val[i.val]!).val < modulus short := by
      rw [a1, points_get _ _ _ hi]; exact Nat.mod_lt _ (modulus_pos _)
    have a3 : (next.val[i.val]!).val < modulus short := by rw [← nats_get]; exact residues_get hn hi
    have e1 : Slice.index_usize s i = ok s.val[i.val]! := by
      obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.index_usize_spec s i (by simp [h1, hi])); rw [e, hy]; simp [h1, hi]
    have e2 : Slice.index_usize next i = ok next.val[i.val]! := by
      obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.index_usize_spec next i (by simp [ln, hi])); rw [e, hy]; simp [ln, hi]
    simp only [e1, e2, bind_tc_ok]
    refine spec_bind (step_spec short _ x _ a2 hx a3) fun y hy => ?_
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', h1], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [if_pos (by omega), points_snoc _ _ _ _ hj, ← a1, nats_get, ← hy, hs']
      simp [h1, hj]
    · have : s'.val[j]! = s.val[j]! := by rw [hs']; simp_lists
      rw [this, h2 j hj]
      by_cases c' : j < i.val
      · rw [if_pos c', if_pos (by omega)]
      · rw [if_neg c', if_neg (by omega)]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [yedoma.import.horner_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, nats_ext (by rw [h1, points_length]) fun i hi => ?_⟩
    rw [h2 i (by omega), if_pos (by rw [key_val]; omega)]

theorem draw_spec (short : Bool) {st t i l j} (out : Slice U32) (h : Gives st t i) (ho : out.val.length = 2816)
    (e : (if short then manyBelowP else manyBelowQ) t 2816 i = some (l, j)) :
    yedoma.import.draw st out short ⦃ st' r => nats r.val = l ∧ Residues (modulus short) 2816 l ∧ Gives st' t j ⦄ := by
  unfold yedoma.import.draw
  cases short <;> simp only [modulus, if_true, if_false, Bool.false_eq_true] at *
  · obtain ⟨a, b, -⟩ := SeedEngine.Proof.manyBelowQ_facts e
    exact spec_mono (SeedEngine.Proof.residues_spec st out h (ho ▸ e)) fun _ ⟨x, y⟩ => ⟨x, ⟨a, b⟩, y⟩
  · obtain ⟨a, b, -⟩ := SeedEngine.Proof.Pads.manyBelowP_facts e
    exact spec_mono (fp_residues_spec out h (ho ▸ e)) fun _ ⟨x, y⟩ => ⟨x, ⟨a, b⟩, y⟩

/-- The vectors of n holders hold the points on these rows. -/
def Holds (short : Bool) (n slot : ℕ) (rows : List (List ℕ)) (out : List (alloc.vec.Vec U32)) : Prop :=
  out.length = n ∧ ∀ j < n, nats (out[j]!).val = points (modulus short) (j + 1 + slot) rows

theorem round_spec (short : Bool) (n slot : Usize) (out : alloc.vec.Vec (alloc.vec.Vec U32)) (next : alloc.vec.Vec U32) (rows)
    (hn : n.val ≤ 31) (hs : slot.val ≤ 32) (h : Holds short n.val slot.val rows out.val)
    (hx : Residues (modulus short) 2816 (nats next.val)) :
    yedoma.import.share_loop0_loop0 ⟨0#usize, n⟩ slot short out next ⦃ r => Holds short n.val slot.val (rows ++ [nats next.val]) r.val ⦄ := by
  unfold yedoma.import.share_loop0_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U32)) => o.val.length = n.val ∧ ∀ j < n.val,
    nats (o.val[j]!).val = points (modulus short) (j + 1 + slot.val) (if j < k then rows ++ [nats next.val] else rows)) _ _ _ _
    (by simp) ⟨h.1, by simpa using h.2⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [yedoma.import.share_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back, hv, hback⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have c : (UScalar.cast .U32 i2).val = i.val + 1 + slot.val := by
      rw [UScalar.cast_val_eq, e2, e1]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have hv' : v = o.val[i.val]! := by rw [hv]; simp [h1, hi]
    refine spec_bind (horner_spec short _ _ _ rows (by omega) (by rw [c]; have := h2 _ hi; rw [if_neg (by omega), ← hv'] at this; exact this) (by simpa using hx)) fun s hs' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun j hj => ?_⟩
    rw [hback]
    by_cases c' : j = i.val
    · subst c'
      rw [if_pos (by omega)]
      simpa [h1, hj, c] using hs'
    · have : (o.set i ⟨s⟩).val[j]! = o.val[j]! := by simp_lists
      rw [this, h2 j hj]
      by_cases c'' : j < i.val
      · rw [if_pos c'', if_pos (by omega)]
      · rw [if_neg c'', if_neg (by omega)]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [yedoma.import.share_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => by rw [h2 j hj, if_pos hj]⟩

theorem draws_length {t short k i rows j} (e : draws t short k i = some (rows, j)) : rows.length = k := by
  induction k generalizing i rows with
  | zero => cases e; rfl
  | succ k ih =>
    obtain ⟨a, -, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    cases e4
    simp [ih e3]

theorem share_spec (short : Bool) (values : Slice U32) (p : profile.Profile) (slot : Usize) {st t i rows j} (hn : p.n.val ≤ 31)
    (hf : p.f.val ≤ 31) (hs : slot.val ≤ 32) (hv : Residues (modulus short) 2816 (nats values.val)) (h : Gives st t i)
    (e : draws t short p.f.val i = some (rows, j)) :
    yedoma.import.share values p slot short st ⦃ r st' => Holds short p.n.val slot.val (rows ++ [nats values.val]) r.val ∧ Gives st' t j ⦄ := by
  have lr := draws_length e
  unfold yedoma.import.share
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.KEY rfl as ⟨v, hv0, lv⟩
  step with alloc.vec.from_elem_spec _ v p.n (clone32 v) as ⟨out, ho, lo⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.KEY rfl as ⟨next, _, lx⟩
  step as ⟨k, hk⟩
  have key : yedoma.import.share_loop0 ⟨0#usize, k⟩ values p.n p.f slot short st out next ⦃ s o _ =>
      Holds short p.n.val slot.val (rows ++ [nats values.val]) o.val ∧ Gives s t j ⦄ := by
    unfold yedoma.import.share_loop0
    refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U32) =>
      x.2.2.val.length = 2816 ∧ Holds short p.n.val slot.val ((rows ++ [nats values.val]).take d) x.2.1.val ∧
      ∃ i', Gives x.1 t i' ∧ draws t short (p.f.val - d) i' = some (rows.drop d, j)) _ _ _ _ (by simp)
      ⟨by simpa [key_val] using lx, ⟨by simpa using lo, fun a ha => ?_⟩, i, h, by simpa using e⟩ ?_ ?_
    · show nats (out.val[a]!).val = points _ _ []
      rw [ho, getElem!_pos _ _ (by simpa using ha), List.getElem_replicate, hv0, key_val]
      exact List.ext_getElem (by simp only [nats_length, List.length_replicate, points_length]) fun i h1 h2 => by
        simp only [nats, List.getElem_map, List.getElem_replicate, points, List.foldl_nil, Nat.zero_mod]; rfl
    · rintro d it it' ⟨s, o, x⟩ hd en ⟨h1, h2, i', h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [yedoma.import.share_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      have one : (if d = p.f then do
            let (s2, back) ← lift x.deref_mut
            let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 values
            ok (s, back s3)
          else do
            let (s2, back) ← lift x.deref_mut
            let (s3, s4) ← yedoma.import.draw s s2 short
            ok (s3, back s4)) ⦃ s' y => Residues (modulus short) 2816 (nats y.val) ∧
          (rows ++ [nats values.val]).take (d.val + 1) = (rows ++ [nats values.val]).take d.val ++ [nats y.val] ∧
          ∃ i', Gives s' t i' ∧ draws t short (p.f.val - (d.val + 1)) i' = some (rows.drop (d.val + 1), j) ⦄ := by
        simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
        split <;> rename_i c
        · have c' : d.val = p.f.val := by rw [c]
          have lv' : values.val.length = 2816 := by simpa using hv.1
          refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ values (h1.trans lv'.symm)) fun y hy => (spec_ok _).2 ?_
          subst hy
          refine ⟨hv, ?_, i', h3, ?_⟩
          · rw [c', List.take_of_length_le (by simp [lr]), List.take_left' lr]; rfl
          · rw [c', Nat.sub_self, List.drop_of_length_le (by omega)] at h4
            rw [c', show p.f.val - (p.f.val + 1) = 0 by omega, List.drop_of_length_le (by omega)]; exact h4
        · have c' : d.val < p.f.val := by have : d.val ≠ p.f.val := fun h => c (UScalar.eq_of_val_eq h); omega
          rw [show p.f.val - d.val = p.f.val - (d.val + 1) + 1 by omega] at h4
          obtain ⟨a, e1, e2⟩ := Option.bind_eq_some_iff.1 h4
          obtain ⟨b, e3, e4⟩ := Option.map_eq_some_iff.1 e2
          obtain ⟨e5, rfl⟩ := Prod.mk.inj e4
          rw [List.drop_eq_getElem_cons (by omega)] at e5
          obtain ⟨e6, e7⟩ := List.cons.inj e5
          refine spec_bind (draw_spec short _ h3 h1 e1) fun ⟨s', y⟩ ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨y1 ▸ y2, ?_, _, y3, e7 ▸ e3⟩
          show _ = _ ++ [nats y.val]
          rw [y1, e6, List.take_succ_eq_append_getElem (by simp; omega), List.getElem_append_left]
      refine spec_bind one fun ⟨s', y⟩ ⟨y1, y2, y3⟩ => spec_bind (round_spec short p.n slot o y _ hn hs h2 y1) fun o' ho' => ?_
      exact (spec_ok _).2 ⟨_, rfl, by simpa using y1.1, y2 ▸ ho', y3⟩
    · rintro it it' ⟨s, o, x⟩ en ⟨h1, h2, i', h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [yedoma.import.share_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      rw [hk, List.take_of_length_le (by simp [lr])] at h2
      rw [hk, show p.f.val - (p.f.val + 1) = 0 by omega] at h4
      obtain rfl : i' = j := (Prod.mk.inj (Option.some.inj h4)).2
      exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
  refine spec_bind key fun ⟨s, o, x⟩ hx => spec_bind (wipes32 x) fun _ _ => (spec_ok _).2 hx

/-- The vectors hold the points of all sharings. -/
def HoldAll (n slots : ℕ) (all : List (List (List ℕ))) (r : List (alloc.vec.Vec (alloc.vec.Vec U32))) : Prop :=
  r.length = slots + 1 ∧ all.tail.length = slots ∧ Holds false n 0 all.headI (r[0]!).val ∧ ∀ s < slots, Holds true n s all.tail[s]! (r[s + 1]!).val

theorem vectors_spec (values short : Slice U32) (p : profile.Profile) {st t all} (hn : p.n.val ≤ 31) (hf : p.f.val ≤ 31)
    (hs : p.slots.val ≤ 32) (hv : Residues q 2816 (nats values.val)) (hw : Residues 1021 2816 (nats short.val)) (h : Gives st t 64)
    (e : sharings (.of p) t (nats values.val) (nats short.val) = some all) :
    yedoma.import.vectors values short p st ⦃ r _ => HoldAll p.n.val p.slots.val all r.val ⦄ := by
  obtain ⟨⟨first, i⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨rest, j⟩, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
  obtain rfl : (first ++ [nats values.val]) :: rest = all := Option.some.inj e4
  unfold yedoma.import.vectors
  step as ⟨k, hk⟩
  refine spec_bind (share_spec false values p 0#usize hn hf (by simp) hv h e1) fun ⟨v, s1⟩ ⟨v1, v2⟩ => ?_
  simp only [uncurry_apply_pair]
  have big := usize_big
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity _ k) v (by rw [with_capacity_val, List.length_nil]; omega) as ⟨out, ho⟩
  unfold yedoma.import.vectors_loop
  let f : List (List (List ℕ)) × ℕ → ℕ → Option (List (List (List ℕ)) × ℕ) := fun x _ => do
    let (rows, i) ← draws t true p.f.val x.2
    pure (x.1 ++ [rows ++ [nats short.val]], i)
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) => ∃ acc i', Gives x.1 t i' ∧
    (List.range' k (p.slots.val - k)).foldlM f (acc, i') = some (rest, j) ∧
    HoldAll p.n.val k ((first ++ [nats values.val]) :: acc) x.2.val) _ _ _ _ (by simp)
    ⟨[], i, v2, by rw [List.range_eq_range'] at e3; exact e3, by simp [ho], rfl, by simpa [ho] using v1, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, o⟩ hd en ⟨acc, i', h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h3 h4 h5 h6
    simp only [yedoma.import.vectors_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [show p.slots.val - d.val = p.slots.val - (d.val + 1) + 1 by omega, List.range'_succ, List.foldlM_cons] at h2
    obtain ⟨⟨acc', i''⟩, g1, g2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨⟨rows, i3⟩, g3, g4⟩ := Option.bind_eq_some_iff.1 g1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj g4)
    refine spec_bind (share_spec true short p d hn hf (by omega) hw h1 g3) fun ⟨w, s'⟩ ⟨w1, w2⟩ => ?_
    simp only [uncurry_apply_pair]
    have := usize_big
    step as ⟨o', ho'⟩
    simp only [List.tail_cons, List.headI_cons] at h4 h5 h6
    refine ⟨_, rfl, _, _, w2, g2, by simp [ho', h3], by simp [h4], ?_, fun a ha => ?_⟩
    · rw [ho', List.getElem!_append_left _ _ _ (by omega)]; exact h5
    · simp only [List.tail_cons]
      by_cases c : a < d.val
      · rw [ho', List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega)]; exact h6 a c
      · obtain rfl : a = d.val := by omega
        rw [ho', List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), h3, h4, Nat.sub_self, Nat.sub_self]
        exact w1
  · rintro it it' ⟨s, o⟩ en ⟨acc, i', h1, h2, h3⟩
    simp only [yedoma.import.vectors_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [Nat.sub_self] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    exact (spec_ok _).2 ⟨_, rfl, h3⟩

end Refine.Yedoma.Import
