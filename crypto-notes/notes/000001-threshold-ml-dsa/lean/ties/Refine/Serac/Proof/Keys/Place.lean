import Refine.Serac.Statement.Keys
import Refine.NunatakCores.Proof.Keys
import Refine.SeedEngine.Proof.Wide
/-! # The reader of secret vectors -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open serac.key (Place)
open Refine.NunatakCores (bytesK)
open Refine.NunatakCores.Proof.Keys (umax pack_length)
open Refine.NunatakCores.Proof.Secret (cut cut_length cut_add number_cut le_number ofDigits_split split_ofDigits number_pack kBytes_kOf)

namespace Packed
/-- Rows of len values under the bound, and their bytes at w bits a value. -/
def Ranged (bound len : ℕ) (L : List (List ℕ)) : Prop := ∀ l ∈ L, l.length = len ∧ ∀ x ∈ l, x < bound
def glued (w : ℕ) (L : List (List ℕ)) : Bytes := L.flatMap (pack w)
/-- What a reader of n rows gives on the bytes c: the flag stays zero exactly if c packs such rows, and these are then the result. -/
def Reads (w bound len n : ℕ) (c : Bytes) (o : U64) (L : List (List ℕ)) (o' : U64) : Prop :=
  (o'.val = 0 → o.val = 0 ∧ Ranged bound len L ∧ glued w L = c) ∧
  (o.val = 0 → ∀ M : List (List ℕ), M.length = n → Ranged bound len M → glued w M = c → o'.val = 0)
theorem Ranged.tail {bound len : ℕ} {l : List ℕ} {L : List (List ℕ)} (h : Ranged bound len (l :: L)) : Ranged bound len L :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem glued_length {w bound len : ℕ} {L : List (List ℕ)} (h : Ranged bound len L) : (glued w L).length = (len * w + 7) / 8 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [glued, List.flatMap_cons, List.length_append, ← glued, ih h.tail, pack_length, (h a List.mem_cons_self).1, List.length_cons]; ring
theorem pack_inj {w : ℕ} {a b : List ℕ} (ha : ∀ x ∈ a, x < 2 ^ w) (hb : ∀ x ∈ b, x < 2 ^ w) (hl : a.length = b.length)
    (e : pack w a = pack w b) : a = b := by
  have := congrArg (fun c => split w a.length (number c)) e
  simp only [number_pack ha, number_pack hb] at this
  rwa [split_ofDigits ha, hl, split_ofDigits hb] at this
theorem glued_inj {w bound len : ℕ} (hw : bound ≤ 2 ^ w) {L M : List (List ℕ)} (h : Ranged bound len L) (h' : Ranged bound len M)
    (hl : L.length = M.length) (e : glued w L = glued w M) : L = M := by
  induction L generalizing M with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x L ih =>
    cases M with
    | nil => cases hl
    | cons y M =>
      obtain ⟨hx, rx⟩ := h x List.mem_cons_self
      obtain ⟨hy, ry⟩ := h' y List.mem_cons_self
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [pack_length, pack_length, hx, hy])
      rw [ih h.tail h'.tail (by simpa using hl) e2,
        pack_inj (fun z hz => (rx z hz).trans_le hw) (fun z hz => (ry z hz).trans_le hw) (hx.trans hy.symm) e1]
theorem Reads.zero (w bound len : ℕ) (o : U64) : Reads w bound len 0 [] o [] o :=
  ⟨fun c => ⟨c, by simp [Ranged], rfl⟩, fun c _ _ _ _ => c⟩
theorem Reads.snoc {w bound len n : ℕ} {c d : Bytes} {o o₁ o₂ : U64} {L : List (List ℕ)} {l : List ℕ}
    (h : Reads w bound len n c o L o₁) (h' : Reads w bound len 1 d o₁ [l] o₂) (hc : c.length = (len * w + 7) / 8 * n) :
    Reads w bound len (n + 1) (c ++ d) o (L ++ [l]) o₂ := by
  refine ⟨fun z => ?_, fun z M lM rM e => ?_⟩
  · obtain ⟨z1, r1, e1⟩ := h'.1 z
    obtain ⟨z0, r0, e0⟩ := h.1 z1
    refine ⟨z0, fun x hx => (List.mem_append.1 hx).elim (r0 x) (r1 x), ?_⟩
    rw [← e0, ← e1, glued, List.flatMap_append]; rfl
  · obtain ⟨M, x, rfl⟩ : ∃ M' x, M = M' ++ [x] := ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; cases lM)).symm⟩
    have lM : M.length = n := by simpa using lM
    have r0 : Ranged bound len M := fun y hy => rM y (List.mem_append_left _ hy)
    rw [glued, List.flatMap_append] at e
    obtain ⟨e1, e2⟩ := List.append_inj e ((glued_length r0).trans (by rw [lM, hc]))
    exact h'.2 (h.2 z M lM r0 e1) [x] rfl (fun y hy => rM y (List.mem_append_right _ hy)) e2
theorem or_zero {x y z : U64} (h : z.val = (x ||| y).val) : z.val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [h, UScalar.val_or, Nat.or_eq_zero_iff]
theorem split_lt (w n x : ℕ) : ∀ y ∈ split w n x, y < 2 ^ w := fun y hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact Nat.mod_lt _ (by positivity)

theorem range_loop (out : Slice U64) (bound o : U64) (hb : 1 ≤ bound.val) (hb' : bound.val < 2 ^ 63) (h : ∀ x ∈ nats out.val, x < 2 ^ 63) :
    Place.values_loop ⟨0#usize, out.len⟩ o out bound ⦃ r => (r.val = 0 ↔ o.val = 0 ∧ ∀ x ∈ nats out.val, x < bound.val) ⦄ := by
  unfold Place.values_loop
  refine index_loop _ (fun i (r : U64) => (r.val = 0 ↔ o.val = 0 ∧ ∀ x ∈ nats (out.val.take i), x < bound.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < out.val.length := by simpa using hi
    simp only [Place.values_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    step as ⟨d, hd⟩
    step as ⟨top, htop⟩
    step as ⟨r1, hr1⟩
    have ly : y.val < 2 ^ 63 := h _ (List.mem_map_of_mem (hy ▸ List.getElem_mem _))
    have et : top.val = 0 ↔ y.val < bound.val := by
      have := Scalar.top_of_sub (x := m) (y := y) (k := 63) rfl (by omega) ly
      rw [htop, hd]
      erw [this]
      split_ifs <;> simp only [false_iff, true_iff] <;> omega
    refine ⟨_, rfl, ?_⟩
    rw [or_zero (x := r) (y := top) hr1, hr, et, List.take_succ_eq_append_getElem hi, nats_append, List.forall_mem_append, ← hy]
    simp [nats, and_assoc]
  · intro it it' r e hr
    simp only [Place.values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem last_byte {t : Bytes} {n k : ℕ} (hc : t.length = n + 1) : (t[n]!).val / 2 ^ k = 0 ↔ number t < 2 ^ (8 * n + k) := by
  have e : number t / 256 ^ n = (t[n]!).val := by
    rw [← Take.number_drop, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), getElem!_pos t n (by omega)]
    simp [number]
  rw [← e, Nat.div_div_eq_div_mul, Nat.div_eq_zero_iff, pow_add, pow_mul]
  simp

variable (W : Words64)
include W
theorem values_spec (a : Place) (b : Slice U8) (out : Slice U64) (bits : Usize) (bound : U64) {n : ℕ} (hn : n = (out.val.length * bits.val + 7) / 8)
    (h0 : 1 ≤ out.val.length) (h1 : out.val.length < 2 ^ 32) (hb : 1 ≤ bits.val ∧ bits.val ≤ 56) (hq : 1 ≤ bound.val ∧ bound.val ≤ 2 ^ bits.val)
    (h : a.at.val + n ≤ b.val.length) : Place.values a b out bits bound ⦃ a' r => r.val.length = out.val.length ∧ a'.at.val = a.at.val + n ∧
      (∀ x ∈ nats r.val, x < 2 ^ bits.val) ∧
      Reads bits.val bound.val out.val.length 1 (cut (bytes b.val) a.at.val n) a.over [nats r.val] a'.over ⦄ := by
  unfold Place.values seed_engine.wire.bytes
  have big := umax W
  have := b.property
  have p56 : 2 ^ bits.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hb.2
  have m1 : out.val.length * bits.val ≤ 2 ^ 32 * 56 := Nat.mul_le_mul h1.le hb.2
  have m0 : 1 * 1 ≤ out.val.length * bits.val := Nat.mul_le_mul h0 hb.1
  step as ⟨i0, e0⟩
  step as ⟨len, el⟩
  have el : len.val = n := by rw [el, e0, hn]; simp
  refine spec_bind (core.slice.Slice.fill.spec _ out 0#u64 ((spec_ok _).2 rfl)) fun z ⟨z1, z2⟩ => ?_
  have z1 : z.val.length = out.val.length := z1
  step as ⟨i1, e1⟩
  step as ⟨s, hs, ls⟩
  have es : bytes s.val = cut (bytes b.val) a.at.val n := by
    rw [hs, List.slice, bytes_take, bytes_drop, show i1.val - a.at.val = n by omega]; rfl
  generalize hc : cut (bytes b.val) a.at.val n = c at es
  have lc : c.length = n := by rw [← hc, cut_length (by simpa using h)]
  step with Pads.wide_run W z s bits true hb.2 (by rw [z1, ← hn, ← bytes_length, es, lc]) as ⟨r, hr⟩
  have er : nats r.val = split bits.val out.val.length (number c) := by
    rw [hr, es, z1, z2, moved]
    refine List.ext_getElem (by simp [split]) fun i h1 h2 => ?_
    have := split_lt _ _ _ _ (List.getElem_mem h2)
    simp only [List.getElem_zipWith, nats, List.getElem_map, List.getElem_replicate, if_true]
    rw [show (0#u64 : U64).val = 0 from rfl, zero_add, Nat.mod_eq_of_lt (by omega)]
  have lr : r.val.length = out.val.length := by simpa [split] using congrArg List.length er
  have lt : ∀ x ∈ nats r.val, x < 2 ^ bits.val := er ▸ split_lt _ _ _
  step with range_loop r bound a.over hq.1 (by omega) (fun x hx => (lt x hx).trans_le (by omega)) as ⟨o1, ho1⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨y, hy⟩
  step as ⟨y1, hy1⟩
  step as ⟨i9, e9⟩
  have e9 : i9.val = out.val.length * bits.val := by rw [e9, ← lr]; simp
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨fill, hf⟩
  step as ⟨o2, ho2⟩
  have ey : y1.val = (getElem! c (n - 1)).val := by
    rw [hy1, U8.cast_U64_val_eq, hy, getElem!_pos c _ (by omega)]
    subst hc
    simp only [cut, List.getElem_take, List.getElem_drop, bytes, List.getElem_map, byte]
    congr 2; omega
  have ef : fill.val = 0 ↔ number c < 2 ^ (bits.val * out.val.length) := by
    rw [hf, Nat.shiftRight_eq_div_pow, ey, last_byte (by omega), mul_comm bits.val]
    rw [show 8 * (n - 1) + i12.val = out.val.length * bits.val by omega]
  have z := or_zero (x := o1) (y := fill) ho2
  refine ⟨lr, by omega, lt, fun k => ?_, fun k M lM rM e => ?_⟩
  · obtain ⟨k1, k2⟩ := z.1 k
    refine ⟨(ho1.1 k1).1, fun l hl => by rw [List.mem_singleton.1 hl]; exact ⟨by simp [lr], (ho1.1 k1).2⟩, ?_⟩
    rw [glued, List.flatMap_singleton, pack, nats_length, lr, ← hn, er, ofDigits_split, Nat.mod_eq_of_lt (ef.1 k2), ← lc, le_number]
  · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 lM
    obtain ⟨ll, rl⟩ := rM l List.mem_cons_self
    have rl' : ∀ x ∈ l, x < 2 ^ bits.val := fun x hx => (rl x hx).trans_le hq.2
    rw [glued, List.flatMap_singleton] at e
    have nc : number c = Nat.ofDigits (2 ^ bits.val) l := by rw [← e, number_pack rl']
    refine z.2 ⟨ho1.2 ⟨k, ?_⟩, ef.2 ?_⟩
    · rw [er, nc, ← ll, split_ofDigits rl']; exact rl
    · rw [nc, ← ll]; exact Put.ofDigits_lt rl'

omit W in
theorem narrow_spec (out : Slice U32) (wide : Slice U64) (h : out.val.length = wide.val.length) (hw : ∀ x ∈ nats wide.val, x < 2 ^ 32) :
    key.narrow out wide ⦃ r => nats r.val = nats wide.val ⦄ := by
  unfold key.narrow key.narrow_loop
  refine index_loop _ (fun i (r : Slice U32) => r.val.length = out.val.length ∧ nats (r.val.take i) = nats (wide.val.take i)) _ _ _ _
    (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, h1⟩
    have hi : i.val < out.val.length := by simpa using hi
    simp only [key.narrow_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h0], ?_⟩
    have : y.val = x.val := by
      rw [hy, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (hw _ (List.mem_map_of_mem (hx ▸ List.getElem_mem _)))
    rw [hs, Slice.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl,
      List.take_succ_eq_append_getElem (by omega), nats_append, nats_append, h1, ← hx]
    simp [nats, this]
  · rintro it it' r e ⟨h0, h1⟩
    simp only [key.narrow_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [h0]), List.take_of_length_le (by simp [h])] at h1
omit W in
/-- The body that the loops of polys and f share. -/
def rowBody {N : Usize} (b : Slice U8) (iter : Span) (self : Place) (out : alloc.vec.Vec (Array U32 N)) (wide : Array U64 N) :
    Result (ControlFlow (Span × Place × alloc.vec.Vec (Array U32 N) × Array U64 N) (alloc.vec.Vec (Array U32 N) × Place)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (.done (out, self))
  | some i =>
    let (s, back) ← lift (Array.to_slice_mut wide)
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let (self1, s1) ← Place.values self b s 23#usize i1
    let (a, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U32 N)) out i
    let (s2, back1) ← lift (Array.to_slice_mut a)
    let s3 ← lift (Array.to_slice (back s1))
    let s4 ← key.narrow s2 s3
    ok (.cont (iter1, self1, put (back1 s4), back s1))
omit W in
def rowsOf {N : Usize} (v : List (Array U32 N)) : List (List ℕ) := v.map (nats ·.val)
theorem rows_loop {N : Usize} (b : Slice U8) (a : Place) (n : Usize) (out : alloc.vec.Vec (Array U32 N)) (wide : Array U64 N) {w : ℕ}
    (hN : 1 ≤ N.val ∧ N.val < 2 ^ 32) (hw : w = (N.val * 23 + 7) / 8) (ho : out.val.length = n.val) (h : a.at.val + w * n.val ≤ b.val.length) :
    loop (fun (s : Span × Place × alloc.vec.Vec (Array U32 N) × Array U64 N) => rowBody b s.1 s.2.1 s.2.2.1 s.2.2.2) (⟨0#usize, n⟩, a, out, wide)
      ⦃ r a' => r.val.length = n.val ∧ a'.at.val = a.at.val + w * n.val ∧
        Reads 23 q N.val n.val (cut (bytes b.val) a.at.val (w * n.val)) a.over (rowsOf r.val) a'.over ⦄ := by
  refine index_loop _ (fun i (s : Place × alloc.vec.Vec (Array U32 N) × Array U64 N) => s.2.1.val.length = n.val ∧ s.1.at.val = a.at.val + w * i ∧
    Reads 23 q N.val i (cut (bytes b.val) a.at.val (w * i)) a.over (rowsOf (s.2.1.val.take i)) s.1.over) _ _ _ _ (by simp)
    ⟨ho, rfl, by simpa [cut, rowsOf] using Reads.zero ..⟩ ?_ ?_
  · rintro i it it' ⟨p, v, x⟩ hi e ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [rowBody, e, bind_tc_ok]
    have hm : w * (i.val + 1) ≤ w * n.val := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at hm
    step as ⟨s, back, hs, hb⟩
    have ls : s.val.length = N.val := by rw [hs]; exact x.property
    step as ⟨qq, hq⟩
    have hq : qq.val = q := by rw [hq, U32.cast_U64_val_eq]; simp [mldsa.ring.Q]
    step with values_spec W p b s 23#usize qq (n := w) (by rw [ls, hw]; rfl) (by omega) (by omega) (by simp) (by rw [hq]; decide) (by omega)
      as ⟨p1, s1, g0, g1, g2, g3⟩
    step as ⟨r, put, hr, hput⟩
    step as ⟨s2, back1, hs2, hb1⟩
    step as ⟨s3, hs3⟩
    have e3 : s3.val = s1.val := by rw [hs3, hb, to_slice_val]; exact Array.from_slice_val _ _ (g0.trans ls)
    have l2 : s2.val.length = N.val := by rw [hs2]; exact r.property
    step with narrow_spec s2 s3 (by rw [l2, e3, g0, ls]) (fun y hy => (g2 y (e3 ▸ hy)).trans (by decide)) as ⟨s4, h4⟩
    have l4 : s4.val.length = N.val := by rw [← nats_length, h4, nats_length, e3, g0, ls]
    have ev : nats (back1 s4).val = nats s1.val := by rw [hb1, Array.from_slice_val _ _ l4, h4, e3]
    have tk : (put (back1 s4)).val.take (i.val + 1) = v.val.take i.val ++ [back1 s4] := by
      rw [hput, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl]; simp
    refine ⟨_, rfl, by simp [hput, h0], by dsimp only; rw [g1, h1]; ring, ?_⟩
    dsimp only
    rw [tk, mul_add, mul_one, cut_add, rowsOf, List.map_append, List.map_singleton, ev, ← h1]
    rw [hq, ls] at g3
    exact h2.snoc g3 (by rw [cut_length (by simp; omega), hw])
  · rintro it it' ⟨p, v, x⟩ e ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [rowBody, e, bind_tc_ok]
    rw [List.take_of_length_le h0.le] at h2
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, h2⟩
theorem polys_spec (a : Place) (b : Slice U8) (n : Usize) (h : a.at.val + 736 * n.val ≤ b.val.length) :
    Place.polys a b n ⦃ r a' => r.val.length = n.val ∧ a'.at.val = a.at.val + 736 * n.val ∧
      Reads 23 q 256 n.val (cut (bytes b.val) a.at.val (736 * n.val)) a.over (rowsOf r.val) a'.over ⦄ := by
  unfold Place.polys
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
    exact e) as ⟨v, _, hv⟩
  exact rows_loop W (N := 256#usize) b a n v _ (by simp) rfl hv h
theorem f_spec (a : Place) (b : Slice U8) (n : Usize) (h : a.at.val + 32 * n.val ≤ b.val.length) :
    Place.f a b n ⦃ r a' => r.val.length = n.val ∧ a'.at.val = a.at.val + 32 * n.val ∧
      Reads 23 q 11 n.val (cut (bytes b.val) a.at.val (32 * n.val)) a.over (rowsOf (N := 11#usize) r.val) a'.over ⦄ := by
  unfold Place.f
  step with alloc.vec.from_elem_spec seed_engine.fq.F.Insts.CoreCloneClone seed_engine.fq.F.ZERO n rfl as ⟨v, _, hv⟩
  exact rows_loop W (N := 11#usize) b a n v _ (by simp) rfl hv h
omit W in
def planes (v : List (alloc.vec.Vec U64)) : List (List ℕ) := v.map (nats ·.val)
theorem rings_spec (a : Place) (b : Slice U8) (n len : Usize) {w : ℕ} (hl : 1 ≤ len.val ∧ len.val < 2 ^ 32) (hw : w = (len.val * 17 + 7) / 8)
    (h : a.at.val + w * n.val ≤ b.val.length) : Place.rings a b n len ⦃ r a' => r.val.length = n.val ∧ a'.at.val = a.at.val + w * n.val ∧
      Reads 17 (2 ^ 17) len.val n.val (cut (bytes b.val) a.at.val (w * n.val)) a.over (planes r.val) a'.over ⦄ := by
  unfold Place.rings Place.rings_loop
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 len rfl as ⟨z, _, hz⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU64) z n (by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := z.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]) as ⟨out, eo, ho⟩
  refine index_loop _ (fun i (s : Place × alloc.vec.Vec (alloc.vec.Vec U64)) => s.2.val.length = n.val ∧ (∀ v ∈ s.2.val, v.val.length = len.val) ∧
    s.1.at.val = a.at.val + w * i ∧ Reads 17 (2 ^ 17) len.val i (cut (bytes b.val) a.at.val (w * i)) a.over (planes (s.2.val.take i)) s.1.over)
    _ _ _ _ (by simp) ⟨ho, fun v hv => by rw [eo] at hv; rw [List.eq_of_mem_replicate hv]; exact hz, rfl, by simpa [cut, planes] using Reads.zero ..⟩ ?_ ?_
  · rintro i it it' ⟨p, v⟩ hi e ⟨h0, h3, h1, h2⟩
    dsimp only at h0 h1 h2 h3
    simp only [Place.rings_loop.body, e, bind_tc_ok]
    have hm : w * (i.val + 1) ≤ w * n.val := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at hm
    step as ⟨r, put, hr, hput⟩
    have ls : r.val.length = len.val := h3 _ (hr ▸ List.getElem_mem _)
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨m, hm'⟩
    have hm' : m.val = 2 ^ 17 := by rw [hm']; simp [U64.size, U64.numBits]
    step with values_spec W p b r.slice 17#usize m (n := w) (by rw [hw, ← ls]; rfl) (by show 1 ≤ r.val.length; omega)
      (by show r.val.length < _; omega) (by simp) (by rw [hm']; decide) (by omega) as ⟨p1, s1, g0, g1, g2, g3⟩
    have g0 : s1.val.length = len.val := g0.trans ls
    have tk : (put ⟨s1⟩).val.take (i.val + 1) = v.val.take i.val ++ [⟨s1⟩] := by
      rw [hput, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl]; simp
    refine ⟨_, rfl, by simp [hput, h0], fun u hu => ?_, by dsimp only; rw [g1, h1]; ring, ?_⟩
    · rw [hput, alloc.vec.Vec.set_val_eq] at hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      exacts [h3 u hu, g0]
    · dsimp only
      rw [tk, mul_add, mul_one, cut_add, planes, List.map_append, List.map_singleton, ← h1]
      rw [hm', show r.slice.val.length = len.val from ls] at g3
      exact h2.snoc g3 (by rw [cut_length (by simp; omega), hw])
  · rintro it it' ⟨p, v⟩ e ⟨h0, -, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [Place.rings_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le h0.le] at h2
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, h2⟩
omit W in
theorem k_spec (a : Place) (b : Slice U8) (n : Usize) (h : a.at.val + 32 * n.val ≤ b.val.length) :
    Place.k a b n ⦃ r a' => r.val.length = n.val ∧ a'.at.val = a.at.val + 32 * n.val ∧ a'.over = a.over ∧
      bytesK r.val = cut (bytes b.val) a.at.val (32 * n.val) ⦄ := by
  unfold Place.k Place.k_loop
  have := b.property
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO n rfl as ⟨v, _, hv⟩
  apply WP.spec_bind (Pₘ := fun r : Place × alloc.vec.Vec seed_engine.k.K => r.1 = a ∧ r.2.val.length = n.val ∧
    bytesK r.2.val = cut (bytes b.val) a.at.val (32 * n.val))
  · refine index_loop _ (fun i (v : alloc.vec.Vec seed_engine.k.K) => v.val.length = n.val ∧
      bytesK (v.val.take i) = cut (bytes b.val) a.at.val (32 * i)) _ _ _ _ (by simp) ⟨hv, by simp [bytesK, elsK, cut]⟩ ?_ ?_
    · rintro i it it' v hi e ⟨h0, h1⟩
      simp only [Place.k_loop.body, e, bind_tc_ok]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨s, hs, ls⟩
      have es : bytes s.val = cut (bytes b.val) (a.at.val + 32 * i.val) 32 := by
        rw [hs, List.slice, bytes_take, bytes_drop, show i5.val - i2.val = 32 by omega, show i2.val = a.at.val + 32 * i.val by omega]; rfl
      have l32 : (bytes s.val).length = 32 := by rw [es, cut_length (by simp; omega)]
      step with decodeK_spec s (by simpa using l32.ge) as ⟨k, hk⟩
      step as ⟨old, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h0], ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, mul_add, mul_one,
        cut_add, ← h1, ← es, ← kBytes_kOf l32, ← List.take_of_length_le l32.le, ← hk]
      simp [bytesK, elsK]
    · rintro it it' v e ⟨h0, h1⟩
      simp only [Place.k_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le h0.le] at h1
      exact (spec_ok _).2 ⟨_, rfl, rfl, h0, h1⟩
  · rintro ⟨_, r⟩ ⟨rfl, h0, h1⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    exact ⟨h0, by omega, h1⟩
end Packed

end Refine.Serac.Proof
