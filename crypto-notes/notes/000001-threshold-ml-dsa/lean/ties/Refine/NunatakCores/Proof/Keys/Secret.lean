import Refine.NunatakCores.Proof.Keys.Base
/-! # The readers of secret residues and elements -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

namespace Secret
open Keys Take
/-- The n bytes from place a on. -/
def cut (b : Bytes) (a n : ℕ) : Bytes := (b.drop a).take n
theorem cut_length {b : Bytes} {a n : ℕ} (h : a + n ≤ b.length) : (cut b a n).length = n := by simp [cut]; omega
theorem cut_add (b : Bytes) (a m n : ℕ) : cut b a (m + n) = cut b a m ++ cut b (a + m) n := by
  rw [cut, List.take_add, List.drop_drop]; rfl
theorem number_cut (b : Bytes) (a n : ℕ) : number (cut b a n) = number b / 2 ^ (8 * a) % 2 ^ (8 * n) := by
  rw [cut, number_take, number_drop, pow_mul, pow_mul]; norm_num
theorem le_number (c : Bytes) : le c.length (number c) = c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    have := x.isLt
    rw [List.length_cons, le_succ, number_cons, show (x.val + 256 * number c) / 256 = number c by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem split_succ (w n x : ℕ) : split w (n + 1) x = x % 2 ^ w :: split w n (x / 2 ^ w) := by
  simp only [split, List.range_succ_eq_map, List.map_cons, List.map_map, mul_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring
theorem ofDigits_split (w n x : ℕ) : Nat.ofDigits (2 ^ w) (split w n x) = x % 2 ^ (w * n) := by
  induction n generalizing x with
  | zero => simp [split, Nat.mod_one]
  | succ n ih => rw [split_succ, Nat.ofDigits_cons, ih, show w * (n + 1) = w + w * n by ring, pow_add, Nat.mod_mul]
theorem split_ofDigits {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : split w l.length (Nat.ofDigits (2 ^ w) l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    rw [List.length_cons, split_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem number_pack {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : number (pack w l) = Nat.ofDigits (2 ^ w) l := by
  rw [pack, number_le, Nat.mod_eq_of_lt]
  refine (Put.ofDigits_lt h).trans_le ?_
  rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm w]; omega)
theorem small {l : List U32} (h : Red l) : ∀ x ∈ nats l, x < 2 ^ 23 := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact (h y hy).trans (by norm_num)
theorem pack_inj {a b : List U32} (ha : Red a) (hb : Red b) (hl : a.length = b.length) (e : pack 23 (nats a) = pack 23 (nats b)) : a = b := by
  have := congrArg (fun c => split 23 a.length (number c)) e
  simp only [number_pack (small ha), number_pack (small hb)] at this
  rw [← nats_length a, split_ofDigits (small ha), nats_length, hl, ← nats_length b, split_ofDigits (small hb)] at this
  exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) this
theorem or_zero {x y z : U32} (h : z = x ||| y) : z.val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [h, UScalar.val_or, Nat.or_eq_zero_iff]

variable (W : Words64)
include W
theorem residues_loop (b : Slice U8) (a : Usize) (out : Slice U32) (o : U32) (h : a.val + (out.val.length * 23 + 7) / 8 ≤ b.val.length) :
    key.secret_residues_loop0 ⟨0#usize, out.len⟩ b out o 0#u64 0#usize a ⦃ r o' held =>
      let x := number (bytes b.val) / 2 ^ (8 * a.val)
      nats r.val = split 23 out.val.length x ∧ (o'.val = 0 ↔ o.val = 0 ∧ Red r.val) ∧
      held.val = x / 2 ^ (23 * out.val.length) % 2 ^ (8 * ((out.val.length * 23 + 7) / 8) - 23 * out.val.length) ⦄ := by
  unfold key.secret_residues_loop0
  refine index_loop _ (fun i (s : Slice U32 × U32 × U64 × Usize × Usize) => s.1.val.length = out.val.length ∧
    nats (s.1.val.take i) = split 23 i (number (bytes b.val) / 2 ^ (8 * a.val)) ∧ (s.2.1.val = 0 ↔ o.val = 0 ∧ Red (s.1.val.take i)) ∧
    s.2.2.2.1.val < 8 ∧ 8 * s.2.2.2.2.val = 8 * a.val + 23 * i + s.2.2.2.1.val ∧
    s.2.2.1.val = number (bytes b.val) / 2 ^ (8 * a.val + 23 * i) % 2 ^ s.2.2.2.1.val) _ _ _ _ (by simp)
    (by simp [split, nats, Nat.mod_one, Red]) ?_ ?_
  · rintro i it it' ⟨v, p, x, u, c⟩ hi e ⟨h0, h1, h5, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4 h5
    have hi : i.val < out.val.length := by simpa using hi
    simp only [key.secret_residues_loop0.body, e, bind_tc_ok]
    have fill : key.secret_residues_loop0_loop0 b x u c ⦃ held' hv' a' => 23 ≤ hv'.val ∧ hv'.val < 23 + 8 ∧
        8 * a'.val = 8 * a.val + 23 * i.val + hv'.val ∧ held'.val = number (bytes b.val) / 2 ^ (8 * a.val + 23 * i.val) % 2 ^ hv'.val ⦄ :=
      fill_spec W b 23#usize x u c (8 * a.val + 23 * i.val) (by simp) h2 h3 (by simp; omega) h4
    step with fill as ⟨x1, u1, c1, f1, f2, f3, f4⟩
    step as ⟨y0, hy0⟩
    step as ⟨t, ht⟩
    have ht : t.val = 2 ^ 23 := by rw [ht]; simp [U32.size, U32.numBits]
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    have hq : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]
    step as ⟨qq, hqq⟩
    step as ⟨y', hy'⟩
    step as ⟨d, hd⟩
    step as ⟨top, htop⟩
    step as ⟨p1, hp1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    obtain ⟨k, hk⟩ : ∃ k, u1.val = 23 + k := ⟨u1.val - 23, by omega⟩
    have ey : y.val = number (bytes b.val) / 2 ^ (8 * a.val + 23 * i.val) % 2 ^ 23 := by
      rw [hy, Scalar.and_low (k := 23) (by omega), hy0, UScalar.cast_val_eq, f4, hk,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 23 ≤ UScalarTy.U32.numBits)), pow_add _ 23, Nat.mod_mul_right_mod]
    have e1 : y' = y := by rw [hy']; simp [hv1]
    have ly : y.val < 2 ^ 23 := by rw [ey]; exact Nat.mod_lt _ (by positivity)
    have et : top.val = 0 ↔ y.val < q := by
      have := Scalar.top_of_sub (x := qq) (y := y) (k := 31) rfl (by rw [hqq, hq]; norm_num) (by omega)
      rw [htop, hd, e1]
      erw [this]
      rw [hqq, hq]
      clear * -
      split_ifs <;> simp only [q, false_iff, true_iff] at * <;> omega
    have tk : v1.val.take (i.val + 1) = v.val.take i.val ++ [y] := by
      rw [hv1, Slice.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl]; simp
    refine ⟨_, rfl, by simp [hv1, h0], ?_, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
    · dsimp only
      rw [tk, nats_append, h1, split, split, List.range_succ, List.map_append]
      simp [nats, ey, Nat.div_div_eq_div_mul, ← pow_add]
    · dsimp only
      rw [tk, or_zero (x := p) (y := top) (UScalar.eq_of_val_eq hp1), h5, et, Red, Red, List.forall_mem_append]
      simp [and_assoc]
    · dsimp only
      rw [hx2, f4, hk, Nat.shiftRight_eq_div_pow, pow_add _ 23, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
        show u2.val = k by omega]
      congr 3
  · rintro it it' ⟨v, p, x, u, c⟩ e ⟨h0, h1, h5, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4 h5
    simp only [key.secret_residues_loop0.body, e, bind_tc_ok]
    have hn : out.len.val = out.val.length := by simp
    rw [hn] at h1 h3 h4 h5
    rw [List.take_of_length_le h0.le] at h1 h5
    refine (spec_ok _).2 ⟨_, rfl, h1, h5, ?_⟩
    show x.val = _
    rw [h4, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; omega
/-- over stays zero exactly if the bytes are the packed form of residues, and these are then the result. -/
theorem residues_spec (b : Slice U8) (a : Usize) (out : Slice U32) (o : U32) {n : ℕ} (hn : n = (out.val.length * 23 + 7) / 8)
    (h : a.val + n ≤ b.val.length) : key.secret_residues b a out o ⦃ r o' => r.val.length = out.val.length ∧
      (o'.val = 0 → o.val = 0 ∧ Red r.val ∧ pack 23 (nats r.val) = cut (bytes b.val) a.val n) ∧
      (o.val = 0 → ∀ l : List U32, l.length = out.val.length → Red l → pack 23 (nats l) = cut (bytes b.val) a.val n → o'.val = 0) ⦄ := by
  unfold key.secret_residues
  step with residues_loop W b a out o (hn ▸ h) as ⟨r, p, x, h1, h2, h3⟩
  step as ⟨y, hy⟩
  step as ⟨p1, hp1⟩
  rw [← hn] at h3
  generalize hX : number (bytes b.val) / 2 ^ (8 * a.val) = X at h1 h3
  have nc : number (cut (bytes b.val) a.val n) = X % 2 ^ (8 * n) := by rw [number_cut, hX]
  obtain ⟨k, hk⟩ : ∃ k, 8 * n = 23 * out.val.length + k := ⟨8 * n - 23 * out.val.length, by omega⟩
  rw [show 8 * n - 23 * out.val.length = k by omega] at h3
  have ey : y.val = x.val := by
    have : x.val < 2 ^ 8 := by
      rw [h3]; exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hy, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (this.trans (by decide))
  have hl : r.val.length = out.val.length := by simpa [split] using congrArg List.length h1
  have z := or_zero (x := p) (y := y) (UScalar.eq_of_val_eq hp1)
  rw [hk, pow_add, Nat.mod_mul, ← h3] at nc
  refine ⟨hl, fun c => ?_, fun c l ll lr e => ?_⟩
  · obtain ⟨c1, c2⟩ := z.1 c
    refine ⟨(h2.1 c1).1, (h2.1 c1).2, ?_⟩
    rw [← ey, c2, mul_zero, add_zero] at nc
    rw [pack, nats_length, hl, ← hn, h1, ofDigits_split, ← nc]
    conv_lhs => rw [← cut_length (b := bytes b.val) (a := a.val) (n := n) (by simpa using h)]
    rw [cut_length (by simpa using h)]
    have := le_number (cut (bytes b.val) a.val n)
    rwa [cut_length (by simpa using h)] at this
  · have lt := Put.ofDigits_lt (small lr)
    rw [← number_pack (small lr), e, nc, nats_length, ll] at lt
    have x0 : x.val = 0 := by
      by_contra c
      have := Nat.mul_le_mul_left (2 ^ (23 * out.val.length)) (Nat.one_le_iff_ne_zero.2 c)
      omega
    rw [x0, mul_zero, add_zero, ← e, number_pack (small lr), ← ofDigits_split, ← h1] at nc
    have s1 := split_ofDigits (small lr)
    have s2 : split 23 (nats r.val).length (Nat.ofDigits (2 ^ 23) (nats r.val)) = nats r.val := split_ofDigits fun x hx => by
      rw [h1] at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact Nat.mod_lt _ (by positivity)
    rw [nats_length, ll, nc] at s1
    rw [nats_length, hl, s1] at s2
    have : l = r.val := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) s2
    exact z.2 ⟨h2.2 ⟨c, this ▸ lr⟩, ey.trans x0⟩

/-! ## Rows of residues -/
omit W in
/-- Rows of residues, each packed on its own. -/
def flat {N : Usize} (v : List (Array U32 N)) : Bytes := v.flatMap fun a => pack 23 (nats a.val)
omit W in
def Reds {N : Usize} (v : List (Array U32 N)) : Prop := ∀ a ∈ v, Red a.val
omit W in
theorem flat_length {N : Usize} (v : List (Array U32 N)) : (flat v).length = (N.val * 23 + 7) / 8 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have : a.val.length = N.val := a.property
    rw [flat, List.flatMap_cons, List.length_append, ← flat, ih, pack_length, nats_length, this, List.length_cons]; ring
omit W in
theorem flat_inj {N : Usize} {a b : List (Array U32 N)} (ha : Reds a) (hb : Reds b) (hl : a.length = b.length) (e : flat a = flat b) :
    a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x a ih =>
    cases b with
    | nil => cases hl
    | cons y b =>
      have hx : x.val.length = N.val := x.property
      have hy : y.val.length = N.val := y.property
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [pack_length, pack_length, nats_length, nats_length, hx, hy])
      rw [ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) (by simpa using hl) e2,
        Aeneas.Std.Array.ext x y (pack_inj (ha x List.mem_cons_self) (hb y List.mem_cons_self) (hx.trans hy.symm) e1)]
omit W in
/-- The body that the loops of secret_polys and secret_f share, for rows of w bytes. -/
def rowBody {N : Usize} (w : Usize) (b : Slice U8) (a : Usize) (iter : Span) (o : U32) (out : alloc.vec.Vec (Array U32 N)) :
    Result (ControlFlow (Span × U32 × alloc.vec.Vec (Array U32 N)) (alloc.vec.Vec (Array U32 N) × U32)) := do
  let (x, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match x with
  | none => ok (.done (out, o))
  | some i =>
    let i1 ← w * i
    let i2 ← a + i1
    let (r, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U32 N)) out i
    let (s, back') ← lift (Array.to_slice_mut r)
    let (s1, o1) ← key.secret_residues b i2 s o
    ok (.cont (iter1, o1, back (back' s1)))
omit W in
/-- What a reader of rows gives. -/
def Read {N : Usize} (c : Bytes) (n : ℕ) (o : U32) (r : List (Array U32 N)) (o' : U32) : Prop :=
  (o'.val = 0 → o.val = 0 ∧ Reds r ∧ flat r = c) ∧ (o.val = 0 → ∀ v : List (Array U32 N), v.length = n → Reds v → flat v = c → o'.val = 0)
theorem rows_loop {N : Usize} (w : Usize) (b : Slice U8) (a n : Usize) (o : U32) (out : alloc.vec.Vec (Array U32 N))
    (hw : w.val = (N.val * 23 + 7) / 8) (ho : out.val.length = n.val) (h : a.val + w.val * n.val ≤ b.val.length) :
    loop (fun (s : Span × U32 × alloc.vec.Vec (Array U32 N)) => rowBody w b a s.1 s.2.1 s.2.2) (⟨0#usize, n⟩, o, out)
      ⦃ r o' => r.val.length = n.val ∧ Read (cut (bytes b.val) a.val (w.val * n.val)) n.val o r.val o' ⦄ := by
  refine index_loop _ (fun i (s : U32 × alloc.vec.Vec (Array U32 N)) => s.2.val.length = n.val ∧
    Read (cut (bytes b.val) a.val (w.val * i)) i o (s.2.val.take i) s.1) _ _ _ _ (by simp)
    ⟨ho, fun c => ⟨c, by simp [Reds], by simp [flat, cut]⟩, fun c _ _ _ _ => c⟩ ?_ ?_
  · rintro i it it' ⟨p, v⟩ hi e ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [rowBody, e, bind_tc_ok]
    have := b.property
    have hm : w.val * (i.val + 1) ≤ w.val * n.val := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at hm
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨r, back, hr, hb⟩
    step as ⟨s, back', hs, hb'⟩
    have ls : s.val.length = N.val := by rw [hs]; exact r.property
    step with residues_spec W b i2 s p (n := w.val) (by rw [ls, hw]) (by omega) as ⟨s1, p1, g0, g1, g2⟩
    have ev : (back' s1).val = s1.val := by rw [hb']; exact Array.from_slice_val _ _ (g0.trans ls)
    have tk : (back (back' s1)).val.take (i.val + 1) = v.val.take i.val ++ [back' s1] := by
      rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl]; simp
    have ct : cut (bytes b.val) a.val (w.val * (i.val + 1)) = cut (bytes b.val) a.val (w.val * i.val) ++ cut (bytes b.val) i2.val w.val := by
      rw [mul_add, mul_one, cut_add, hi2, hi1]
    refine ⟨_, rfl, by simp [hb, h0], fun c => ?_, fun c u lu ru eu => ?_⟩
    · obtain ⟨c1, c2, c3⟩ := g1 c
      obtain ⟨d1, d2, d3⟩ := h1 c1
      dsimp only
      rw [tk, ct, ← d3, ← c3, ← ev]
      refine ⟨d1, fun x hx => ?_, by simp [flat]⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact d2 x hx
      · rw [List.mem_singleton.1 hx, ev]; exact c2
    · obtain ⟨u, x, rfl⟩ : ∃ u' x, u = u' ++ [x] := ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; cases lu)).symm⟩
      have lu : u.length = i.val := by simpa using lu
      rw [ct, flat, List.flatMap_append, ← flat] at eu
      obtain ⟨e1, e2⟩ := List.append_inj eu (by rw [flat_length, cut_length (by simp; omega), lu, hw])
      exact g2 (h2 c u lu (fun z hz => ru z (List.mem_append_left _ hz)) e1) x.val (x.property.trans ls.symm) (ru x (by simp))
        (by simpa using e2)
  · rintro it it' ⟨p, v⟩ e ⟨h0, h1⟩
    dsimp only at h0 h1
    simp only [rowBody, e, bind_tc_ok]
    rw [List.take_of_length_le h0.le] at h1
    exact (spec_ok _).2 ⟨_, rfl, h0, h1⟩
theorem secret_polys_spec (b : Slice U8) (a n : Usize) (o : U32) (h : a.val + 736 * n.val ≤ b.val.length) :
    key.secret_polys b a n o ⦃ r o' => r.val.length = n.val ∧ Read (cut (bytes b.val) a.val (736 * n.val)) n.val o r.val o' ⦄ := by
  unfold key.secret_polys
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
    exact e) as ⟨v, _, hv⟩
  have := rows_loop W key.POLY b a n o v (by rw [poly_val]; rfl) hv (by rwa [poly_val])
  rw [poly_val] at this
  exact this
theorem secret_f_spec (b : Slice U8) (a n : Usize) (o : U32) (h : a.val + 32 * n.val ≤ b.val.length) :
    key.secret_f b a n o ⦃ r o' => r.val.length = n.val ∧ Read (N := 11#usize) (cut (bytes b.val) a.val (32 * n.val)) n.val o r.val o' ⦄ := by
  unfold key.secret_f
  step with alloc.vec.from_elem_spec seed_engine.fq.F.Insts.CoreCloneClone seed_engine.fq.F.ZERO n rfl as ⟨v, _, hv⟩
  exact rows_loop W (N := 11#usize) 32#usize b a n o v rfl hv h

/-! ## Elements of K -/
omit W in
theorem kBytes_kOf {c : Bytes} (h : c.length = 32) : kBytes (kOf c) = c := by
  have := number_lt c
  rw [kOf, Rings.kBytes_digits (by rw [h] at this; exact this.trans_eq (by norm_num)), ← h, le_number]
omit W in
theorem bytesK_inj {a b : List seed_engine.k.K} (e : bytesK a = bytesK b) : a = b := by
  have hl : a.length = b.length := by have := congrArg List.length e; rw [bytesK_length, bytesK_length] at this; omega
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x a ih =>
    cases b with
    | nil => cases hl
    | cons y b =>
      obtain ⟨e1, e2⟩ := List.append_inj (show kBytes (elK x) ++ bytesK a = kBytes (elK y) ++ bytesK b from e) (by simp [kBytes])
      rw [ih e2 (by simpa using hl)]
      congr 1
      have := congrArg number e1
      rw [kBytes_elK, kBytes_elK, number_le, number_le, Nat.mod_eq_of_lt ((wide_four x).trans_eq (by norm_num)),
        Nat.mod_eq_of_lt ((wide_four y).trans_eq (by norm_num))] at this
      exact Aeneas.Std.Array.ext _ _ (wide_inj (x.property.trans y.property.symm) this)
omit W in
theorem secret_k_spec (b : Slice U8) (a n : Usize) (h : a.val + 32 * n.val ≤ b.val.length) :
    key.secret_k b a n ⦃ r => r.val.length = n.val ∧ bytesK r.val = cut (bytes b.val) a.val (32 * n.val) ⦄ := by
  unfold key.secret_k key.secret_k_loop
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO n rfl as ⟨v, _, hv⟩
  refine index_loop _ (fun i (v : alloc.vec.Vec seed_engine.k.K) => v.val.length = n.val ∧
    bytesK (v.val.take i) = cut (bytes b.val) a.val (32 * i)) _ _ _ _ (by simp) ⟨hv, by simp [bytesK, elsK, cut]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h0, h1⟩
    simp only [key.secret_k_loop.body, e, bind_tc_ok]
    have := b.property
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨s, hs, ls⟩
    have es : bytes s.val = cut (bytes b.val) (a.val + 32 * i.val) 32 := by
      rw [hs, List.slice, bytes_take, bytes_drop, show i5.val - i2.val = 32 by omega, show i2.val = a.val + 32 * i.val by omega]; rfl
    have l32 : (bytes s.val).length = 32 := by rw [es, cut_length (by simp; omega)]
    step with decodeK_spec s (by simpa using l32.ge) as ⟨k, hk⟩
    step as ⟨old, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h0], ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, mul_add, mul_one,
      cut_add, ← h1, ← es, ← kBytes_kOf l32, ← List.take_of_length_le l32.le, ← hk]
    simp [bytesK, elsK]
  · rintro it it' v e ⟨h0, h1⟩
    simp only [key.secret_k_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le h0.le] at h1
    exact (spec_ok _).2 ⟨_, rfl, h0, h1⟩
end Secret

end Refine.NunatakCores.Proof
