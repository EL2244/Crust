import Refine.Graupel.Proof.Wire
import Refine.Graupel.Proof.Calls
import Refine.Mldsa.Proof.Ntt
import Common.Tools.Encoding
import Fips204.Proof.Model
/-! # The parts of ML-DSA-65 that the protocol takes from common/mldsa -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)

section
variable {α : Type} [Inhabited α]
theorem get_set_eq (l : List α) (i : ℕ) (x : α) (h : i < l.length) : (l.set i x)[i]! = x := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
theorem get_set_ne (l : List α) {i j : ℕ} (x : α) (h : j ≠ i) : (l.set i x)[j]! = l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h.symm]
theorem get_push_lt (l : List α) {k : ℕ} (x : α) (h : k < l.length) : (l ++ [x])[k]! = l[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem get_push_eq (l : List α) {k : ℕ} (x : α) (h : k = l.length) : (l ++ [x])[k]! = x := by
  subst h; simp
theorem get_bang (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
end
theorem index_full {T : Type} {N : Usize} (a : Std.Array T N) : core.array.Array.index
    (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = .ok a.to_slice := rfl
theorem index_mut_full {T : Type} {N : Usize} (a : Std.Array T N) : core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () ⦃ r =>
      r.1 = a.to_slice ∧ ∀ s, r.2 s = a.from_slice s ⦄ := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]

@[step] theorem h_first_spec (N : Usize) (input : Slice U8) (h : N.val ≤ 256) :
    @fips.h_first C.X N input ⦃ r => bytes r.val = take N.val (C.O (.H (bytes input.val))) ⦄ := by
  unfold fips.h_first
  have := hash_h_spec C input
  step*
  rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simp_all), s1_post]
  simp only [List.slice, List.drop_zero, Nat.sub_zero, to_slice_val, bytes_take, a_post, take]

theorem encode_take (k : PK) : (k.encode).take 32 = List.ofFn k.rho := by
  simp [PK.encode_form]

theorem decode_holds (x : Str 1952#usize) (h : bytes x.val = C.p.table.pk.encode) :
    @fips.PublicKey.decode C.X x ⦃ k => C.HoldsKey k ⦄ := by
  unfold fips.PublicKey.decode
  step*
  have hρ : Rust.fixed 32 (to_slice_mut_back s2).val = C.p.table.ρ := by
    rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simp_all), s1_post]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, to_slice_val, Rust.fixed, bytes_take, h, encode_take]
    exact fix_ofFn _
  refine ⟨h, ?_, ?_⟩
  · rw [hρ] at m_post; rw [C.matrix]; exact m_post
  · rw [a_post, s3_post, to_slice_val, h]

theorem mu_holds (k : fips.PublicKey) (x : Slice U8) (hk : C.HoldsKey k) (h : x.length + 64 ≤ Usize.max) :
    @fips.PublicKey.mu C.X k x ⦃ μ =>
      bytes μ.val = take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ bytes x.val))) ⦄ := by
  unfold fips.PublicKey.mu
  step*
  rw [μ_post, Rust.deref_val, input1_post, input_post, s_post, to_slice_val, bytes_append, hk.2.2]

@[step] theorem LEN_K_spec : fips.LEN_K ⦃ r => r.val = 1536 ⦄ := by unfold fips.LEN_K; step*
@[step] theorem LEN_L_spec : fips.LEN_L ⦃ r => r.val = 1280 ⦄ := by unfold fips.LEN_L; step*

theorem ints_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) (i : ℕ) (hi : i < n)
    (hl : i < l.length) : l[i].val = x ⟨i, hi⟩ := by
  have := congrArg (·[i]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn] at this
  rw [List.getElem?_eq_getElem hl] at this
  simpa [hi] using this
theorem ints_of_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {x : Fin n → ℤ} (hl : l.length = n)
    (h : ∀ i (hi : i < n), l[i]!.val = x ⟨i, hi⟩) : IntsAre l x := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  simp only [ints, List.getElem_map, List.getElem_ofFn]
  rw [← h i hi, getElem!_pos l i (by omega)]

/-- The byte of the pair k. -/
def pairByte (v : Vec 6 (ZMod 16)) (k : ℕ) : Fin 256 :=
  Fin.ofNat 256 ((v (Fin.ofNat _ (2 * k))).val + 16 * (v (Fin.ofNat _ (2 * k + 1))).val)

theorem sum_pairs (w : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), w i * 2 ^ (4 * i) = ∑ k ∈ range n, (w (2 * k) + 16 * w (2 * k + 1)) * 256 ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    ring
theorem digit_sum256 (d : ℕ → ℕ) (hd : ∀ k, d k < 256) (n j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, d k * 256 ^ k) / 256 ^ j % 256 = d j := by
  induction j generalizing d n with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ']
    have : ∑ k ∈ range n, d (k + 1) * 256 ^ (k + 1) = 256 * ∑ k ∈ range n, d (k + 1) * 256 ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have := hd 0
    simp only [pow_zero, Nat.div_one, mul_one]; omega
  | succ j ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ']
    have e : ∑ k ∈ range n, d (k + 1) * 256 ^ (k + 1) = 256 * ∑ k ∈ range n, d (k + 1) * 256 ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have := hd 0
    rw [e, pow_succ', ← Nat.div_div_eq_div_mul, show (256 * ∑ k ∈ range n, d (k + 1) * 256 ^ k + d 0 * 256 ^ 0) / 256 =
      ∑ k ∈ range n, d (k + 1) * 256 ^ k by simp only [pow_zero, mul_one]; omega]
    exact ih (fun k => d (k + 1)) (fun k => hd _) n (by omega)

/-- w1Encode packs two values of four bits into each byte, the first in the low bits. -/
theorem w1Encode_pairs (v : Vec 6 (ZMod 16)) : w1Encode v = (List.range 768).map (pairByte v) := by
  refine List.ext_getElem (by rw [length_w1Encode, List.length_map, List.length_range]) fun j h1 h2 => Fin.ext ?_
  have hj : j < 768 := by simpa using h2
  set w : ℕ → ℕ := fun i => (v (Fin.ofNat _ i)).val with hw
  have hlt : ∀ i, w i < 16 := fun i => ZMod.val_lt _
  have e : ∑ i : Fin (6 * 256), (v i).val * 2 ^ (4 * i.val) = ∑ i ∈ range (2 * 768), w i * 2 ^ (4 * i) := by
    refine Eq.trans ?_ (sum_range (n := 6 * 256) fun i => w i * 2 ^ (4 * i)).symm
    exact sum_congr rfl fun i _ => by simp only [hw, Fin.ofNat_val_eq_self]
  simp only [w1Encode_form, bitPack, List.getElem_ofFn, List.getElem_map, List.getElem_range, pairByte, Fin.val_ofNat]
  rw [e, sum_pairs, digit_sum256 _ (fun k => by have := hlt (2 * k); have := hlt (2 * k + 1); omega) _ _ hj]
  have := hlt (2 * j); have := hlt (2 * j + 1)
  exact (Nat.mod_eq_of_lt (show w (2 * j) + 16 * w (2 * j + 1) < 256 by omega)).symm

theorem foldl_append_map {α : Type} (f : ℕ → α) (l : List α) (s n : ℕ) :
    (List.range' s n).foldl (fun acc k => acc ++ [f k]) l = l ++ (List.range' s n).map f := by
  induction n generalizing s l with
  | zero => simp
  | succ n ih => rw [List.range'_succ, List.foldl_cons, ih, List.map_cons, List.append_assoc, List.singleton_append]

theorem commitment_loop (w1 : Slice I64) (v : Vec 6 (ZMod 16)) (hw : IntsAre w1.val fun i => ((v i).val : ℤ))
    (input : alloc.vec.Vec U8) (hl : input.length ≤ 64) (e : Usize) (he : e.val = 768) :
    fips.commitment_hash_loop ⟨0#usize, e⟩ w1 input ⦃ r =>
      bytes r.val = bytes input.val ++ (List.range 768).map (pairByte v) ⦄ := by
  unfold fips.commitment_hash_loop
  refine spec_mono (fold_loop _ (fun x : alloc.vec.Vec U8 => bytes x.val) (fun acc k => acc ++ [pairByte v k])
    (fun k x => x.length = input.length + k) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro k it it' x hk1 hk2 en hx
    unfold fips.commitment_hash_loop.body
    simp only [en, bind_tc_ok]
    have hk : k.val < 768 := by omega
    have hlen : w1.val.length = 1536 := hw.length
    obtain ⟨a, ha, ha'⟩ : ∃ a : ℕ, a < 16 ∧ (v (Fin.ofNat _ (2 * k.val))).val = a := ⟨_, ZMod.val_lt _, rfl⟩
    obtain ⟨b, hb, hb'⟩ : ∃ a : ℕ, a < 16 ∧ (v (Fin.ofNat _ (2 * k.val + 1))).val = a := ⟨_, ZMod.val_lt _, rfl⟩
    have g : ∀ j (h : j < w1.val.length), w1.val[j].val = (v (Fin.ofNat _ j)).val := fun j h => by
      rw [ints_get hw j (by omega) h]; congr 3; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have hp : pairByte v k.val = Fin.ofNat 256 (a + 16 * b) := by rw [pairByte, ha', hb']
    clear hw
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e1 : i1.val = a := by rw [hi1, g, hi, ha']
    have e4 : i4.val = b := by rw [hi4, g, hi3, hi2, hb']
    clear g ha' hb' hi1 hi4
    step*
    refine ⟨_, rfl, ?_, by scalar_tac⟩
    rw [input1_post, bytes_append, hp]
    congr 1
    refine congrArg (fun b => [b]) (Fin.ext ?_)
    simp only [byte_val, Fin.val_ofNat]
    scalar_tac
  · rintro it it' x en
    unfold fips.commitment_hash_loop.body
    simp only [en, bind_tc_ok]
    step*
  · rintro r ⟨h1, h2⟩
    rw [h1, foldl_append_map, he, List.range_eq_range']
    rfl

@[step] theorem commitment_hash_spec (μ : Str 64#usize) (w1 : Slice I64) (v : Vec 6 (ZMod 16))
    (hw : IntsAre w1.val fun i => ((v i).val : ℤ)) :
    @fips.commitment_hash C.X μ w1 ⦃ c => bytes c.val = take 48 (C.O (.H (bytes μ.val ++ w1Encode v))) ⦄ := by
  unfold fips.commitment_hash
  step*
  have := commitment_loop w1 v hw input (by simp_all) i1 (by scalar_tac)
  step*
  rw [c_post, Rust.deref_val, input1_post, input_post, s_post, to_slice_val, w1Encode_pairs]

/-- One step of SampleInBall on the byte j. -/
def ballStep (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (Function.update (Function.update s.1 s.2 (s.1 j)) j
    (if (o (.ofNat _ ((s.2 - 207) / 8))).val.testBit ((s.2 - 207) % 8) then -1 else 1), s.2 + 1) else s
theorem sampleInBall_eq (o : Out) (k : Fin 256) : sampleInBall o k =
    ((List.range' 8 248).foldl (fun s n => ballStep o s (o (.ofNat _ n))) (fun _ => 0, 207)).1 k := by
  have e : (List.ofFn o).drop 8 = (List.range' 8 248).map fun n => o (.ofNat _ n) := by
    refine List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range']) fun i h1 h2 => ?_
    rw [List.length_drop, List.length_ofFn] at h1
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range']
    exact congrArg o (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  rw [sampleInBall, e, List.foldl_map]
  exact congrArg (fun F => (List.foldl F ((fun _ => 0, 207) : (ℕ → ℤ) × ℕ) (List.range' 8 248)).1 k.val)
    (funext fun ⟨c, i⟩ => funext fun n => rfl)

theorem challenge_loop (b : Str 256#usize) (o : Out) (hb : Are b.val o) :
    fips.challenge_loop ⟨8#usize, 256#usize⟩ b (Array.repeat 256#usize 0#i64) 207#usize ⦃ c => IntsAre c.val (sampleInBall o) ⦄ := by
  have g : ∀ j (h : j < b.val.length), b.val[j].val = (o (.ofNat _ j)).val := fun j h => by
    have h' : j < 256 := by simpa using h
    have := congrArg (·[j]?) hb
    simp only [bytes, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem h, h', dif_pos, Option.map_some,
      Option.some.injEq] at this
    rw [← byte_val, this]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt h').symm
  unfold fips.challenge_loop
  refine index_loop _ (fun n (s : Std.Array I64 256#usize × Usize) => 8 ≤ n ∧ 207 ≤ s.2.val ∧
    let m := (List.range' 8 (n - 8)).foldl (fun s n => ballStep o s (o (.ofNat _ n))) (fun _ => 0, 207)
    s.2.val = m.2 ∧ ∀ k < 256, s.1.val[k]!.val = m.1 k) _ _ _ _ (by decide) ?_ ?_ ?_
  · refine ⟨le_rfl, le_rfl, rfl, fun k hk => ?_⟩
    show (Array.repeat 256#usize 0#i64).val[k]!.val = 0
    simp_lists [Array.repeat_val]; rfl
  · rintro n it it' ⟨c, i⟩ hn en ⟨h8, h207, hi, hc⟩
    simp only [fips.challenge_loop.body, en, bind_tc_ok]
    have hn : n.val < 256 := hn
    rw [show n.val + 1 - 8 = n.val - 8 + 1 by omega, List.range'_concat, List.foldl_concat,
      show 8 + 1 * (n.val - 8) = n.val by omega]
    generalize (List.range' 8 (n.val - 8)).foldl (fun s n => ballStep o s (o (.ofNat _ n))) (fun _ => 0, 207) = m at hi hc
    obtain ⟨f, t⟩ := m
    simp only at hi hc h207
    subst hi
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    have ej : j.val = (o (.ofNat _ n.val)).val := by rw [← g _ (by scalar_tac), ← hy]; scalar_tac
    have hj256 : j.val < 256 := ej ▸ (o _).isLt
    simp only [ballStep, ← ej]
    by_cases h3 : i.val < 256 ∧ j.val ≤ i.val
    · rw [if_pos h3, if_pos (show i < 256#usize by scalar_tac), if_pos (show j ≤ i by scalar_tac)]
      step as ⟨u, hu⟩
      step as ⟨x, hx⟩
      step as ⟨c1, hc1⟩
      step as ⟨u8, hu8⟩
      step as ⟨z, hz⟩
      step as ⟨r8, hr8⟩
      step as ⟨sh, hsh⟩
      step as ⟨bit, hbit⟩
      have ebit : bit = 1#u8 ↔ (o (.ofNat _ ((i.val - 207) / 8))).val.testBit ((i.val - 207) % 8) := by
        rw [← hu, ← hu8, ← hr8, ← g _ (by scalar_tac), ← hz, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hsh,
          ← hbit]
        simp only [decide_eq_true_eq]; scalar_tac
      have hs : ∀ (v : I64) (w : ℤ), v.val = w → ∀ k < 256, ((c1.set j v).val[k]!).val =
          Function.update (Function.update f i.val (f j.val)) j.val w k := by
        intro v w hv k hk
        rw [hc1, hx]
        by_cases e1 : k = j.val
        · subst e1; simp_lists; simp [hv]
        · rw [Function.update_of_ne e1]
          by_cases e2 : k = i.val
          · subst e2; simp_lists; rw [Function.update_self, ← hc _ hj256, getElem!_pos]
          · rw [Function.update_of_ne e2, ← hc k hk]; simp_lists
      by_cases hb1 : bit = 1#u8
      · rw [if_pos hb1, if_pos (ebit.1 hb1)]
        step*
      · rw [if_neg hb1, if_neg (mt ebit.2 hb1)]
        step*
    · rw [if_neg h3]
      split_ifs with h1 h2
      · exact absurd ⟨by scalar_tac, by scalar_tac⟩ h3
      · exact ⟨_, rfl, by omega, h207, rfl, hc⟩
      · exact ⟨_, rfl, by omega, h207, rfl, hc⟩
  · rintro it it' ⟨c, i⟩ en ⟨-, -, -, hc⟩
    simp only [fips.challenge_loop.body, en, bind_tc_ok]
    have hl : c.val.length = 256 := by scalar_tac
    have : IntsAre c.val (sampleInBall o) := ints_of_get hl fun k hk => by
      rw [sampleInBall_eq, hc k hk, show (256#usize).val - 8 = 248 from rfl]
    exact ⟨c, rfl, this⟩

@[step] theorem challenge_spec (c : Str 48#usize) :
    @fips.challenge C.X c ⦃ r => IntsAre r.val (sampleInBall (C.O (.H (bytes c.val)))) ⦄ := by
  unfold fips.challenge
  step as ⟨s, hs⟩
  step as ⟨b, hb⟩
  rw [hs, to_slice_val] at hb
  exact challenge_loop b _ hb

@[step] theorem deref_mut_spec' {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x ⦃ r => r.1 = x.val ∧ r.2 = fun z => ⟨z⟩ ⦄ := by
  simp [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]

theorem nats_get {ty : UScalarTy} {n m : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : nats l = vals x) (i : ℕ)
    (hi : i < n) : l[i]!.val = (x ⟨i, hi⟩).val := by
  have hl : l.length = n := by simpa [vals] using congrArg List.length h
  have := congrArg (·[i]?) h
  simp only [nats, vals, List.getElem?_map, List.getElem?_ofFn] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  rw [getElem!_pos l i (by omega)]
  simpa [hi] using this
theorem nats_length {ty : UScalarTy} {n m : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : nats l = vals x) :
    l.length = n := by
  have := congrArg List.length h
  rwa [nats, vals, List.length_map, List.length_ofFn] at this
theorem nats_of_get {ty : UScalarTy} {n m : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (hl : l.length = n)
    (h : ∀ i (hi : i < n), l[i]!.val = (x ⟨i, hi⟩).val) : nats l = vals x := by
  refine List.ext_getElem (by rw [nats, vals, List.length_map, List.length_ofFn, hl]) fun i h1 h2 => ?_
  have hi : i < n := by rwa [vals, List.length_ofFn] at h2
  simp only [nats, vals, List.getElem_map, List.getElem_ofFn]
  rw [← h i hi, getElem!_pos l i (by omega)]

abbrev Polys (M : Usize) := zeroize.Zeroizing (Std.Array (Std.Array U32 256#usize) M)

@[step] theorem polys_row (x : Slice U64) (out : Polys 7#usize) (r : Usize) (hr : r.val < 5) (hx : x.length = 1280)
    (hq : ∀ k < 1280, x.val[k]!.val < q) :
    fips.polys_loop0_loop0 ⟨0#usize, 256#usize⟩ x out r ⦃ o => (∀ j < 256, (o.val.val[r.val]!).val[j]!.val = x.val[256 * r.val + j]!.val) ∧
      ∀ s, s ≠ r.val → o.val.val[s]! = out.val.val[s]! ⦄ := by
  unfold fips.polys_loop0_loop0
  refine index_loop _ (fun n (o : Polys 7#usize) => (∀ j < n, (o.val.val[r.val]!).val[j]!.val = x.val[256 * r.val + j]!.val) ∧
      ∀ s, s ≠ r.val → o.val.val[s]! = out.val.val[s]!) _ _ _ _ (by decide) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' o hj en ⟨h1, h2⟩
    simp only [fips.polys_loop0_loop0.body, en, bind_tc_ok]
    have hj : j.val < 256 := hj
    have := hq (256 * r.val + j.val) (by omega)
    have hq' : q = 8380417 := rfl
    step*
    refine ⟨_, rfl, fun k hk => ?_, fun s hs => ?_⟩
    · simp only [deref_mut_back_post, index_mut_back_post, a2_post, a1_post, a_post, Array.set_val_eq, get_bang]
      rw [get_set_eq _ _ _ (by scalar_tac), Array.set_val_eq]
      by_cases e : k = j.val
      · subst e
        rw [get_set_eq _ _ _ (by scalar_tac), i3_post, i2_post, get_bang, i1_post, i_post]
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (this.trans (by decide))
      · rw [get_set_ne _ _ e]; exact h1 k (by omega)
    · simp only [deref_mut_back_post, index_mut_back_post, a_post, Array.set_val_eq]
      rw [get_set_ne _ _ hs]; exact h2 s hs
  · rintro it it' o en h
    simp only [fips.polys_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨o, rfl, h⟩

@[step] theorem polys_spec (x : Slice U64) (hx : x.length = 1280) (hq : ∀ k < 1280, x.val[k]!.val < q) :
    fips.polys 7#usize x 5#usize ⦃ o => ∀ r < 5, ∀ j < 256, (o.val.val[r]!).val[j]!.val = x.val[256 * r + j]!.val ⦄ := by
  unfold fips.polys
  step as ⟨out, ho⟩
  unfold fips.polys_loop0
  refine index_loop _ (fun n (o : Polys 7#usize) => ∀ r < n, ∀ j < 256, (o.val.val[r]!).val[j]!.val = x.val[256 * r + j]!.val)
    _ _ _ _ (by decide) (by simp) ?_ ?_
  · rintro r it it' o hr en h
    simp only [fips.polys_loop0.body, en, bind_tc_ok]
    have hr : r.val < 5 := hr
    step as ⟨o', h1, h2⟩
    refine ⟨_, rfl, fun s hs => ?_⟩
    by_cases e : s = r.val
    · exact e ▸ h1
    · rw [h2 s e]; exact h s (by omega)
  · rintro it it' o en h
    simp only [fips.polys_loop0.body, en, bind_tc_ok]
    exact ⟨o, rfl, h⟩

@[step] theorem flat_row (w : Polys 8#usize) (out : zeroize.Zeroizing (alloc.vec.Vec U64)) (r : Usize) (hr : r.val < 6)
    (hl : out.val.length = 256 * r.val) (ho : ∀ k < 256 * r.val, out.val.val[k]!.val = (w.val.val[k / 256]!).val[k % 256]!.val) :
    fips.PublicKey.times_a_loop0_loop0 ⟨0#usize, 256#usize⟩ w out r ⦃ o => o.val.length = 256 * r.val + 256 ∧
      ∀ k < 256 * r.val + 256, o.val.val[k]!.val = (w.val.val[k / 256]!).val[k % 256]!.val ⦄ := by
  unfold fips.PublicKey.times_a_loop0_loop0
  refine index_loop _ (fun n (o : zeroize.Zeroizing (alloc.vec.Vec U64)) => o.val.length = 256 * r.val + n ∧
      ∀ k < 256 * r.val + n, o.val.val[k]!.val = (w.val.val[k / 256]!).val[k % 256]!.val) _ _ _ _ (by decide) ⟨hl, ho⟩ ?_ ?_
  · rintro j it it' o hj en ⟨h1, h2⟩
    simp only [fips.PublicKey.times_a_loop0_loop0.body, en, bind_tc_ok]
    have hj : j.val < 256 := hj
    have := usize_big
    step*
    refine ⟨_, rfl, by simp only [*]; scalar_tac, fun k hk => ?_⟩
    simp only [deref_mut_back_post, v1_post, v_post]
    by_cases e : k = 256 * r.val + j.val
    · rw [get_push_eq _ _ (e.trans h1.symm), e, show (256 * r.val + j.val) / 256 = r.val by omega,
        show (256 * r.val + j.val) % 256 = j.val by omega, i1_post, ← a_post]
      rw [get_bang] at a1_post i_post
      rw [← a1_post, ← i_post]
      scalar_tac
    · rw [get_push_lt _ _ (by scalar_tac)]; exact h2 k (by omega)
  · rintro it it' o en h
    simp only [fips.PublicKey.times_a_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨o, rfl, h⟩

@[step] theorem flat_spec (w : Polys 8#usize) (out : zeroize.Zeroizing (alloc.vec.Vec U64)) (hl : out.val.length = 0) :
    fips.PublicKey.times_a_loop0 ⟨0#usize, 6#usize⟩ w out ⦃ o => o.val.length = 1536 ∧
      ∀ k < 1536, o.val.val[k]!.val = (w.val.val[k / 256]!).val[k % 256]!.val ⦄ := by
  unfold fips.PublicKey.times_a_loop0
  refine index_loop _ (fun n (o : zeroize.Zeroizing (alloc.vec.Vec U64)) => o.val.length = 256 * n ∧
      ∀ k < 256 * n, o.val.val[k]!.val = (w.val.val[k / 256]!).val[k % 256]!.val) _ _ _ _ (by decide) ⟨hl, by simp⟩ ?_ ?_
  · rintro r it it' o hr en ⟨h1, h2⟩
    simp only [fips.PublicKey.times_a_loop0.body, en, bind_tc_ok]
    have hr : r.val < 6 := hr
    step as ⟨o', h3, h4⟩
    exact ⟨_, rfl, h3, h4⟩
  · rintro it it' o en h
    simp only [fips.PublicKey.times_a_loop0.body, en, bind_tc_ok]
    exact ⟨o, rfl, h⟩

theorem times_a_holds (k : fips.PublicKey) (y : Slice U64) (v : Vec 5 Fq) (hk : C.HoldsKey k)
    (hy : nats y.val = vals v) : fips.PublicKey.times_a k y ⦃ w => nats w.val.val = vals (C.p.table.A.app v) ⦄ := by
  obtain ⟨-, ⟨B, hB, hA⟩, -⟩ := hk
  have hl : y.val.length = 1280 := nats_length hy
  have hg := nats_get hy
  have hq : ∀ k < 1280, y.val[k]!.val < q := fun k h => hg k h ▸ ZMod.val_lt _
  unfold fips.PublicKey.times_a
  step as ⟨y1, h1⟩
  step as ⟨w, hw⟩
  step as ⟨a2, ha2⟩
  rw [index_full, bind_tc_ok]
  step as ⟨a3, back, ha3, hback⟩
  step with index_mut_full as ⟨s1, back1, hs1, hback1⟩
  have hred : Mldsa.AllRed a2.to_slice.val 5 := by
    refine ⟨by scalar_tac, fun i hi j hj => ?_⟩
    rw [to_slice_val, ha2, h1 i hi j hj]; exact hq _ (by omega)
  have h6 : 6 ≤ s1.val.length := by rw [hs1]; scalar_tac
  step with Mldsa.times_spec k.a B _ s1 hB hred h6 as ⟨s2, hr, hv, hsame⟩
  step as ⟨i, hi⟩
  step as ⟨out, hout⟩
  have h0 : out.val.length = 0 := by rw [hout]; simp [alloc.vec.Vec.with_capacity]
  step with flat_spec _ out h0 as ⟨w', w_post, w_post1⟩
  refine nats_of_get w_post fun n hn => ?_
  have hlen : s2.val.length = 8 := by rw [hsame.1, hs1]; scalar_tac
  rw [w_post1 n hn, hback, hback1]
  simp only []
  rw [Array.from_slice_val _ _ (by scalar_tac)]
  have hvq : Fips204.flat (Mldsa.vq a2.to_slice.val 5) = v := by
    funext c
    simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [to_slice_val, ha2, h1 _ c.divNat.isLt _ c.modNat.isLt, hg _ (by
      simp only [Fin.coe_divNat, Fin.coe_modNat]; omega), ZMod.natCast_zmod_val]
    exact congrArg v (Fin.ext (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega))
  have e := congrFun (congrArg Fips204.flat hv) ⟨n, hn⟩
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, hvq] at e
  have e2 : C.p.table.A.app v ⟨n, hn⟩ = ((s2.val[n / 256]!).val[n % 256]!.val : Fq) := by
    rw [← hA]
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app]
      refine sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  rw [e2, ZMod.val_natCast, Nat.mod_eq_of_lt (hr.2 _ (by omega) _ (by omega))]

@[step] theorem entry_spec (k : fips.PublicKey) (row column : Usize) (r : Fin 6) (c : Fin 5) (hk : C.HoldsKey k)
    (hr : row.val = r.val) (hc : column.val = c.val) :
    fips.PublicKey.entry k row column ⦃ a => nats a.val = vals (C.p.table.A r c) ⦄ := by
  obtain ⟨-, ⟨B, hB, hA⟩, -⟩ := hk
  obtain ⟨-, -, -, -, hB⟩ := hB
  obtain ⟨hred, hvq⟩ := hB r
  unfold fips.PublicKey.entry
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  have e1 : a1 = (k.a.rows.val[r.val]!).val[c.val]! := by rw [ha1, ha, get_bang, get_bang, hr, hc]
  step with Mldsa.intt_spec a1 (e1 ▸ hred.2 c c.isLt) as ⟨b, hb, hb'⟩
  refine nats_of_get (by scalar_tac) fun n hn => ?_
  have e : C.p.table.A r c ⟨n, hn⟩ = (b.val[n]!.val : Fq) := by
    have : B[r][c] = Mldsa.rq a1 := by
      rw [← hvq, e1]; simp only [Mldsa.vq, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [← hA, Fips204.toMat, this, ← hb']
    simp only [Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (hb n hn)]

end Refine.Graupel
