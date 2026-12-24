import Rust.Proof.Code.Bytes
import Rust.Proof.Code.Ct
import Rust.Proof.Code.Buf
import Rust.Proof.Code.Codec
import Rust.Proof.Code.Hash
import Rust.Proof.Code.Params
import Rust.Proof.Code.Product
import Rust.Proof.Code.Secret
import Rust.Proof.Code.Support
import Rust.Proof.Math.AtKem
import Rust.Proof.Math.Encrypt
import Rust.Proof.Math.Inverse

/-! Sizes of the parameter sets, and the slice operations on views, for the proofs of frodo::kem. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

/-- The sizes of a parameter set, as numbers. -/
def Sizes (s : ParamSet) : Prop :=
  ((params s).n = 640 ∧ (params s).len_sec = 128 ∧ rate s = 168 ∧ packed_len (params s) = 9600 ∧
      c2_len (params s) = 120 ∧ noise_len s = 20664 ∧ (params s).log_q = 15 ∨
    (params s).n = 976 ∧ (params s).len_sec = 192 ∧ rate s = 136 ∧ packed_len (params s) = 15616 ∧
      c2_len (params s) = 128 ∧ noise_len s = 31416 ∧ (params s).log_q = 16 ∨
    (params s).n = 1344 ∧ (params s).len_sec = 256 ∧ rate s = 136 ∧ packed_len (params s) = 21504 ∧
      c2_len (params s) = 128 ∧ noise_len s = 43248 ∧ (params s).log_q = 16) ∧
  ((params s).len_se = (params s).len_sec ∧ (params s).len_salt = 0 ∨
    (params s).len_se = 2 * (params s).len_sec ∧ (params s).len_salt = 2 * (params s).len_sec) ∧
  (params s).n_hat = 8 ∧ (params s).len_a = 128 ∧
  pk_len (params s) = 16 + packed_len (params s) ∧
  sk_len (params s) = (params s).len_sec / 8 + pk_len (params s) + 16 * (params s).n + (params s).len_sec / 8 ∧
  ct_len (params s) = packed_len (params s) + c2_len (params s) + (params s).len_salt / 8 ∧
  seed_len (params s) = (params s).len_sec / 8 + (params s).len_se / 8 + 16 ∧
  work_len_spec s = 16 * ((params s).n : Int) + 256 + noise_len s ∧
  4294967295 ≤ Usize.max ∧
  640 ≤ (params s).n ∧ (params s).n ≤ 1344 ∧ (params s).n % 16 = 0 ∧ 128 ≤ (params s).len_sec ∧ (params s).len_sec ≤ 256 ∧
  (params s).len_sec % 64 = 0 ∧ (params s).len_se ≤ 512 ∧ (params s).len_se % 64 = 0 ∧ (params s).len_salt ≤ 512 ∧
  136 ≤ rate s ∧ rate s ≤ 168 ∧ packed_len (params s) ≤ 21504 ∧ c2_len (params s) ≤ 128 ∧
  32 * ((params s).n : Int) + 128 ≤ noise_len s ∧ noise_len s ≤ 43248 ∧ noise_len s % 2 = 0 ∧
  (ct_len (params s) : Int) ≤ noise_len s

theorem sizes (s : ParamSet) : Sizes s := by
  have h : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨l, g, e⟩ := s
  cases l <;> cases e <;>
    simp [Sizes, params, column, rate, packed_len, c2_len, noise_len, pk_len, sk_len, ct_len, seed_len,
      work_len_spec, h]

theorem mod_rate (s : ParamSet) (x : Int) :
    (rate s = 168 ∧ mod x (rate s) = x % 168) ∨ (rate s = 136 ∧ mod x (rate s) = x % 136) := by
  have := (sizes s).1
  rcases this with h | h | h <;> simp [h.2.2.1, mod]

theorem take_zero (s : Seq u8) : Seq.take s 0 = [] := by simp [Seq.take, Seq.subrange]
theorem add_nil (s : Seq u8) : Seq.add s [] = s := by simp [Seq.add]
theorem absorb_nil (s : Seq u64) (r : Nat) (h : 0 < r) : absorb_blocks s [] r = s := by
  rw [absorb_blocks]; simp [Seq.len, h]

theorem kem_split8 (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ Seq.len (by8 s.val)) :
    core.slice.Slice.split_at s n ⦃ s0 s1 =>
      Seq.len (by8 s0.val) = n.val ∧ Seq.len (by8 s1.val) = Seq.len (by8 s.val) - n.val ∧
      by8 s0.val = Seq.take (by8 s.val) n.val ∧ by8 s1.val = Seq.skip (by8 s.val) n.val ⦄ := by
  simp only [len_by8] at *
  step as ⟨a, b, h1, h2, h3, h4⟩
  simp_all [by8_take, by8_drop]

theorem kem_split8_mut (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ Seq.len (by8 s.val)) :
    core.slice.Slice.split_at_mut s n ⦃ res back =>
      Seq.len (by8 res.1.val) = n.val ∧ Seq.len (by8 res.2.val) = Seq.len (by8 s.val) - n.val ∧
      by8 res.1.val = Seq.take (by8 s.val) n.val ∧ by8 res.2.val = Seq.skip (by8 s.val) n.val ∧
      ∀ a b, Seq.len (by8 a.val) = n.val → Seq.len (by8 b.val) = Seq.len (by8 s.val) - n.val →
        by8 (back (a, b)).val = Seq.add (by8 a.val) (by8 b.val) ⦄ := by
  simp only [len_by8] at *
  apply WP.spec_mono (core.slice.Slice.split_at_mut.spec s n h)
  rintro ⟨⟨a, b⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, by rw [h3, by8_take _ h], by rw [h4, by8_drop _ h], fun x y hx hy => ?_⟩
  rw [(h5 x y hx hy).1, by8_append]

theorem copy8 (s0 s1 : Aeneas.Std.Slice U8) (h : Seq.len (by8 s0.val) = Seq.len (by8 s1.val)) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1 ⦃ t =>
      by8 t.val = by8 s1.val ∧ Seq.len (by8 t.val) = Seq.len (by8 s1.val) ⦄ := by
  apply WP.spec_mono (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simpa using h))
  rintro t rfl
  exact ⟨rfl, rfl⟩

theorem zeros8 (n : Usize) :
    alloc.vec.from_elem core.clone.CloneU8 0#u8 n ⦃ v => Seq.len (by8 v.val) = n.val ⦄ := by
  step as ⟨v, h1, h2⟩
  simp [h1]

theorem to_slice8 {n : Usize} (a : Aeneas.Std.Array U8 n) :
    lift (Aeneas.Std.Array.to_slice a) ⦃ s => by8 s.val = by8 a.val ∧ Seq.len (by8 s.val) = n.val ⦄ := by
  step as ⟨v, h1⟩
  simp [h1]

theorem to_slice8_mut {n : Usize} (a : Aeneas.Std.Array U8 n) :
    lift (Aeneas.Std.Array.to_slice_mut a) ⦃ s back => by8 s.val = by8 a.val ∧ Seq.len (by8 s.val) = n.val ∧
      ∀ t, Seq.len (by8 t.val) = n.val → by8 (back t).val = by8 t.val ⦄ := by
  step as ⟨v, back, h1, h2⟩
  refine ⟨by rw [h1], by simp [h1], fun t ht => ?_⟩
  rw [h2, Aeneas.Std.Array.from_slice_val _ _ (by simpa using ht)]

theorem as_slice8 (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.as_slice Global v ⦃ s => by8 s.val = by8 v.val ∧ Seq.len (by8 s.val) = Seq.len (by8 v.val) ⦄ := by
  step as ⟨s, h⟩
  simp [h]

theorem as_mut_slice8 (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.as_mut_slice Global v ⦃ s back => by8 s.val = by8 v.val ∧
      Seq.len (by8 s.val) = Seq.len (by8 v.val) ∧ ∀ t, by8 (back t).val = by8 t.val ⦄ := by
  step as ⟨s, back, h, h2⟩
  exact ⟨by rw [h], by rw [h], fun t => by rw [h2]⟩

theorem none8 : lift (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty U8)) ⦃ s =>
    by8 s.val = [] ∧ Seq.len (by8 s.val) = 0 ⦄ := by
  step as ⟨v, h1⟩
  simp [h1, Aeneas.Std.Array.empty, by8, Seq.len]

theorem heap_mut8 [Outside] [Contracts] (h : fastfrodo.frodo.buf.Heap) :
    fastfrodo.frodo.buf.Heap.bytes_mut h ⦃ r back => Seq.len (by8 r.val) = Seq.len (Heap.view h) ∧
      ∀ t : Aeneas.Std.Slice U8, Seq.len (by8 t.val) = Seq.len (by8 r.val) → Heap.view (back t) = by8 t.val ⦄ := by
  step as ⟨r, back, h1, h2⟩
  exact ⟨by rw [h1], fun t l => (h2 t l).symm⟩

theorem zero25 [Outside] [Contracts] :
    fastfrodo.frodo.buf.Lanes.zeroed 25#usize ⦃ r => by64 r.a.val = zero_lanes ⦄ := by
  apply WP.spec_mono (frodo.buf.Lanes.zeroed_spec 25#usize)
  intro r h
  exact h rfl

@[simp] theorem seed_a_val : (fastfrodo.frodo.params.SEED_A_LEN).val = 16 := by simp [global_simps]
@[simp] theorem small_val : (fastfrodo.frodo.params.SMALL_LEN).val = 128 := by simp [global_simps]
@[simp] theorem slack_val : (fastfrodo.frodo.buf.ALIGN_SLACK).val = 63 := by simp [global_simps]
theorem len_val8 (s : Aeneas.Std.Slice U8) : (Aeneas.Std.Slice.len s).val = Seq.len (by8 s.val) := by simp
theorem empty8 : by8 (Aeneas.Std.Array.empty U8).val = [] := by simp [Aeneas.Std.Array.empty, by8]
theorem repeat8 (n : Usize) : by8 (Aeneas.Std.Array.repeat n 0#u8).val = zero_bytes n.val := by
  rw [Aeneas.Std.Array.repeat_val, by8_replicate]; rfl
theorem arr_len8 {n : Usize} (a : Aeneas.Std.Array U8 n) : Seq.len (by8 a.val) = n.val := by simp

theorem sample8 [Outside] [Contracts] (set : ParamSet) (x : Aeneas.Std.Slice U8) (t : Aeneas.Std.Array U8 24#usize)
    (ht : is_table set (by8 t.val)) (h1 : 0 < Seq.len (by8 x.val) ∧ Seq.len (by8 x.val) ≤ 65536)
    (h2 : Seq.len (by8 x.val) % 128 = 0) :
    frodo.kernel.sample x t ⦃ y => Seq.len (by8 y.val) = Seq.len (by8 x.val) ∧
      samples (by8 t.val) (by8 x.val) (by8 y.val) ⦄ :=
  Contracts.sample x t ⟨h1, h2, ht.2.2⟩

theorem seed_a_eq : fastfrodo.frodo.params.SEED_A_LEN = 16#usize := by simp [global_simps]
theorem small_eq : fastfrodo.frodo.params.SMALL_LEN = 128#usize := by simp [global_simps]
theorem slack_eq : fastfrodo.frodo.buf.ALIGN_SLACK = 63#usize := by simp [global_simps]

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) ⦃ r => (c → r = a) ∧ (¬c → r = b) ⦄ := by
  split <;> simp [*]

theorem clone8 (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  have : Aeneas.Std.Slice.clone core.clone.CloneU8.clone v.slice ⦃ s => s = v.slice ⦄ := by
    apply WP.spec_mono (Aeneas.Std.Slice.clone_spec (fun _ _ => rfl))
    intro s h; first | exact h | exact h.symm
  step with this
  simp [*]

theorem kem_take_add_skip (s : Seq u8) (n : Int) (h0 : 0 ≤ n) (h : n ≤ Seq.len s) :
    Seq.add (Seq.take s n) (Seq.skip s n) = s := by
  apply Seq.ext <;> grind
theorem take_add (s t : Seq u8) (n : Int) (h : n = Seq.len s) : Seq.take (Seq.add s t) n = s := by
  apply Seq.ext <;> grind
theorem skip_add (s t : Seq u8) (n : Int) (h : n = Seq.len s) : Seq.skip (Seq.add s t) n = t := by
  apply Seq.ext <;> grind
theorem take_add_le (s t : Seq u8) (n : Int) (h0 : 0 ≤ n) (h : n ≤ Seq.len s) :
    Seq.take (Seq.add s t) n = Seq.take s n := by
  apply Seq.ext <;> grind
theorem take_all (s : Seq u8) (n : Int) (h : n = Seq.len s) : Seq.take s n = s := by
  apply Seq.ext <;> grind
theorem skip_zero (s : Seq u8) : Seq.skip s 0 = s := by
  apply Seq.ext <;> grind
theorem skip_zero_bytes (n : Nat) (k : Int) (h0 : 0 ≤ k) (h : k ≤ n) :
    Seq.skip (zero_bytes n) k = zero_bytes (asNat (n - k)) := by
  apply Seq.ext <;> grind [zero_bytes]
theorem eq_zero_bytes (s : Seq u8) (h : ∀ p : Int, 0 ≤ p ∧ p < (Seq.len s : Int) → Seq.index s p = 0#8) :
    s = zero_bytes (Seq.len s) := by
  apply Seq.ext <;> grind [zero_bytes]

theorem mod_zero_iff (s : ParamSet) (x : Int) :
    mod x (rate s) = 0 ↔ (rate s = 168 ∧ x % 168 = 0) ∨ (rate s = 136 ∧ x % 136 = 0) := by
  rcases mod_rate s x with h | h <;> simp [h.1, mod]

theorem kem_rate_cases (s : ParamSet) : rate s = 136 ∨ rate s = 168 := by
  rcases mod_rate s 0 with h | h <;> simp [h.1]

theorem mod_zero_rate (s : ParamSet) : mod 0 (rate s) = 0 := by
  rcases mod_rate s 0 with h | h <;> simp [h.2]

theorem absorb_start (s : ParamSet) (x : Seq u8) :
    zero_lanes = absorb_blocks zero_lanes (Seq.take x ((0#usize).val : Int)) (rate s) := by
  show _ = absorb_blocks _ (Seq.take _ 0) _
  rw [take_zero, absorb_nil _ _ (by rcases kem_rate_cases s with h | h <;> omega)]

theorem mod_pk_lt (s : ParamSet) (x y : Nat) (hx : x = pk_len (params s)) (hy : y = 0) :
    mod (x : Int) (rate s) + (y : Int) < rate s := by
  subst hx hy; simpa using (lemma_sizes s).2.2.2.2.2.2.2.2

theorem mod_ct_lt (s : ParamSet) (x y : Nat) (hx : x = ct_len (params s)) (hy : y = (params s).len_sec / 8) :
    mod (x : Int) (rate s) + (y : Int) < rate s := by
  subst hx hy; exact (lemma_sizes s).2.2.2.2.2.2.2.1

theorem len_take8 (s : Seq u8) (n : Int) (h0 : 0 ≤ n) (h : n ≤ Seq.len s) : (Seq.len (Seq.take s n) : Int) = n := by
  grind
theorem len_skip8 (s : Seq u8) (n : Int) (h0 : 0 ≤ n) (h : n ≤ Seq.len s) :
    (Seq.len (Seq.skip s n) : Int) = Seq.len s - n := by
  grind
theorem take_skip (s : Seq u8) (a b c : Int) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (h : c ≤ Seq.len s) (hc : c = a + b) :
    Seq.take (Seq.skip s a) b = Seq.subrange s a c := by
  apply Seq.ext <;> grind
theorem skip_skip (s : Seq u8) (a b c : Int) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (h : c ≤ Seq.len s) (hc : c = a + b) :
    Seq.skip (Seq.skip s a) b = Seq.skip s c := by
  apply Seq.ext <;> grind
theorem sub_sub (s : Seq u8) (m a b : Int) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ m) (h : m ≤ Seq.len s) :
    Seq.subrange (Seq.subrange s 0 m) a b = Seq.subrange s a b := by
  apply Seq.ext <;> grind

/-- The samples of the first part of the noise are small. -/
theorem small_of_first (set : ParamSet) (table whole s1 : Seq u8) (h1 : is_table set table)
    (h2 : Seq.len whole % 2 = 0) (h3 : 16 * (params set).n ≤ Seq.len whole)
    (h4 : samples table (Seq.take whole (16 * ((params set).n : Int))) s1) : all_small s1 := by
  refine (lemma_sampled_part set table whole s1 0 8 (params set).n h1 h2 (by omega) ?_).2
  have e : ((2 * (0 + 8 * (params set).n) : Nat) : Int) = 16 * ((params set).n : Int) := by omega
  rw [e]; exact h4

/-- The two matrices of key generation from the stream. -/
theorem key_of_stream (set : ParamSet) (table seed_se whole st : Seq u8) (h1 : is_table set table)
    (h2 : whole = shake (params set) (Seq.add (Seq.push (Seq.empty : Seq u8) 0x5f#8) seed_se) (8 * Seq.len whole))
    (h3 : 32 * (params set).n ≤ Seq.len whole)
    (h4 : samples table (Seq.take whole (16 * ((params set).n : Int))) st) :
    key_matrices (params set) seed_se = (smat st 8 (params set).n,
      smat (samples_of table (Seq.take (Seq.skip whole (16 * ((params set).n : Int))) (16 * ((params set).n : Int))))
        (params set).n 8) ∧ all_small st := by
  have hd := kem_lemma_dimensions set
  have hn : (params set).n_hat = 8 := (sizes set).2.2.1
  have hl := Seq.len_subrange whole 0 (32 * ((params set).n : Int)) (by omega) (by omega) (by omega)
  have hr := lemma_stream set _ whole (Seq.subrange whole 0 (32 * ((params set).n : Int))) (256 * (params set).n) h2
    (by omega) (by congr 1; omega) (by omega)
  have a := lemma_sampled_part set table (Seq.subrange whole 0 (32 * ((params set).n : Int))) st 0 8 (params set).n h1
    (by omega) (by omega) (by
      rw [sub_sub _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      have e : ((2 * (0 + 8 * (params set).n) : Nat) : Int) = 16 * ((params set).n : Int) := by omega
      rw [e]; exact h4)
  have b := lemma_sampled_part set table (Seq.subrange whole 0 (32 * ((params set).n : Int)))
    (samples_of table (Seq.take (Seq.skip whole (16 * ((params set).n : Int))) (16 * ((params set).n : Int))))
    (8 * (params set).n) (params set).n 8 h1 (by omega) (by omega) (by
      rw [sub_sub _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        ← take_skip whole _ (16 * ((params set).n : Int)) _ (by omega) (by omega) (by omega) (by omega)]
      have e : (2 * ((8 * (params set).n : Nat) : Int)) = 16 * ((params set).n : Int) := by omega
      rw [e]; exact (lemma_samples_of _ _).1)
  refine ⟨?_, a.2⟩
  rw [a.1, b.1, hr]
  simp only [key_matrices, hd.1, hd.2.1]
  rw [hn]
  congr 3 <;> omega

theorem product_len_le (f : fastfrodo.kernels.frodo.Form) (s : ParamSet) : spec_product_len f s ≤ 21504 := by
  have := (sizes s).1
  unfold spec_product_len; split <;> omega

theorem PublicKey.wf_intro (key : fastfrodo.frodo.kem.PublicKey) (hash rest b : Seq u8) (k : Nat)
    (h1 : Seq.len (by8 key.pk.val) = pk_len (params (vParamSet key.set)))
    (h2 : by8 key.pkh.val = Seq.add hash rest) (hk : k = (params (vParamSet key.set)).len_sec / 8)
    (h3 : Seq.len hash = k) (h4 : rest = Seq.skip (zero_bytes 32) k)
    (h5 : hash = shake (params (vParamSet key.set)) (by8 key.pk.val) (params (vParamSet key.set)).len_sec)
    (h6 : Seq.len (by8 key.bt.val) = 16 * (params (vParamSet key.set)).n)
    (h7 : all_reduced (params (vParamSet key.set)) (by8 key.bt.val))
    (h8 : mat (params (vParamSet key.set)) (by8 key.bt.val) 8 (params (vParamSet key.set)).n =
      transpose (unpack (params (vParamSet key.set)) b (params (vParamSet key.set)).n 8))
    (hb : b = Seq.skip (by8 key.pk.val) 16)
    (h9 : by8 key.generator.seed.val = Seq.take (by8 key.pk.val) 16)
    (h10 : Generator.wf key.generator (vParamSet key.set)) : PublicKey.wf key := by
  have hs := (sizes (vParamSet key.set)).1
  subst hk hb
  refine ⟨h1, ?_, ?_, h6, h7, h8, h9, h10⟩
  · rw [h2, take_add _ _ _ (by rw [h3]), h5]
  · rw [h2, skip_add _ _ _ (by rw [h3]), h4, skip_zero_bytes _ _ (by omega) (by omega)]; rfl

theorem parts_eq (set : ParamSet) (sk : Seq u8) (i i1 i2 : Nat) (h1 : i = (params set).len_sec / 8)
    (h2 : i1 = pk_len (params set)) (h3 : i2 = 16 * (params set).n) :
    sk_parts (params set) sk = (Seq.take sk i, Seq.take (Seq.skip sk i) i1,
      Seq.take (Seq.skip (Seq.skip sk i) i1) i2, Seq.skip (Seq.skip (Seq.skip sk i) i1) i2) := by
  have e : 2 * (params set).n_hat * (params set).n = 16 * (params set).n := (kem_lemma_dimensions set).2.2
  subst h1 h2 h3
  simp only [sk_parts, cut, e]

theorem add_assoc8 (a b c : Seq u8) : Seq.add (Seq.add a b) c = Seq.add a (Seq.add b c) := by simp [Seq.add]

set_option hygiene false in
/-- Lengths and side conditions. -/
macro "kl" : tactic => `(tactic| first
  | with_reducible assumption | with_reducible rfl | with_reducible exact hc1.1 | with_reducible exact hc1.2
  | (unfold Sizes at hs; first
      | omega
      | (simp only [UScalar.ofNatCore_val_eq]; first | done | omega)
      | (simp only [mod_zero_iff] at *; omega))
  | exact hc1.1 | exact hc1.2 | fail "side condition")

syntax "st " ("with " term:max)? "⟨" Lean.binderIdent,* "⟩" : tactic
macro_rules
  | `(tactic| st ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState as ⟨$xs,*⟩ by kl)
  | `(tactic| st with $t ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState with $t as ⟨$xs,*⟩ by kl)

set_option hygiene false in
macro "ks" : tactic => `(tactic| step* -grind -threadGrindState by kl)

end FrodoAsm.Verus.Kem
