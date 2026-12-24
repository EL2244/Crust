import Refine.Stateless.Statement.Bodies
import Refine.Nunatak.Proof.BodiesExpand
import Refine.Nunatak.Proof.Gf
/-! # The hashes of src/oracle.rs, and the point of a proof -/
noncomputable section
namespace Refine.Stateless.Body
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical
open Fips204.Keccak (kmacXof256 cshake256 encodeString)
open Refine.Nunatak (Flow make_val relabel squeeze_array read_ofFn)
open nunatak_stateless_oracle

theorem Brief.lt {x : Slice U8} (h : Brief x) : x.val.length < 2 ^ 61 := lt_trans h (by norm_num)
theorem rules_val : oracle.RULES.val = 1 := by unfold oracle.RULES; rfl
theorem prf_at_long (v k) (p x : Slice U8) (hp : p.val.length < 2 ^ 61) (hx : x.val.length < 2 ^ 61) :
    oracle.prf_at v k p x ⦃ s =>
    Mldsa.Gives s (prfAt v.val (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄ := by
  unfold oracle.prf_at
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (kmacHead _ S)) (ascii "nunatak-stateless/prf") h0 (by decide)
  step as ⟨x1, h1⟩
  step with absorb_string_spec x1 p h1 hp as ⟨x2, h2⟩
  step with absorb_string_spec x2 x h2 hx as ⟨x3, h3⟩
  step as ⟨r, hr⟩
  rw [to_slice_val, u32_to_le] at hr
  rw [prfAt, framed, ← kmac_eq]
  simpa only [List.append_assoc] using hr
theorem prf_at_body (v k p x) (hp : Brief p) (hx : Brief x) : oracle.prf_at v k p x ⦃ s =>
    Mldsa.Gives s (prfAt v.val (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄ := prf_at_long v k p x (Brief.lt hp) (Brief.lt hx)
theorem prf_body (k p x) (hp : Brief p) (hx : Brief x) : oracle.prf k p x ⦃ s =>
    Mldsa.Gives s (prfAt 1 (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄ := rules_val ▸ prf_at_body _ k p x hp hx
theorem derive_body (k p x) (hp : Brief p) (hx : Brief x) : oracle.derive k p x ⦃ r =>
    bytes r.val = read (prfAt 1 (bytes k.val) (bytes p.val) (bytes x.val)) 0 32 ⦄ := by
  unfold oracle.derive
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with prf_body k p x hp hx as ⟨r, hr⟩
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  exact hy
theorem view_at_body (v p x) (hp : Brief p) (hx : Brief x) : oracle.view_at v p x ⦃ r =>
    bytes r.val = read (viewAt v.val (bytes p.val) (bytes x.val)) 0 64 ⦄ := by
  unfold oracle.view_at
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak-stateless/view") h0 (by decide)
  step as ⟨x1, h1⟩
  step with absorb_string_spec x1 p h1 (Brief.lt hp) as ⟨x2, h2⟩
  step with absorb_string_spec x2 x h2 (Brief.lt hx) as ⟨x3, h3⟩
  step as ⟨r, hr⟩
  rw [hr, viewAt, framed, ← labelled_eq _ _ (by decide), to_slice_val, u32_to_le]
  simp only [List.append_assoc]
theorem mac_body (k p x) (hp : Brief p) (hx : Brief x) : oracle.mac k p x ⦃ r =>
    bytes r.val = .ofFn (realOracles.mac (bytes k.val) (bytes p.val) (bytes x.val)) ⦄ := by
  unfold oracle.mac
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨x0, h0⟩
  rw [to_slice_val, to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (kmacHead _ S)) (ascii "nunatak-stateless/mac") h0 (by decide)
  step as ⟨x1, h1⟩
  step with absorb_string_spec x1 p h1 (Brief.lt hp) as ⟨x2, h2⟩
  step with absorb_string_spec x2 x h2 (Brief.lt hx) as ⟨x3, h3⟩
  step as ⟨r, hr⟩
  rw [to_slice_val, u32_to_le, rules_val, List.append_assoc (kmacHead _ _), List.append_assoc (kmacHead _ _), kmac_eq] at hr
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  exact hy.trans (read_ofFn _ 32)
theorem coin_stream_body (h) : oracle.coin_stream h ⦃ r => Mldsa.Gives r (coinFlow (bytes h.val)) 0 ⦄ := by
  unfold oracle.coin_stream
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak-stateless/coin") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨r, hr⟩
  rwa [to_slice_val, labelled_eq _ _ (by decide)] at hr

/-! ## Four words, and the first draw that is no node -/

open Refine.Nunatak.Gf in
theorem four_words_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) :
    nunatak_hash.hash.four_words s ⦃ a t => num a = number (read f i 32) ∧ Mldsa.Gives t f (i + 32) ⦄ := by
  unfold nunatak_hash.hash.four_words
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with squeeze_array s hs as ⟨t, y, hy, g⟩
  generalize (Array.repeat 32#usize 0#u8).from_slice y = b at hy
  have loop (z : Std.Array U64 4#usize) : nunatak_hash.hash.four_words_loop ⟨0#usize, 4#usize⟩ b z ⦃ r =>
      ∀ j < 4, (r.val[j]!).val = number (((bytes b.val).drop (8 * j)).take 8) ⦄ := by
    unfold nunatak_hash.hash.four_words_loop
    refine WP.spec_mono (fill_loop _ (fun j v => v.val = number (((bytes b.val).drop (8 * j)).take 8)) _ _ z
      (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (by simp) hj
    · intro i it it' y _ hi e _ _
      have hi : i.val < 4 := hi
      simp only [nunatak_hash.hash.four_words_loop.body, e, bind_tc_ok]
      step*
      refine ⟨i4, ?_, by rw [a1_post]⟩
      have e4 : i4.val = (core.num.U64.from_le_bytes (to_slice_mut_back s2)).val := congrArg BitVec.toNat i4_post
      rw [e4, u64_from_le, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s2_post]; scalar_tac), s2_post, s1_post,
        List.slice, i3_post, i2_post, i1_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop, to_slice_val]
    · intro it it' y e
      simp [nunatak_hash.hash.four_words_loop.body, e]
  step with loop as ⟨a, ha⟩
  refine ⟨?_, g⟩
  have l : (bytes b.val).length = 32 := by simp
  rw [← hy, num_eq, ha 0 (by norm_num), ha 1 (by norm_num), ha 2 (by norm_num), ha 3 (by norm_num),
    number_split (bytes b.val) 8 (by omega), number_split ((bytes b.val).drop 8) 8 (by simp), List.drop_drop,
    number_split ((bytes b.val).drop (8 + 8)) 8 (by simp), List.drop_drop,
    List.take_of_length_le (l := (bytes b.val).drop (8 * 3)) (by simp)]
  norm_num
open Refine.Nunatak.Gf in
theorem coin_turn (s : mldsa.keccak.Stream) (a : Std.Array U64 4#usize) :
    nunatak_hash.hash.coin_words_loop.body s a = if num a < 2 ^ 16 then (do
      let (a1, s1) ← nunatak_hash.hash.four_words s
      ok (cont (s1, a1))) else ok (done (a, s)) := by
  have test : (do
      let i ← Array.index_usize a 1#usize
      let i1 ← Array.index_usize a 2#usize
      let i2 ← Std.lift (i ||| i1)
      let i3 ← Array.index_usize a 3#usize
      let i4 ← Std.lift (i2 ||| i3)
      let i5 ← Array.index_usize a 0#usize
      let i6 ← 1#u64 <<< 16#i32
      ct.open core.core.marker.CopyBool ((i4 = 0#u64) && (i5 < i6))) ⦃ b => b = true ↔ num a < 2 ^ 16 ⦄ := by
    simp only [ct.open]
    step*
    have e : i4 = 0#u64 ↔ i4.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    have e6 : i6.val = 2 ^ 16 := by rw [i6_post]; simp [U64.size, U64.numBits]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [e, UScalar.lt_equiv, e6, num_eq, i4_post, UScalar.val_or, i2_post, UScalar.val_or]
    simp only [bang] at *
    subst_vars
    simp only [Nat.or_eq_zero_iff]
    omega
  obtain ⟨b, eb, hb⟩ := spec_imp_exists test
  have : nunatak_hash.hash.coin_words_loop.body s a = (do
      let b ← (do
        let i ← Array.index_usize a 1#usize
        let i1 ← Array.index_usize a 2#usize
        let i2 ← Std.lift (i ||| i1)
        let i3 ← Array.index_usize a 3#usize
        let i4 ← Std.lift (i2 ||| i3)
        let i5 ← Array.index_usize a 0#usize
        let i6 ← 1#u64 <<< 16#i32
        ct.open core.core.marker.CopyBool ((i4 = 0#u64) && (i5 < i6)))
      if b then (do
        let (a1, s1) ← nunatak_hash.hash.four_words s
        ok (cont (s1, a1))) else ok (done (a, s))) := by
    simp only [nunatak_hash.hash.coin_words_loop.body, bind_assoc_eq]
  rw [this, eb, bind_tc_ok]
  by_cases c : num a < 2 ^ 16
  · rw [if_pos (hb.2 c), if_pos c]
  · rw [if_neg (fun h => c (hb.1 h)), if_neg c]
open Refine.Nunatak.Gf in
theorem coin_words_body {f : Flow} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f 0) (a : ℕ) (h : PointAt f a) :
    nunatak_hash.hash.coin_words s ⦃ r _ => num r = number (read f a 32) ⦄ := by
  obtain ⟨m, rfl, hm, hl⟩ := h
  have key : ∀ t j (s : mldsa.keccak.Stream) (z : Std.Array U64 4#usize), j + t = m → Mldsa.Gives s f (32 * (j + 1)) →
      num z = number (read f (32 * j) 32) →
      nunatak_hash.hash.coin_words_loop s z ⦃ r _ => num r = number (read f (32 * m) 32) ⦄ := by
    intro t
    induction t with
    | zero =>
      rintro j s z rfl _ ez
      unfold nunatak_hash.hash.coin_words_loop
      rw [loop.eq_def]; simp only [coin_turn, if_neg (show ¬ num z < 2 ^ 16 by rw [ez]; exact Nat.not_lt.2 hm), bind_ok]
      exact (spec_ok _).2 ez
    | succ t ih =>
      intro j s z e g ez
      obtain ⟨⟨z', s'⟩, e', ez', g'⟩ := spec_imp_exists (four_words_spec s g)
      unfold nunatak_hash.hash.coin_words_loop
      rw [loop.eq_def]
      simp only [coin_turn, if_pos (show num z < 2 ^ 16 by rw [ez]; exact hl j (by omega)), e', bind_tc_ok, bind_ok]
      have := ih (j + 1) s' z' (by omega) (by rwa [Nat.mul_succ 32 (j + 1)]) ez'
      simp only [nunatak_hash.hash.coin_words_loop, coin_turn] at this
      show spec (Std.bind (ok (cont (s', z'))) _) _
      rw [bind_ok]
      exact this
  unfold nunatak_hash.hash.coin_words
  step with four_words_spec s hs as ⟨z, t, ez, g⟩
  exact key m 0 t z (by omega) (by simpa using g) (by simpa using ez)
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have e : number (a :: x) = a.val + 256 * number x := by simp [number, Nat.ofDigits_cons]
    have := a.isLt
    rw [List.length_cons, le_succ, e, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    exact congrArg (· :: x) (Fin.ext (by show _ % 256 = _; omega))
theorem coin_point_body (kem h a) (ha : PointAt (coinFlow (bytes h.val)) a) : @oracle.coin_point (samplers kem) h ⦃ r =>
    bytes r.val = read (coinFlow (bytes h.val)) a 32 ⦄ := by
  unfold oracle.coin_point nunatak.field.Gf256.Insts.NunatakFieldFieldU8.coin
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, bind_assoc_eq]
  step with coin_stream_body as ⟨s, hs⟩
  obtain ⟨⟨z, t⟩, e, ez⟩ := spec_imp_exists (coin_words_body s hs a ha)
  rw [show @nunatak.hash.coin_words (samplers kem).toExt s = ok (z, t) from e]
  simp only [bind_tc_ok]
  step with Nunatak.Gf.gf_to_bytes_spec z (Array.repeat 32#usize 0#u8).to_slice (by simp) as ⟨y, hy⟩
  have l : (read (coinFlow (bytes h.val)) a 32).length = 32 := by simp [Mldsa.read]
  have ly : y.val.length = 32 := by have := congrArg List.length hy; simpa [le] using this
  rw [Array.from_slice_val _ _ ly, hy, ez]
  exact l ▸ le_number _

end Refine.Stateless.Body
