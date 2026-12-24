import Refine.Stateless.Proof.BodiesHash
import Refine.Stateless.Proof.Code
import Refine.Nunatak.Proof.Tags
/-! # The expansions of src/oracle.rs, and Joins -/
noncomputable section
namespace Refine.Stateless.Body
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical _root_.Stateless
  Stateless.Sessions
open Refine.Nunatak (Flow Rule mask'Rule nonceOfFlow IsTag RustTag make_val zero8 zero32 zero_vec' val_modq uniform_tag
  hash_uniform_spec hash_range_spec hash_small_spec nats_iff ints_iff below_iff)
open nunatak_stateless_oracle

theorem fixed_body (out : alloc.vec.Vec U8) (d : Slice U8) (h : out.val.length + d.val.length ≤ Usize.max) :
    code.fixed out d ⦃ r => bytes r.val = bytes out.val ++ bytes d.val ⦄ := code_fixed_spec out d h
theorem number_body (out : alloc.vec.Vec U8) (x : U32) (h : out.val.length + 4 ≤ Usize.max) :
    code.number out x ⦃ r => bytes r.val = bytes out.val ++ le 4 x.val ⦄ := code_number_spec out x h
theorem string_body (out : alloc.vec.Vec U8) (d : Slice U8) (h : out.val.length + 8 + d.val.length ≤ Usize.max) :
    code.string out d ⦃ r => bytes r.val = bytes out.val ++ le 8 d.val.length ++ bytes d.val ⦄ := code_string_spec out d h
theorem len_of {v : List U8} {x : Bytes} (h : bytes v = x) : v.length = x.length := by rw [← h, bytes_length]
theorem small_eq : @oracle.small = @nunatak_hash.hash.small := rfl
theorem range_eq (kem) : @oracle.range (samplers kem) = @nunatak_hash.hash.range := rfl
theorem uniform_eq (kem) : @nunatak.hash.uniform (samplers kem).toExt = nunatak_hash.hash.uniform := rfl
theorem nonce_len : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
theorem commit_len : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
theorem usize_big : 2 ^ 20 ≤ Usize.max := by scalar_tac
/-- The stream of a purpose, under a version. -/
theorem toFlow (v : U32) (k : Std.Array U8 32#usize) (N : Usize) {l : List U8} {h} (x : alloc.vec.Vec U8)
    (hl : N.val < 2 ^ 60) (hx : x.val.length < 2 ^ 61) : oracle.prf_at v k (Array.make N l h).to_slice x.deref ⦃ s =>
      ∀ purpose, bytes l = ascii purpose → Mldsa.Gives s (prfAt v.val (bytes k.val) (ascii purpose) (bytes x.val)) 0 ⦄ := by
  have ev : x.deref.val = x.val := by simp [alloc.vec.Vec.deref]
  refine spec_mono (prf_at_long v k (Array.make N l h).to_slice x.deref (by rw [to_slice_val, make_val]; omega) (ev ▸ hx))
    fun s g purpose e => ?_
  rwa [to_slice_val, make_val, e, ev] at g
theorem draw_mask_body (kem) {f : Flow} {a : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f (Rule.modq.place f 0 a))
    (h : Rule.modq.Serves f 0 (a + 9)) : @nunatak.tags.draw_mask (samplers kem).toExt s ⦃ t s' =>
      IsTag t (fun r => Rule.modq.kept f 0 (a + r)) ∧ Mldsa.Gives s' f (Rule.modq.place f 0 (a + 9)) ⦄ := by
  unfold nunatak.tags.draw_mask
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, uniform_eq]
  step with uniform_tag s hs h as ⟨t, y, hy, g⟩
  exact ⟨hy, g⟩

variable (kem : nunatak.Ext) (k : Std.Array U8 32#usize) (d m : Std.Array U8 64#usize)
theorem nonce_body (ν : U32) (h : Rule.modq.Serves (nonceFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val) 0 1280) :
    @oracle.nonce_piece (samplers kem) k d m ν ⦃ r =>
      Nunatak.IsNonce ⟨r.1, r.2⟩ (realOracles.nonce (bytes k.val) (bytes d.val) (bytes m.val) ν.val) ⦄ := by
  have big := usize_big
  unfold oracle.nonce_piece oracle.prf
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, small_eq, uniform_eq]
  step with fixed_body (alloc.vec.Vec.new U8) d.to_slice (by simp; omega) as ⟨l1, e1⟩
  have n1 := len_of e1
  step with fixed_body l1 m.to_slice (by simp at n1 ⊢; omega) as ⟨l2, e2⟩
  have n2 := len_of e2
  step with number_body l2 ν (by simp at n1 n2 ⊢; omega) as ⟨l3, e3⟩
  have n3 := len_of e3
  step with toFlow _ k 5#usize l3 (by decide) (by simp [le] at n1 n2 n3 ⊢; omega) as ⟨r, hr⟩
  replace hr := hr "nonce" (by decide)
  rw [rules_val, e3, e2, e1, to_slice_val, to_slice_val] at hr
  replace hr : Mldsa.Gives r (nonceFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val) 0 := hr
  step with zero32 as ⟨o, lo⟩
  step with zero8 as ⟨u, ld⟩
  rw [nonce_len] at lo ld
  step with hash_uniform_spec r hr o.slice (lo ▸ h) as ⟨t, y, hy, g⟩
  rw [lo] at g
  step with hash_small_spec t g 3#u32 u.slice (by decide) as ⟨t', z, hz, _⟩
  obtain ⟨ly, hy⟩ := nats_iff.1 hy
  obtain ⟨lz, hz⟩ := nats_iff.1 hz
  simp only [realOracles]
  generalize nonceFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val = f at *
  have v (j : Fin (5 * 256)) : (nonceOfFlow f j).val = 8 * Rule.modq.kept f 0 j + (f (Rule.modq.place f 0 1280 + j)).val % 8 :=
    ZMod.val_cast_of_lt (by have : Rule.modq.kept f 0 j < q := h.lt j.isLt; omega)
  refine ⟨nats_iff.2 ⟨ly.trans lo, fun j => ?_⟩, below_iff.2 ⟨lz.trans ld, fun j => ?_⟩⟩
  · rw [v]; exact (hy ⟨j, lo ▸ j.isLt⟩).trans (by dsimp only; omega)
  · refine (hz ⟨j, ld ▸ j.isLt⟩).trans ?_
    rw [Nunatak.dither, ZMod.val_natCast, v]
    show _ % 8 = _; dsimp only; omega
theorem attempt_body (ν a : U32) (f : Flow) (ef : f = attemptFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val a.val)
    (h : maskRule.Serves f 0 1280) (h' : mask'Rule.Serves f (maskRule.place f 0 1280) 1536) :
    @oracle.attempt_piece (samplers kem) k d m ν a ⦃ r => IsMasks r.1.val r.2.1.val r.2.2.val (attemptOfFlow f) ⦄ := by
  have big := usize_big
  unfold oracle.attempt_piece oracle.prf params.MASK_LOW params.MASK_VALUES params.MASK2_LOW params.MASK2_VALUES
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, small_eq, range_eq]
  step with fixed_body (alloc.vec.Vec.new U8) d.to_slice (by simp; omega) as ⟨l1, e1⟩
  have n1 := len_of e1
  step with fixed_body l1 m.to_slice (by simp at n1 ⊢; omega) as ⟨l2, e2⟩
  have n2 := len_of e2
  step with number_body l2 ν (by simp at n1 n2 ⊢; omega) as ⟨l3, e3⟩
  have n3 := len_of e3
  step with number_body l3 a (by simp [le] at n1 n2 n3 ⊢; omega) as ⟨l4, e4⟩
  have n4 := len_of e4
  step with toFlow _ k 7#usize l4 (by decide) (by simp [le] at n1 n2 n3 n4 ⊢; omega) as ⟨r, hr⟩
  replace hr := hr "attempt" (by decide)
  rw [rules_val, e4, e3, e2, e1, to_slice_val, to_slice_val] at hr
  replace hr : Mldsa.Gives r f 0 := ef ▸ hr
  step with zero_vec' as ⟨b, la⟩
  step with zero_vec' as ⟨c, lb⟩
  step with zero8 as ⟨u, ld⟩
  rw [nonce_len] at la; rw [commit_len] at lb ld
  step with hash_range_spec r hr (-126)#i32 252#u32 255#u32 b.slice (by decide) (la ▸ h) as ⟨t, x, hx, g⟩
  rw [la] at g
  step with hash_range_spec t g (-9)#i32 18#u32 31#u32 c.slice (by decide) (lb ▸ h') as ⟨t', y, hy, g'⟩
  rw [lb] at g'
  step with hash_small_spec t' g' 4#u32 u.slice (by decide) as ⟨t'', z, hz, _⟩
  obtain ⟨lx, hx⟩ := ints_iff.1 hx
  obtain ⟨ly, hy⟩ := ints_iff.1 hy
  obtain ⟨lz, hz⟩ := nats_iff.1 hz
  refine ⟨ints_iff.2 ⟨lx.trans la, fun j => ?_⟩, ints_iff.2 ⟨ly.trans lb, fun j => ?_⟩, nats_iff.2 ⟨lz.trans ld, fun j => ?_⟩⟩
  · refine (hx ⟨j, la ▸ j.isLt⟩).trans ?_
    have : maskRule.kept f 0 j < 252 := h.lt j.isLt
    show -126 + (maskRule.kept f 0 j : ℤ) = ((maskRule.kept f 0 j % 252 : ℕ) : ℤ) - 126
    omega
  · refine (hy ⟨j, lb ▸ j.isLt⟩).trans ?_
    have : mask'Rule.kept f (maskRule.place f 0 1280) j < 18 := h'.lt j.isLt
    show -9 + (mask'Rule.kept f (maskRule.place f 0 1280) j : ℤ) = ((mask'Rule.kept f (maskRule.place f 0 1280) j % 18 : ℕ) : ℤ) - 9
    omega
  · exact hz ⟨j, ld ▸ j.isLt⟩
theorem place_lt (p : Sessions.Poly) : place p < 11 := by rcases p with p | p <;> (have := p.isLt; simp only [place]; omega)
theorem lasting_body (v w : U32) (f : Flow) (ef : f = lastingFlow (bytes k.val) (bytes d.val) v.val w.val)
    (h : Rule.modq.Serves f 0 50688) : @oracle.lasting (samplers kem) k d v w ⦃ r =>
      IsRows r.1.val (fun p r j => Rule.modq.kept f 0 (2816 * r + 256 * place p + j)) ∧
      IsLasting r.2.val fun p j r => Rule.modq.kept f 0 (25344 + 9 * (256 * place p + j) + r) ⦄ := by
  have big := usize_big
  unfold oracle.lasting oracle.lasting_loop params.KEY_POLYS nunatak.params.TAG_ROWS
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uniform_eq]
  step with fixed_body (alloc.vec.Vec.new U8) d.to_slice (by simp; omega) as ⟨l1, e1⟩
  have n1 := len_of e1
  step with number_body l1 w (by simp at n1 ⊢; omega) as ⟨l2, e2⟩
  have n2 := len_of e2
  step with toFlow _ k 7#usize l2 (by decide) (by simp [le] at n1 n2 ⊢; omega) as ⟨r, hr⟩
  replace hr := hr "tag-key" (by decide)
  rw [e2, e1, to_slice_val] at hr
  replace hr : Mldsa.Gives r f 0 := ef ▸ hr
  step with Nunatak.tag_columns as ⟨c, ec⟩
  step as ⟨n, en⟩
  step with zero32 as ⟨o, lo⟩
  have lo : o.slice.val.length = 25344 := by rw [lo, en, ec]
  step with hash_uniform_spec r hr o.slice (lo ▸ h.mono (by norm_num)) as ⟨t, y, hy, g⟩
  rw [lo] at g
  obtain ⟨ly, hy⟩ := nats_iff.1 hy
  step as ⟨n1, _⟩
  step as ⟨n2, en2⟩
  have masks : loop (fun x : Span × mldsa.keccak.Stream × alloc.vec.Vec RustTag =>
      @oracle.lasting_loop.body (samplers kem) x.1 x.2.1 x.2.2) (⟨0#usize, n2⟩, t, alloc.vec.Vec.with_capacity _ n1) ⦃ z =>
      z.val.length = 2816 ∧ ∀ u < 2816, IsTag z.val[u]! fun r => Rule.modq.kept f 0 (25344 + 9 * u + r) ⦄ := by
    refine index_loop _ (fun j (x : mldsa.keccak.Stream × alloc.vec.Vec RustTag) => x.2.val.length = j ∧
      (∀ u < j, IsTag x.2.val[u]! fun r => Rule.modq.kept f 0 (25344 + 9 * u + r)) ∧
      Mldsa.Gives x.1 f (Rule.modq.place f 0 (25344 + 9 * j))) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], fun u hu => by simp at hu, g⟩ ?_ ?_
    · rintro j it it' ⟨s, x⟩ hj e ⟨lx, a, g⟩
      have hj : j.val < 2816 := by omega
      simp only [oracle.lasting_loop.body, e, bind_tc_ok]
      step with draw_mask_body kem s g (h.mono (by omega)) as ⟨b, s', hb, g'⟩
      step as ⟨x', ex⟩
      have lx : x.val.length = j.val := lx
      refine ⟨_, rfl, by rw [ex]; simp [lx], fun u hu => ?_, g'⟩
      rw [ex]
      by_cases c : u < j.val
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getElem!_eq_getElem?_getD]; exact a u c
      · obtain rfl : u = j.val := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), lx, Nat.sub_self]
        exact hb
    · rintro it it' ⟨s, x⟩ e ⟨lx, a, _⟩
      simp only [oracle.lasting_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lx.trans en2, fun u hu => a u (by omega)⟩
  step with masks as ⟨z, lz, hz⟩
  refine ⟨⟨ly.trans lo, fun p r j => ?_⟩, lz, fun p j => ?_⟩
  · have := place_lt p; have := r.isLt; have := j.isLt
    rw [val_modq h (by omega)]
    exact hy ⟨_, by rw [lo]; omega⟩
  · have := place_lt p; have := j.isLt
    exact hz _ (by omega)
theorem mask_body (w64 : Words64) (i : Slice U8) (p w : U32) (hi : Brief i)
    (h : Rule.modq.Serves (maskFlow (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val) 0 9) :
    @oracle.item_mask (samplers kem) k d m i p w ⦃ r =>
      IsTag r (realOracles.mask (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val) ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, w64]
  have hi : i.val.length < 2 ^ 60 := hi
  unfold oracle.item_mask oracle.prf
  simp only [Std.lift, bind_tc_ok]
  step with fixed_body (alloc.vec.Vec.new U8) d.to_slice (by simp; omega) as ⟨l1, e1⟩
  have n1 := len_of e1
  step with fixed_body l1 m.to_slice (by simp at n1 ⊢; omega) as ⟨l2, e2⟩
  have n2 := len_of e2
  step with string_body l2 i (by simp at n1 n2 ⊢; omega) as ⟨l3, e3⟩
  have n3 := len_of e3
  step with number_body l3 p (by simp [le] at n1 n2 n3 ⊢; omega) as ⟨l4, e4⟩
  have n4 := len_of e4
  step with number_body l4 w (by simp [le] at n1 n2 n3 n4 ⊢; omega) as ⟨l5, e5⟩
  have n5 := len_of e5
  step with toFlow _ k 8#usize l5 (by decide) (by simp [le] at n1 n2 n3 n4 n5 ⊢; omega) as ⟨r, hr⟩
  replace hr := hr "tag-mask" (by decide)
  have el : bytes l5.val = bytes d.val ++ bytes m.val ++ str8 (bytes i.val) ++ le 4 p.val ++ le 4 w.val := by
    rw [e5, e4, e3, e2, e1, to_slice_val, to_slice_val, str8, bytes_length]; simp
  rw [rules_val, el] at hr
  step with draw_mask_body kem (a := 0) r hr h as ⟨b, s', hb, _⟩
  simp only [Nat.zero_add] at hb
  exact hb

theorem bodies : Bodies kem :=
  ⟨rules_val, prf_at_body, fun _ _ _ => ⟨rfl, rfl⟩, derive_body, view_at_body, mac_body, coin_point_body kem, nonce_body kem,
    fun k d m ν a => attempt_body kem k d m ν a _ rfl, fun k d v w => lasting_body kem k d v w _ rfl,
    fun k d m i p w w64 => mask_body kem k d m w64 i p w⟩
theorem some {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ a => P a ⦄) : r ⦃ _ => True ⦄ := spec_mono h fun _ _ => trivial
end Refine.Stateless.Body
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result Body
theorem joins : Joins := fun kem => ⟨bodies kem, fun w64 h =>
  ⟨@Runs.mk (made kem) realOracles mac_body (fun k d m ν => nonce_body kem k d m ν (h.nonce _ _ _ _))
    (fun k d m ν a => attempt_body kem k d m ν a _ rfl (h.attempt _ _ _ _ _).1 (h.attempt _ _ _ _ _).2)
    (fun k d v w => lasting_body kem k d v w _ rfl (h.lasting _ _ _ _))
    (fun k d m i p w hi => mask_body kem k d m w64 i p w hi (h.mask _ _ _ _ _ _))
    (fun p x hp hx => some (view_at_body _ p x hp hx)) (fun k p x hp hx => some (derive_body k p x hp hx))
    (fun k p x hp hx => spec_mono (prf_body k p x hp hx) fun _ g => ⟨_, g⟩),
  @Draws.mk (made kem) realStreams
    (fun p x hp hx => spec_mono (view_at_body _ p x hp hx) fun _ e => e.trans (rules_val ▸ Nunatak.read_ofFn _ 64))
    prf_body ⟨fun v p x hp hx => some (view_at_body v p x hp hx),
      fun c => (h.coin _).elim fun a ha => some (coin_point_body kem c a ha), (spec_ok _).2 trivial⟩
    (fun s d n => spec_mono (Nunatak.coins.oracleWords s d n) fun _ g => by simpa using congrArg List.length g)
    (fun s _ _ v hs hv => Nunatak.hash_uniform_spec s hs v hv) (fun k x _ _ => h.dealing k x)⟩⟩
end Refine.Stateless
