import Refine.GlazeSamples.Proof.Load.Read
import Refine.GlazeLasting.Proof.Store.Returns
/-! # Writing a store -/
noncomputable section
namespace Refine.GlazeSamples.Load
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_samples Classical
open Common (Bytes)
open GlazeLasting (AreZ Arith.Laws packZ packZ_length)
open GlazeLasting.Store (tag flat_len sec_deref zero_deref zero_deref_mut zero_new)
open Store (record owner size raised)

theorem raised_length (half) (v : List ℤ) : (raised half v).length = 2 * v.length := flat_len _ _ (by simp)
theorem long_length {s : Side} (h : s.Ok) : (s.long.flatMap fun x : ℤ => le 3 (x % 2 ^ 24).toNat).length = 599040 := by rw [flat_len (w := 3) _ _ (by simp), h.1]
theorem side_length {s : Side} (h : s.Ok) : (Store.Side.bytes s).length = 734208 := by rw [Store.Side.bytes, List.length_append, long_length h, packZ_length, h.2.2]
def both (p : Partner) : Bytes := Store.Side.bytes p.tags ++ raised 1024 p.digits ++ Store.Side.bytes p.keys
theorem le_take (k n : ℕ) (h : k ≤ 4) : (le 4 n).take k = le k (n % 256 ^ k) := by
  interval_cases k <;> simp [le, List.range_succ, Fin.ext_iff, Fin.ofNat] <;> omega
theorem low_bytes (x : I32) (k : ℕ) (h : k ≤ 4) : (bytes (core.num.U32.to_le_bytes (IScalar.hcast .U32 x)).val).take k = le k (x.val % 256 ^ k).toNat := by
  rw [u32_to_le, le_take _ _ h, IScalar.hcast_val_eq]
  congr 1
  simp only [UScalarTy.U32_numBits_eq]
  interval_cases k <;> omega
theorem put_long (x : Slice I32) (out : alloc.vec.Vec U8) (h : out.val.length + 3 * x.val.length ≤ 2 ^ 30) :
    store.put_loop ⟨0#usize, x.len⟩ x out ⦃ r => bytes r.val = bytes out.val ++ (x.val.map (·.val)).flatMap fun y : ℤ => le 3 (y % 2 ^ 24).toNat ⦄ := by
  have := usize_big
  unfold store.put_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = out.val.length + 3 * k ∧
    bytes o.val = bytes out.val ++ ((x.val.take k).map (·.val)).flatMap fun y : ℤ => le 3 (y % 2 ^ 24).toNat) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' o hc e ⟨lo, I⟩
    have hc : c.val < x.val.length := by simpa using hc
    simp only [store.put_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = 3 := by simpa using ls
    refine spec_bind (extend_spec _ _ (by omega)) fun a ha => (spec_ok _).2 ⟨_, rfl, by rw [ha, List.length_append]; omega, ?_⟩
    rw [ha, bytes_append, I, hs, List.take_succ_eq_append_getElem hc, List.map_append, List.flatMap_append, List.append_assoc, ← hy]
    have := low_bytes y 3 (by norm_num)
    simp only [bytes_take, List.slice, List.drop_zero, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Array.val_to_slice, Nat.sub_zero] at this ⊢
    exact congrArg _ (congrArg _ this)
  · intro it it' o e ⟨_, I⟩
    simp only [store.put_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using I⟩
theorem put_spec [Arith.Laws] (x : Slice I32) (z : Slice glaze_lasting.zq.Zq) (out : alloc.vec.Vec U8) {s : Side} (ok : s.Ok) (hx : x.val.map (·.val) = s.long)
    (hz : AreZ z.val s.joined) (h : out.val.length ≤ 2 ^ 29) : store.put x z out ⦃ r => bytes r.val = bytes out.val ++ Store.Side.bytes s ⦄ := by
  have := usize_big
  have lx : x.val.length = 199680 := by rw [← ok.1, ← hx, List.length_map]
  have lz := hz.length; have := ok.2.2
  unfold store.put
  refine spec_bind (put_long x out (by omega)) fun a ha => ?_
  have la : a.val.length = out.val.length + 599040 := by rw [← bytes_length, ha, hx, List.length_append, long_length ok, bytes_length]
  refine spec_mono (GlazeLasting.Arith.pack_spec _ _ hz (by simp; omega)) fun r hr => ?_
  rw [hr, ha, hx, Store.Side.bytes, List.append_assoc]
theorem put_small_spec (x : Slice I32) (bits : Usize) (out : alloc.vec.Vec U8) {half : ℕ} (hb : bits.val = 9 ∧ half = 256 ∨ bits.val = 11 ∧ half = 1024)
    (hx : ∀ y ∈ x.val, -(half : ℤ) ≤ y.val ∧ y.val < half) (h : out.val.length + 2 * x.val.length ≤ 2 ^ 30) :
    store.put_small x bits out ⦃ r => bytes r.val = bytes out.val ++ raised half (x.val.map (·.val)) ⦄ := by
  have := usize_big
  unfold store.put_small store.put_small_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = out.val.length + 2 * k ∧
    bytes o.val = bytes out.val ++ raised half ((x.val.take k).map (·.val))) _ _ _ _ (by simp) (by simp [raised]) ?_ ?_
  · intro c it it' o hc e ⟨lo, I⟩
    have hc : c.val < x.val.length := by simpa using hc
    simp only [store.put_small_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    have ry := hx y (hy ▸ List.getElem_mem _)
    have : 1 ≤ bits.val ∧ bits.val ≤ 11 := by omega
    step as ⟨b, eb⟩
    step as ⟨p, ep⟩
    have ep : p.val = half := by
      rw [ep, eb]; rcases hb with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rw [a] <;> simp [I32.size, I32.numBits] <;> decide
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = 2 := by simpa using ls
    refine spec_bind (extend_spec _ _ (by omega)) fun a ha => (spec_ok _).2 ⟨_, rfl, by rw [ha, List.length_append]; omega, ?_⟩
    rw [ha, bytes_append, I, hs, List.take_succ_eq_append_getElem hc, List.map_append, raised, raised, List.flatMap_append, List.append_assoc, ← hy]
    have := low_bytes (core.num.I32.wrapping_add y p) 2 (by norm_num)
    have w : (core.num.I32.wrapping_add y p).val = y.val + half := by
      rw [core.num.I32.wrapping_add_val_eq, ep, Int.bmod_def]; push_cast; split_ifs <;> omega
    rw [w, Int.emod_eq_of_lt (by omega) (by omega)] at this
    simp only [bytes_take, List.slice, List.drop_zero, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Array.val_to_slice, Nat.sub_zero] at this ⊢
    exact congrArg _ (congrArg _ this)
  · intro it it' o e ⟨_, I⟩
    simp only [store.put_small_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using I⟩
theorem write_spec [Arith.Laws] {s σ} (h : IsStore s σ) : s.write ⦃ r => bytes r.1.val.val = σ.listed ∧ bytes r.2.val = σ.record 0 ⦄ := by
  have := usize_big
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.fine.counts
  have p1 := h.fine.partners
  have lp := h.provers.length_eq; have lv := h.verifiers.length_eq; have lx := h.share.length; have ls := h.fine.share
  obtain ⟨k1, k2, k3, k4⟩ := h.strings
  have lw : s.own.val.length = 9984 := by rw [← h.fine.own.1, ← h.own, List.length_map]
  unfold store.Store.write
  simp only [zero_new, zero_deref_mut, zero_deref, sec_deref, lift, bind_tc_ok, h.form]
  step as ⟨n, hn⟩
  have hn : n.val = σ.n := by simp at hn; omega
  step with size_spec n (by omega) (by omega) as ⟨z, _⟩
  step with owner_spec as ⟨o, ho⟩
  rw [k1, h.numbers.1, h.numbers.2, hn] at ho
  have lo : o.val.length = 72 := by rw [← bytes_length, ho, ← k1]; simp [owner]
  refine spec_bind (extend_spec _ _ (by simp <;> omega)) fun a ha => ?_
  have la : a.val.length = 72 := by simp [ha, lo]
  refine spec_bind (extend_spec _ _ (by simp <;> omega)) fun b hb => ?_
  have lb : b.val.length = 136 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => ?_
  have lc : c.val.length = 200 := by simp [hc, lb]
  refine spec_bind (GlazeLasting.Arith.pack_spec (v := σ.share) _ _ (by simpa using h.share) (by simp; omega)) fun d hd => ?_
  have ld : d.val.length = 2365640 := by rw [← bytes_length, hd]; simp [lc, ls]
  refine spec_bind (put_small_spec _ _ d (half := 256) (.inl ⟨by simp [store.OWN_BITS], rfl⟩) (fun y m => by
    have := h.fine.own.2 y.val (h.own ▸ List.mem_map_of_mem (by simpa using m)); simpa using this) (by simp; omega)) fun f hf => ?_
  rw [deref_val, h.own] at hf
  have lf : f.val.length = 2385608 := by rw [← bytes_length, hf, List.length_append, bytes_length, raised_length, h.fine.own.1, ld]
  step as ⟨m, hm⟩
  have lz : σ.partners.length = m.val := by omega
  unfold store.Store.write_loop
  refine spec_bind (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => o.val.val.length = 2385608 + 1468456 * k ∧ bytes o.val.val = bytes f.val ++ (σ.partners.take k).flatMap both)
    (fun o => o.val.val.length ≤ 2 ^ 30 ∧ bytes o.val.val = bytes f.val ++ σ.partners.flatMap both) _ _ _ (by simp) ⟨lf, by simp⟩ ?_ ?_) ?_
  · intro k it it' out hk e ⟨lo, I⟩
    simp only [store.Store.write_loop.body, e, bind_tc_ok, lift, zero_deref_mut, sec_deref]
    step as ⟨p, hp⟩
    step as ⟨v, hv⟩
    have ip : IsToward p σ.partners[k.val] := by rw [hp]; exact h.provers.get (i := k.val) (by omega) (by omega)
    have iv : IsOn v σ.partners[k.val] := by rw [hv]; exact h.verifiers.get (i := k.val) (by omega) (by omega)
    obtain ⟨t1, t2, t3⟩ := h.fine.parts _ (List.getElem_mem (show k.val < _ by omega))
    refine spec_bind (put_spec _ _ _ t1 (by simpa using ip.1) (by simpa using ip.2) (by omega)) fun x1 e1 => ?_
    have l1 : x1.val.length = out.val.val.length + 734208 := by rw [← bytes_length, e1, List.length_append, bytes_length, side_length t1]
    step with digit_spec as ⟨g, hg⟩
    have lg : v.digits.val.length = 20 := by rw [← t2.1, ← iv.1, List.length_map]
    refine spec_bind (put_small_spec _ _ x1 (half := 1024) (.inr ⟨hg, rfl⟩) (fun y m => by
      have := t2.2 y.val (iv.1 ▸ List.mem_map_of_mem (by simpa using m)); simpa using this) (by simp; omega)) fun x2 e2 => ?_
    rw [deref_val, iv.1] at e2
    have l2 : x2.val.length = x1.val.length + 40 := by rw [← bytes_length, e2, List.length_append, bytes_length, raised_length, t2.1]
    refine spec_bind (put_spec _ _ _ t3 (by simpa using iv.2.1) (by simpa using iv.2.2) (by omega)) fun x3 e3 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · show x3.val.length = _
      rw [← bytes_length, e3, List.length_append, bytes_length, side_length t3]; omega
    · show bytes x3.val = _
      rw [e3, e2, e1, I, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
      simp [both]
  · intro it it' out e ⟨lo, I⟩
    simp only [store.Store.write_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by omega, by rw [I, List.take_of_length_le lz.le]⟩
  intro out ⟨lo, I⟩
  refine spec_bind (tag_spec _ _ _ "glaze-samples/store" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun t ht => ?_
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun u hu => ?_
  step with record_spec h as ⟨r, hr⟩
  refine ⟨?_, hr⟩
  have body : bytes out.val.val = owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ raised 256 σ.own ++ σ.partners.flatMap both := by
    rw [I, hf, hd, hc, hb, ha]; simp [ho, k2, k3]
  rw [hu, bytes_append, Array.val_to_slice, ht, deref_val, body, k4]; rfl
end Refine.GlazeSamples.Load
