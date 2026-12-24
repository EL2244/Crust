import Sylvanite.Proof.Impl.Pw.Exec
import Sylvanite.Proof.Impl.Pw.Strings
import Sylvanite.Gen.Pw.Hashing
/-! hashing.rs of code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {𝒪 : List Byte → Block} [Hashing 𝒪]

/-- `f` holds the label and these fields, in at most `n` bytes. -/
def Framed (f : hashing.Frame) (label : String) (fields : List Bytes) (n : ℕ) : Prop :=
  bV f.m = domain ++ frame label fields ∧ f.m.length ≤ n

theorem Framed.mono {f l fs n m} (h : Framed f l fs n) (hm : n ≤ m) : Framed f l fs m := ⟨h.1, h.2.trans hm⟩

theorem frame_snoc (l fs) (x : Bytes) : frame l (fs ++ [x]) = frame l fs ++ (len64 x.length ++ x) := by
  simp [frame]

private theorem put_raw (f : hashing.Frame) (s : Str) (h : f.m.length + s.length < 2 ^ 31) :
    hashing.Frame.put f s ⦃ f' => bV f'.m = bV f.m ++ (len64 s.length ++ sV s) ∧
      f'.m.length = f.m.length + 8 + s.length ⦄ := by
  unfold hashing.Frame.put
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨t, ht⟩
  have e : bytesV t.val = len64 s.length := by
    rw [ht, Array.val_to_slice, ha, bytesV_mk, le_u64, len64, if_pos (by omega)]
    congr 1; scalar_tac
  have hl : t.val.length = 8 := by rw [ht, Array.val_to_slice]; exact a.property
  step as ⟨v, hv⟩
  have : v.val.length + s.val.length ≤ Usize.max := by rw [hv]; simp; scalar_tac
  step as ⟨w, hw⟩
  simp [bV, hw, hv, e, hl]; omega

theorem frame_spec (s : Str) (label : String) (h : sV s = str label) (hl : s.length ≤ 32) :
    hashing.frame s ⦃ f => Framed f label [] 64 ⦄ := by
  unfold hashing.frame
  step as ⟨t, ht⟩
  step with to_vec_spec as ⟨v, hv⟩
  have e : bV v = domain := by rw [bV, hv, ht, Array.val_to_slice]; decide +kernel
  have el : v.length = 22 := (bytesV_len _).symm.trans (congrArg List.length e)
  apply WP.spec_mono (put_raw ⟨v⟩ s (by dsimp only; omega))
  rintro f ⟨h1, h2⟩
  have : s.length = (str label).length := by rw [← h, bytesV_len]
  exact ⟨by rw [h1, e, h, this]; simp [frame], by rw [h2]; dsimp only; omega⟩

@[step] theorem put_spec (f l fs n) (s : Str) (hf : Framed f l fs n) (h : n + s.length < 2 ^ 30) :
    hashing.Frame.put f s ⦃ f' => Framed f' l (fs ++ [sV s]) (n + 8 + s.length) ⦄ := by
  have := hf.2
  apply WP.spec_mono (put_raw f s (by omega))
  rintro f' ⟨h1, h2⟩
  exact ⟨by rw [h1, hf.1, frame_snoc, bytesV_len, List.append_assoc], by omega⟩

@[step] theorem put_all_spec (f l fs n) (s : Slice Buf) (hf : Framed f l fs n) (hn : n < 2 ^ 29)
    (h : s.length ≤ 4) (h' : ∀ v ∈ s.val, v.length < 2 ^ 24) :
    hashing.Frame.put_all f s ⦃ f' => Framed f' l (fs ++ bsV s.val) (n + 2 ^ 27) ⦄ := by
  unfold hashing.Frame.put_all hashing.Frame.put_all_loop
  apply loop.spec_decr_nat (fun (p : hashing.Frame × Usize) => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ Framed p.1 l (fs ++ bsV (s.val.take p.2.val)) (n + 2 ^ 25 * p.2.val))
  · rintro ⟨g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold hashing.Frame.put_all_loop.body
    dsimp only
    split
    · have hi : i.val < s.val.length := by scalar_tac
      step as ⟨v, hv⟩
      have hv' : v.val.length < 2 ^ 24 := h' v (hv ▸ List.getElem_mem hi)
      have hd : (alloc.vec.Vec.deref v).length = v.val.length := congrArg List.length (deref_val v)
      step with put_spec _ _ _ _ v.deref h2 (by scalar_tac) as ⟨g', hg⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, ← hv]
      have := hg.mono (m := n + 2 ^ 25 * (i.val + 1)) (by omega)
      rwa [sV, deref_val, List.append_assoc, bsV, ← List.map_singleton (f := bV), ← List.map_append] at this
    · have e : i.val = s.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [e, List.take_length] at h2
      exact h2.mono (by scalar_tac)
  · simpa using hf

private theorem squeeze_spec (h) (m : Bytes) (n : Usize) (hh : Hashing.Absorbing h m) (hn : n.val ≤ 136) :
    hashing.squeeze h n ⦃ v => bV v = first n.val (hashFn m) ∧ v.length = n.val ⦄ := by
  unfold hashing.squeeze
  step as ⟨o, ho, hl⟩
  step with Hashing.finish_spec _ _ hh as ⟨r, hr⟩
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  have hl' : o.slice.length = n.val := hl
  step with Hashing.squeeze_spec r m 0 o.slice hr (by omega) as ⟨r', s, _, hs⟩
  have : bytesV s.val = first n.val (hashFn m) := by rw [hs, hl']; rfl
  refine ⟨this, ?_⟩
  have := congrArg List.length this
  rw [bytesV_len, first, List.length_take, length_block_bytes] at this
  show s.val.length = _
  omega

@[step] theorem hash_spec (f l fs m) (n : Usize) (hf : Framed f l fs m) (_hm : m < 2 ^ 31) (h : n.val ≤ 136) :
    hashing.Frame.hash f n ⦃ v => bV v = hashV n.val l fs ∧ v.length = n.val ⦄ := by
  unfold hashing.Frame.hash
  step with Hashing.new_spec as ⟨a, ha⟩
  step with Hashing.absorb_spec _ _ _ ha as ⟨b, hb⟩
  rw [deref_val, List.nil_append, show bytesV f.m.val = _ from hf.1] at hb
  exact squeeze_spec _ _ _ hb h

private theorem block_spec (m : Str) (i : U64) :
    hashing.block m i ⦃ v => bV v = first 136 (hashFn (sV m ++ (len64 8 ++ le64 i.val))) ∧ v.length = 136 ⦄ := by
  unfold hashing.block
  step with Hashing.new_spec as ⟨a, ha⟩
  step with Hashing.absorb_spec _ _ _ ha as ⟨b, hb⟩
  step with Hashing.absorb_word_spec _ _ _ hb as ⟨c, hc⟩
  step with Hashing.absorb_word_spec _ _ _ hc as ⟨d, hd⟩
  have e : [] ++ bytesV m.val ++ Fips202.bytesOfLane (8#u64 : U64).bv ++ Fips202.bytesOfLane i.bv =
      sV m ++ (len64 8 ++ le64 i.val) := by
    simp [len64, le64]
  exact squeeze_spec _ _ 136#usize (e ▸ hd) (by simp)

private theorem stream_spec (m : Str) (n : Usize) (hn : n.val < 2 ^ 30) :
    hashing.stream m n ⦃ v => n.val ≤ v.length ∧ bV v =
      ((List.range ((n.val + 135) / 136)).map fun i => first 136 (hashFn (sV m ++ (len64 8 ++ le64 i)))).flatten ⦄ := by
  unfold hashing.stream
  step as ⟨k, hk⟩
  unfold hashing.stream_loop
  apply loop.spec_decr_nat (fun (p : Buf × U64) => n.val - p.1.length)
    (fun p => p.1.length = 136 * p.2.val ∧ p.1.length < n.val + 136 ∧ bV p.1 =
      ((List.range p.2.val).map fun i => first 136 (hashFn (sV m ++ (len64 8 ++ le64 i)))).flatten)
  · rintro ⟨o, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold hashing.stream_loop.body
    dsimp only
    split
    · step with block_spec as ⟨v, hv, hl⟩
      have : o.val.length + (alloc.vec.Vec.deref v).val.length ≤ Usize.max := by rw [deref_val]; scalar_tac
      step as ⟨o', ho⟩
      step as ⟨j, hj⟩
      have : o'.length = o.length + 136 := by
        simp only [alloc.vec.Vec.length, ho, deref_val, List.length_append] at *; omega
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.range_succ, List.map_append, List.flatten_append, ← h3]
      simp [bV, ho, ← hv]
    · simp only [WP.spec_ok]
      have : i.val = (n.val + 135) / 136 := by scalar_tac
      exact ⟨by scalar_tac, this ▸ h3⟩
  · simp [alloc.vec.Vec.with_capacity, bV]

@[step] theorem mask_spec (f l fs m) (d : Str) (hf : Framed f l fs m) (_hm : m < 2 ^ 31) (h : d.length < 2 ^ 30) :
    hashing.Frame.mask f d ⦃ v => bV v = maskV l fs (sV d) ∧ v.length = d.length ⦄ := by
  unfold hashing.Frame.mask
  step with stream_spec as ⟨v, h1, h2⟩
  apply WP.spec_mono (xor_spec d _ (by simpa [Slice.length] using h1))
  rintro r ⟨h3, h4⟩
  refine ⟨?_, h4⟩
  rw [h3, maskV, sV, sV, deref_val, show bytesV v.val = _ from h2, sV, deref_val, show bytesV f.m.val = _ from hf.1]
  simp [hashV, frame_snoc]

@[step] theorem input_spec (pw : Str) (h : Small pw.val) :
    hashing.input pw ⦃ v => bV v = hashV num(digestBytes) "input" [sV pw] ∧ v.length = num(digestBytes) ⦄ := by
  unfold hashing.input sylvanite_core.params.DIGEST_BYTES
  step as ⟨s, hs⟩
  step with frame_spec s "input" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨g, hg⟩
  exact hash_spec _ _ _ _ num(digestBytes)#usize hg (by scalar_tac) (by simp)

theorem tag_spec (role a b : Str) (r : String) (h : sV role = str r) :
    hashing.tag role a b ⦃ t => resV bV t = some (Pw.tag r (sV a) (sV b)) ∧ ∀ v, t = .Ok v → v.length ≤ 768 ⦄ := by
  unfold hashing.tag Pw.tag
  rw [← h]
  step as ⟨r1, t1, h1⟩
  split at h1
  · obtain ⟨rfl, p1, e1, l1⟩ := h1
    simp only [branch_ok, bind_tc_ok]
    step as ⟨r2, t2, h2⟩
    split at h2
    · obtain ⟨rfl, p2, e2, l2⟩ := h2
      simp only [branch_ok, bind_tc_ok]
      step as ⟨r3, t3, h3⟩
      split at h3
      · obtain ⟨rfl, p3, e3, l3⟩ := h3
        simp only [branch_ok, bind_tc_ok, WP.spec_ok, resV_ok, p1, p2, p3, e3, e2, e1]
        refine ⟨by simp [bV, Bind.bind, Except.bind, Except.pure], ?_⟩
        rintro v ⟨⟩
        have : (alloc.vec.Vec.new U8).length = 0 := rfl
        omega
      · obtain ⟨rfl, p3, -⟩ := h3
        simp [p1, p2, p3, errV, Bind.bind, Except.bind]
    · obtain ⟨rfl, p2, -⟩ := h2
      simp [p1, p2, errV, Bind.bind, Except.bind]
  · obtain ⟨rfl, p1, -⟩ := h1
    simp [p1, errV, Bind.bind, Except.bind]

end Sylvanite.Impl.Pw
