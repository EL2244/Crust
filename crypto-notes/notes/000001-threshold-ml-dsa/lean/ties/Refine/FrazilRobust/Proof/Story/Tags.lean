import Refine.FrazilRobust.Statement.Story
import Refine.FrazilRobust.Proof.Items.Source
import Refine.Frazil.Proof.Stock
import Refine.SeedEngine.Proof.Hash
/-! Tags, streams of pads and digests. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.SeedEngine.Proof (digest_spec oracle_spec prf_spec squeeze_array)
open Refine.Frazil.Proof (cast8 cast16)
open Common (Bytes)

/-- A loop whose turn i appends f of item i to what view reads of the state. -/
theorem append_loop' {σ β T α : Type} (view : σ → List α) (J : ℕ → σ → Prop) (l : List T) (f : T → List α) (n : Usize) (hn : n.val = l.length) (s : σ)
    (h0 : J 0 s) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop)
    (hs : ∀ (i : Usize) it it' x (h : i.val < l.length), nextOf it = ok (some i, it') → J i.val x →
      (view x).length + (f l[i.val]).length ≤ (view s).length + (l.flatMap f).length →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ view x' = view x ++ f l[i.val] ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → view x = view s ++ l.flatMap f → J l.length x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop _ (fun k x => view x ++ (l.drop k).flatMap f = view s ++ l.flatMap f ∧ J k x) _ _ _ _ (by simp) ⟨by simp, h0⟩ ?_ ?_
  · intro i it it' x hi e ⟨h, j⟩
    rw [hn] at hi
    rw [List.drop_eq_getElem_cons hi, List.flatMap_cons] at h
    have := congrArg List.length h
    refine spec_mono (hs i it it' x hi e j (by simp only [List.length_append] at this; omega)) ?_
    rintro _ ⟨x', rfl, a, b⟩
    exact ⟨_, rfl, by rw [a, List.append_assoc, h], b⟩
  · intro it it' x e ⟨h, j⟩
    exact hd it it' x e (by simpa [hn] using h) (hn ▸ j)
/-- The same for a vector of bytes. -/
theorem put_loop {T : Type} (l : List T) (f : T → Bytes) (n : Usize) (hn : n.val = l.length) (s : alloc.vec.Vec U8)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hs : ∀ (i : Usize) it it' x (h : i.val < l.length), nextOf it = ok (some i, it') →
      x.val.length + (f l[i.val]).length ≤ s.val.length + (l.flatMap f).length →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ bytes x'.val = bytes x.val ++ f l[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes r.val = bytes s.val ++ l.flatMap f ⦄ :=
  append_loop' (fun x : alloc.vec.Vec U8 => bytes x.val) (fun _ _ => True) l f n hn s trivial body _
    (fun i it it' x h e _ k => spec_mono (hs i it it' x h e (by simpa using k)) fun _ ⟨y, a, b⟩ => ⟨y, a, b, trivial⟩)
    fun it it' x e h _ => by rw [hd it it' x e]; exact (spec_ok _).2 ⟨x, rfl, h⟩
theorem low8 (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := (cast8 x).symm

theorem tag_spec (d : Digest) (i j : Usize) (kind : U8) (key : Slice U8) :
    story.tag d i j kind key ⦃ r => bytes r.val = tagOf (bytes d.val) i.val j.val kind.val (bytes key.val) ⦄ := by
  unfold story.tag
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (oracle_spec _ _ (by unfold Label; decide)) fun s hs => ?_
  step with squeeze_array s _ hs as ⟨u, y, h1, h2⟩
  rw [h1, tagOf, low8, low8, le_one]
  simp [joined, parts]
theorem pads_spec (layer : Array U8 32#usize) (kid d : Digest) (kind : U8) (i j l : Usize) : story.pads layer kid (d, kind, i) j l ⦃ r =>
    Mldsa.Gives r (padsOf (bytes layer.val) (bytes kid.val) (bytes d.val) kind.val i.val j.val l.val) 0 ⦄ := by
  unfold story.pads padsOf
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  split <;> rename_i c <;> simp only [bind_tc_ok] <;> refine spec_mono (prf_spec _ _ _ (by unfold Label; decide)) fun s hs => ?_
  · rw [min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), low8, low8, low8, le_one]
    simpa [joined, parts] using hs
  · rw [min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), low8, low8, low8, le_one]
    simpa [joined, parts] using hs
theorem over_eq (kind : U8) : story.over_p kind = ok (decide (OverP kind.val)) := by
  unfold story.over_p OverP story.KEEPERS story.MASK
  split <;> simp_all [UScalar.eq_equiv]
theorem one_shift (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  step as ⟨b, hb⟩
  rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  exact (Nat.pow_lt_pow_right one_lt_two h).trans_le (by simp [U32.size, U32.numBits])
theorem mask_spec (j l n : Usize) (hj : j.val < 32) (hl : l.val < 32) (hn : n.val < 2) :
    story.Quarrel.mask j l n ⦃ r => wish r = maskWish j.val l.val n.val ⦄ := by
  have := usize_big
  unfold story.Quarrel.mask maskWish wish
  split <;> simp only [bind_tc_ok, uncurry_apply_pair, lift]
  all_goals
    iterate 5 step
    step with one_shift j hj as ⟨x, hx⟩
    step with one_shift l hl as ⟨y, hy⟩
    simp only [UScalar.val_or, hx, hy]
    scalar_tac
theorem masks_spec (x : story.Quarrel) : story.Quarrel.masks x ⦃ r => bytes r.val = (feud x).masks ⦄ := by
  unfold story.Quarrel.masks
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by unfold Label; decide)) fun r hr => ?_
  rw [hr, Feud.masks, Feud.input, feud, low8]; simp [joined, parts]
theorem signed_spec (x : story.Quarrel) (kid : Digest) (j l i n : Usize) :
    story.Quarrel.digest x kid (j, l) i n ⦃ r => bytes r.val = (feud x).signedOn (bytes kid.val) j.val l.val i.val n.val ⦄ := by
  unfold story.Quarrel.digest
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_mono (digest_spec _ _ (by unfold Label; decide)) fun r hr => ?_
  rw [hr, Feud.signedOn, Feud.input, feud, low8, low8, low8, low8, ← cast16]; simp [joined, parts]

theorem tags : Tags := fun _ d kid i j l n kind => ⟨tag_spec d i j kind, fun layer => pads_spec layer kid d kind i j l, by simp [over_eq],
  mask_spec j l n, fun x => ⟨masks_spec x, by simp [story.Quarrel.seen], signed_spec x kid j l i n⟩⟩

end Refine.FrazilRobust.Proof
