import Refine.Pingo.Proof.Steps.Answer.Respond
import Refine.Pingo.Proof.Locks
/-! # Answer: the parts toward the keys of the keepers -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family}
namespace An
abbrev Parts := zeroize.Zeroizing (alloc.vec.Vec field.Fe)
/-- The list holds the values g 0, …, g (n - 1). -/
def Each (l : List field.Fe) (n : ℕ) (g : ℕ → F) : Prop := l.length = n ∧ ∀ m < n, Is l[m]! (g m)
theorem Each.of {l v} (h : Holds l v) : Each l v.length (v[·]!) :=
  ⟨h.length, fun m hm => by rw [getElem!_pos l m (h.length ▸ hm)]; exact h.get m _⟩
theorem Each.get {l n g} (h : Each l n g) (m : ℕ) (hm : m < l.length) : Is l[m] (g m) := by rw [Nm.bang_eq]; exact h.2 m (h.1 ▸ hm)
theorem Each.snoc {l n g x} (h : Each l n g) (hx : Is x (g n)) : Each (l ++ [x]) (n + 1) g :=
  ⟨by simp [h.1], fun m hm => by
    have := h.1
    rw [getElem!_pos _ _ (by simp; omega)]
    rcases Nat.lt_or_ge m n with lt | ge
    · rw [List.getElem_append_left (by omega)]; exact h.get m _
    · obtain rfl : m = n := by omega
      rw [List.getElem_append_right (by omega)]; simpa [this] using hx⟩

theorem first_body (delta locks weight n kv bv d w) (hk : Each locks.keys.val n kv) (hb : Each locks.blinds.val n bv) (hd : Is delta d)
    (hw : Is weight w) (hn : n ≤ 17) (i : Usize) (hi : i.val < n) (z : Parts) (h : Each z.val.val i.val fun m => w * (kv m + bv m * d))
    {β : Type} (k : alloc.vec.Vec field.Fe → Result β) (Q : β → Prop)
    (hq : ∀ v, Each v.val (i.val + 1) (fun m => w * (kv m + bv m * d)) → k v ⦃ Q ⦄) :
    (do let f ← (locks : seeds.Locks).keys.index_usize i
        let f1 ← locks.blinds.index_usize i
        let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 delta
        let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
        let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f3
        let v1 ← alloc.vec.Vec.push z.val f4
        k v1) ⦃ Q ⦄ := by
  have := hk.1
  have := hb.1
  have := h.1
  have := @usize_big
  step as ⟨f, hf⟩
  step as ⟨f1, hf1⟩
  step with mul_spec f1 delta as ⟨f2, h2⟩
  have k1 := hf ▸ hk.get i.val (by omega)
  step with add_spec f f2 k1.1 h2.1 as ⟨f3, h3⟩
  step with mul_spec weight f3 as ⟨f4, h4⟩
  step as ⟨v, hv⟩
  refine hq v (hv ▸ h.snoc ?_)
  rwa [hw.2, h3.2, k1.2, h2.2, hd.2, hf1, (hb.get i.val (by omega)).2] at h4
theorem first_loop (delta locks weight kv bv d w) (n : Usize) (hk : Each locks.keys.val n.val kv) (hb : Each locks.blinds.val n.val bv)
    (hd : Is delta d) (hw : Is weight w) (hn : n.val ≤ 17) (z : Parts) (hz : z.val.val = []) :
    session.Pool.answer_loop0 ⟨0#usize, n⟩ delta locks weight z ⦃ r => Each r.val.val n.val fun m => w * (kv m + bv m * d) ⦄ ∧
    session.Pool.answer_loop3 ⟨0#usize, n⟩ delta locks weight z ⦃ l r => l = locks ∧ Each r.val.val n.val fun m => w * (kv m + bv m * d) ⦄ := by
  constructor
  · unfold session.Pool.answer_loop0
    refine index_loop _ (fun i (r : Parts) => Each r.val.val i fun m => w * (kv m + bv m * d)) _ _ _ _ (by simp) ⟨by simp [hz], by simp⟩ ?_ ?_
    · intro i it it' r hi e h
      simp only [session.Pool.answer_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_slice_index]
      exact first_body delta locks weight _ kv bv d w hk hb hd hw hn i hi r h _ _ fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
    · intro it it' r e h
      simp only [session.Pool.answer_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  · unfold session.Pool.answer_loop3
    refine index_loop _ (fun i (r : Parts) => Each r.val.val i fun m => w * (kv m + bv m * d)) _ _ _ _ (by simp) ⟨by simp [hz], by simp⟩ ?_ ?_
    · intro i it it' r hi e h
      simp only [session.Pool.answer_loop3.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_slice_index]
      exact first_body delta locks weight _ kv bv d w hk hb hd hw hn i hi r h _ _ fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
    · intro it it' r e h
      simp only [session.Pool.answer_loop3.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, h⟩
theorem pad_loop (i other n : Usize) (z : Parts) (g) (h : Each z.val.val n.val g) (s f) (hs : Gives s f 0) :
    session.Pool.answer_loop1_loop0 ⟨0#usize, n⟩ i z other s ⦃ r =>
      Each r.val.val n.val fun m => g m + if other > i then drawF f (32 * m) else -drawF f (32 * m) ⦄ := by
  unfold session.Pool.answer_loop1_loop0
  refine index_loop _ (fun k (y : Parts × mldsa.keccak.Stream) => Gives y.2 f (32 * k) ∧
    Each y.1.val.val n.val fun m => if m < k then g m + if other > i then drawF f (32 * m) else -drawF f (32 * m) else g m) _ _ _ _ (by simp)
    ⟨hs, by simpa using h⟩ ?_ ?_
  · rintro k it it' ⟨r, s⟩ hk e ⟨h1, h2⟩
    have l := h2.1
    dsimp only at h1 h2 l
    simp only [session.Pool.answer_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with field_spec s h1 as ⟨pad, s1, p1, p2⟩
    have old := h2.get k.val (by omega)
    rw [if_neg (lt_irrefl _)] at old
    have one : (if other > i then do
          let f1 ← r.val.index_usize k
          field.Fe.Insts.CoreOpsArithAddFeFe.add f1 pad
        else do
          let f1 ← r.val.index_usize k
          field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 pad) ⦃ y => Is y (g k.val + if other > i then drawF f (32 * k.val) else -drawF f (32 * k.val)) ⦄ := by
      split
      · step as ⟨u, hu⟩
        refine spec_mono (add_spec u pad (hu ▸ old.1) p1.1) fun y hy => ?_
        rwa [hu, old.2, p1.2] at hy
      · step as ⟨u, hu⟩
        refine spec_mono (sub_spec u pad (hu ▸ old.1) p1.1) fun y hy => ?_
        rwa [hu, old.2, p1.2, sub_eq_add_neg] at hy
    step with one as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, p2, by simp [hb, l], fun m hm => ?_⟩
    dsimp only
    rw [hb, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by omega)]
    have := h2.2 m hm
    beta_reduce at this
    by_cases q : m = k.val
    · subst q; rw [if_pos rfl, if_pos (Nat.lt_succ_self _)]; exact hy
    · rw [if_neg (by omega)]
      by_cases q2 : m < k.val
      · rw [if_pos q2] at this; rwa [if_pos (show m < k.val + 1 by omega)]
      · rw [if_neg q2] at this; rwa [if_neg (show ¬ m < k.val + 1 by omega)]
  · rintro it it' ⟨r, s⟩ e ⟨-, h2⟩
    simp only [session.Pool.answer_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2.1, fun m hm => by have := h2.2 m hm; beta_reduce at this ⊢; rwa [if_pos hm] at this⟩
theorem encode_loop (hw : Words64) (n : Usize) (hn : n.val ≤ 17) (z : Parts) (g) (h : Each z.val.val n.val g) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    session.Pool.answer_loop2 ⟨0#usize, n⟩ z out ⦃ r => bytes r.val = (List.range n.val).flatMap fun m => putF (g m) ⦄ := by
  have := hw.max
  unfold session.Pool.answer_loop2
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.length = 32 * k ∧ bytes y.val = (List.range k).flatMap fun m => putF (g m)) _ _ _ _
    (by simp) (by simp [ho]) ?_ ?_
  · rintro k it it' y hk e ⟨h1, h2⟩
    have l := h.1
    simp only [session.Pool.answer_loop2.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
    step as ⟨u, hu⟩
    have := hu ▸ h.get k.val (by omega)
    step with encode_spec u this.1 as ⟨a, ha⟩
    step as ⟨y1, hy⟩
    exact ⟨_, rfl, by simp [hy]; scalar_tac, by rw [hy, bytes_append, h2, to_slice_val, ha, this.2, List.range_succ]; simp⟩
  · rintro it it' y e ⟨-, h2⟩
    simp only [session.Pool.answer_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2⟩

variable [X : Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c
theorem pads_loop (vw : Digest) (keepers : Slice Usize) (z : Parts) (g) (h : Each z.val.val keepers.len.val g) :
    session.Pool.answer_loop1 ⟨0#usize, key.group.val.d.row.t⟩ key.group key.set key.place key.seeds key.pairs key.turns vw keepers z ⦃ r =>
      Each r.val.val keepers.len.val fun m => g m +
        Seeds.pads Finset.univ (across K.j fun p => drawF (K.ofPair "pingo/pad" (bytes vw.val) p) (32 * m)) K.j ⦄ := by
  have hT := c.isKey.row.1.1.T
  have pl := c.isKey.set.2
  unfold session.Pool.answer_loop1
  let t (m a : ℕ) : F := if h : a < Γ.row.T then signed K.j (fun p => drawF (K.ofPair "pingo/pad" (bytes vw.val) p) (32 * m)) ⟨a, h⟩ else 0
  refine index_loop _ (fun n (r : Parts) => Each r.val.val keepers.len.val fun m => g m + ∑ a ∈ Finset.range n, t m a) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · intro x it it' r hx e h
    have hx : x.val < Γ.row.T := hT ▸ hx
    simp only [session.Pool.answer_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index]
    simp only [Finset.sum_range_succ, ← add_assoc]
    split
    · rename_i ne
      have ne : x.val ≠ key.place.val := fun q => by simp [UScalar.eq_of_val_eq q] at ne
      refine pair_stream c _ (by simp) ⟨x.val, hx⟩ x rfl vw _ _ fun s hs => ?_
      step with pad_loop key.place x keepers.len r _ h s _ hs as ⟨r1, h1⟩
      refine ⟨_, rfl, h1.1, fun m hm => ?_⟩
      have := h1.2 m hm
      have te : t m x.val = if x > key.place then drawF (K.ofPair "pingo/pad" (bytes vw.val) ⟨x.val, hx⟩) (32 * m)
          else -drawF (K.ofPair "pingo/pad" (bytes vw.val) ⟨x.val, hx⟩) (32 * m) := by
        simp only [t, dif_pos hx, signed, Fin.lt_def, ← pl]
        by_cases up : x > key.place
        · rw [if_pos up, if_pos (show key.place.val < x.val from up)]
        · have up' : ¬ key.place.val < x.val := up
          rw [if_neg up, if_neg up', if_pos (by omega)]
      beta_reduce at this ⊢
      rwa [te]
    · rename_i eq
      have eq : x.val = key.place.val := by simpa using eq
      refine (spec_ok _).2 ⟨_, rfl, h.1, fun m hm => ?_⟩
      have te : t m x.val = 0 := by
        simp only [t, dif_pos hx, signed, Fin.lt_def, ← pl]
        rw [if_neg (by omega), if_neg (by omega)]
      beta_reduce
      rw [te, add_zero]
      exact h.2 m hm
  · intro it it' r e h
    simp only [session.Pool.answer_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h.1, fun m hm => ?_⟩
    have := h.2 m hm
    beta_reduce at this
    rw [hT, Finset.sum_range] at this
    simpa only [pads_eq, t, Fin.is_lt, dif_pos] using this

end An

end Refine.Pingo
