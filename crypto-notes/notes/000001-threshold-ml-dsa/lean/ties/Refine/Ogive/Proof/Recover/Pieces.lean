import Refine.Ogive.Proof.Recover.Record
/-! # The pieces of a box and their images -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen
open AllLive.Tie (word fqs)
open Rime.Tie (array_index slice_index)

omit X in
theorem or_xor_zero (d a b : U32) : d ||| (a ^^^ b) = 0#u32 ↔ d = 0#u32 ∧ a = b := by
  simp only [UScalar.eq_equiv, UScalar.val_or, UScalar.val_xor]
  show _ = 0 ↔ _ = 0 ∧ _
  rw [Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff]
theorem equal_row_spec (a b : Slice Poly) (d : U32) (l : Usize) (ha : l.val < a.val.length) (hb : l.val < b.val.length) :
    load.equal_loop0_loop0 ⟨0#usize, 256#usize⟩ a b d l ⦃ r =>
      r = 0#u32 ↔ d = 0#u32 ∧ ∀ j < 256, (a.val[l.val]!).val[j]! = (b.val[l.val]!).val[j]! ⦄ := by
  unfold load.equal_loop0_loop0
  refine index_loop _ (fun k (r : U32) => r = 0#u32 ↔ d = 0#u32 ∧ ∀ j < k, (a.val[l.val]!).val[j]! = (b.val[l.val]!).val[j]!) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < 256 := hj
    simp only [load.equal_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_index a l ha) fun u hu => spec_bind (array_index u j (by simpa using hj)) fun x hx =>
      spec_bind (slice_index b l hb) fun v hv => spec_bind (array_index v j (by simpa using hj)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [or_xor_zero, hr, hx, hy, hu, hv, Nat.forall_lt_succ_right (n := j.val), and_assoc]
  · intro it it' r e hr
    simp only [load.equal_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem equal_spec (a b : Slice Poly) {u w} (ha : IsImage a.val u) (hb : IsImage b.val w) : load.equal a b ⦃ r => (r = true ↔ u = w) ⦄ := by
  unfold load.equal load.equal_loop0
  refine spec_bind (Pₘ := fun r : U32 => r = 0#u32 ↔ ∀ l < 6, ∀ j < 256, (a.val[l]!).val[j]! = (b.val[l]!).val[j]!) ?_ fun d hd => ?_
  · refine index_loop _ (fun k (r : U32) => r = 0#u32 ↔ ∀ l < k, ∀ j < 256, (a.val[l]!).val[j]! = (b.val[l]!).val[j]!) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro l it it' r hl e hr
      have hl : l.val < a.val.length := by simpa using hl
      simp only [load.equal_loop0.body, e, bind_tc_ok]
      refine spec_bind (equal_row_spec a b r l hl (by rw [hb.1, ← ha.1]; exact hl)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h', hr, Nat.forall_lt_succ_right (n := l.val)]
    · intro it it' r e hr
      simp only [load.equal_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [show a.len.val = 6 by simp [ha.1]] at hr
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi, decide_eq_true_eq, hd, ← ha.2.2, ← hb.2.2]
  refine ⟨fun h => funext fun p => ?_, fun h l hl j hj => UScalar.eq_of_val_eq ?_⟩
  · have := p.isLt
    rw [fqs, fqs, word, word, h _ (by omega) _ (Nat.mod_lt _ (by norm_num))]
  · have e := congrArg ZMod.val (congrFun h ⟨256 * l + j, by omega⟩)
    rw [fqs, fqs, ZMod.val_natCast_of_lt ((red_word ha.1).1 ha.2.1 _ (by dsimp only; omega)),
      ZMod.val_natCast_of_lt ((red_word hb.1).1 hb.2.1 _ (by dsimp only; omega))] at e
    simpa only [word, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] using e
omit X in
theorem images_at {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {k : ℕ} (hk : k < l.length) :
    R l[k] m[k]! := by
  have := h.length_eq
  rw [getElem!_pos m k (by omega)]
  exact (List.forall₂_iff_get.1 h).2 k hk (by omega)
theorem IsGroup.mat {x g} (h : IsGroup x g) : IsMat x.a g.A := by
  obtain ⟨B, -, h⟩ := h.matrix.2
  exact ⟨B, h⟩
omit X in
theorem take_next {H : List ℕ} {k : ℕ} (hk : k < H.length) : H.take (k + 1) = H.take k ++ [H[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
theorem pieces_spec (hX : Computes φ) {x g} (h : IsGroup x g) (held : Slice U16) (seeds : Slice U8) {H : List ℕ} (hH : nats held.val = H)
    (hn : H.Nodup) (hs : H ⊆ g.τ.blocks) (hl : 32 * H.length ≤ seeds.val.length) : load.pieces x held seeds ⦃ v fine =>
      let drawn (U : ℕ) := piece φ g.τ (part (bytes seeds.val) (32 * H.idxOf U) 32) g.sid U
      (fine = true ↔ ∀ U ∈ H, ∃ y ∈ drawn U, image g.A y = g.images[g.τ.blocks.idxOf U]!) ∧
      (fine = true → List.Forall₂ (fun v U => IsVec 90 v ((drawn U).getD 0) ∧ ∀ p, |((drawn U).getD 0).2 p| ≤ 17) v.val H) ⦄ := by
  have := usize_big; have := seeds.property
  have lh : held.val.length = H.length := by rw [← hH, nats_length]
  have li := h.images.1.length_eq
  unfold load.pieces load.pieces_loop
  generalize hd : (fun U => piece φ g.τ (part (bytes seeds.val) (32 * H.idxOf U) 32) g.sid U) = drawn
  refine index_loop _ (fun k (z : alloc.vec.Vec rime.parts.Vector × Bool) => z.1.val.length ≤ k ∧
    (z.2 = true ↔ ∀ U ∈ H.take k, ∃ y ∈ drawn U, image g.A y = g.images[g.τ.blocks.idxOf U]!) ∧
    (z.2 = true → List.Forall₂ (fun v U => IsVec 90 v ((drawn U).getD 0) ∧ ∀ p, |((drawn U).getD 0).2 p| ≤ 17) z.1.val (H.take k)))
    _ _ _ _ (by simp) ⟨by simp, by simp, fun _ => .nil⟩ ?_ ?_
  · rintro m it it' ⟨v, fine⟩ hm e ⟨lv, h1, h2⟩
    dsimp only at lv h1 h2
    have hm : m.val < H.length := by rw [← lh]; simpa using hm
    simp only [load.pieces_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine spec_bind (slice_range rfl a c (n := 32) (by omega) (by rw [bytes_length]; omega)) fun s hs' =>
      spec_bind (nats_spec hH m hm) fun U hU => spec_bind (piece_spec hX h.terms s x.sid U) fun o ho => ?_
    have ed : piece φ g.τ (bytes s.val) (bytes x.sid.val) U.val = drawn H[m.val] := by
      rw [← hd, hs', h.names.2.2.1, hU, ha]; dsimp only; rw [hn.idxOf_getElem]
    rw [ed] at ho
    rw [take_next hm]
    generalize eo : drawn H[m.val] = o' at ho
    cases ho with
    | none => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by
        rw [List.forall_mem_append, List.forall_mem_singleton, eo]; simp, by simp⟩
    | @some u y hy =>
      have mem : H[m.val] ∈ g.τ.blocks := hs (List.getElem_mem _)
      have ix := List.idxOf_lt_length_iff.2 mem
      refine spec_bind (image_spec h.mat (by decide) hy.1) fun w hw => spec_bind (nats_spec hH m hm) fun U' hU' =>
        spec_bind (index_spec _ U') fun n hn' => ?_
      rw [deref_val, h.terms.blocks, hU'] at hn'
      have ln : n.val < x.images.val.length := by rw [li, h.images.2, hn']; exact ix
      step as ⟨t, ht⟩
      have it := images_at h.images.1 ln
      rw [← ht, hn'] at it
      refine spec_bind (equal_spec _ _ (by rw [deref_val]; exact hw) (by rw [deref_val]; exact it)) fun r hr => ?_
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv']; omega, ?_, fun c => ?_⟩
      · rw [Bool.and_eq_true, h1, hr, List.forall_mem_append, List.forall_mem_singleton, eo]; simp
      · rw [hv']
        exact List.rel_append (h2 (by simpa using (Bool.and_eq_true _ _ ▸ c).1)) (.cons (by rw [eo]; exact hy) .nil)
  · rintro it it' ⟨v, fine⟩ e ⟨-, h⟩
    simp only [load.pieces_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lh])] at h
    exact (spec_ok _).2 ⟨_, rfl, hd ▸ h⟩
end Refine.Ogive
