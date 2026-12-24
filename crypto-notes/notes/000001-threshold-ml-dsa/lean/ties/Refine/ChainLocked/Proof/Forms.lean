import Refine.ChainLocked.Proof.Forms.Votes
import Refine.Freshet.Proof.Round
/-! # Short votes and the cut for the relay -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.RangeKeys (Wide sto sfrom srange sidx vext dext vpush aext bytes_get bytes_cut)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Freshet (max_eq u16_to_be numberAt_succ)
open Refine.Freshet.Spec (be numberAt)

theorem shorten_spec (hw : Wide) (x : Slice U8) (h : Small x.val) : cut.shorten x ⦃ r => ownedOf r = shorten (bytesOf x) ⦄ := by
  have := max_eq hw
  have hl := lastZeros_le (bytesOf x)
  rw [bytes_length] at hl
  unfold Small at h
  unfold cut.shorten
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  step as ⟨a, ha⟩
  refine spec_bind (sto x a (by scalar_tac)) fun s ⟨hs, ls⟩ => ?_
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (aext 2 v _ (by rw [hv]; scalar_tac)) fun r ⟨hr, _⟩ => ?_
  rw [ownedOf, hr, u16_to_be, hv, hs, bytes_take, shorten, bytes_length, ← hn, ← hz,
    show (UScalar.cast .U16 z).val = z.val by scalar_tac, show a.val = x.val.length - z.val by scalar_tac]
theorem numberAt_two (b : Bytes) (a : ℕ) (h : a + 2 ≤ b.length) : numberAt b a 2 = 256 * b[a]!.val + b[a + 1]!.val := by
  rw [numberAt_succ b a 1 (by omega), numberAt_succ b a 0 (by omega)]
  simp [numberAt, cut, number, mul_comm]
theorem restore_spec (hw : Wide) (x : Slice U8) (h : Small x.val) :
    cut.restore x ⦃ r => r.map ownedOf = restore (bytesOf x) ⦄ := by
  have := max_eq hw
  unfold Small at h
  unfold cut.restore restore
  rw [bytes_length]
  dsimp only
  split
  · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl
  have h2 : 2 ≤ x.val.length := by scalar_tac
  step as ⟨k, hk⟩
  have hk : k.val = x.val.length - 2 := by scalar_tac
  refine spec_bind (sidx x k (by omega)) fun a ha => ?_
  step as ⟨a', ha'⟩
  step as ⟨a2, ha2⟩
  step as ⟨k1, hk1⟩
  refine spec_bind (sidx x k1 (by omega)) fun b hb => ?_
  step as ⟨b', hb'⟩
  step as ⟨c, hc⟩
  have e : c.val = numberAt (bytesOf x) (x.val.length - 2) 2 := by
    rw [numberAt_two _ _ (by simp; omega), bytes_get, bytes_get, ← hk, ← hk1, ← ha, ← hb]
    simp only [byte_val]
    scalar_tac
  step as ⟨n, hn⟩
  rw [← e]
  split
  · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl
  have hc' : c.val ≤ 5756 := by scalar_tac
  step as ⟨w, hw⟩
  refine spec_bind (sto x k (by omega)) fun s ⟨hs, ls⟩ => ?_
  step with vext (alloc.vec.Vec.with_capacity U8 w) s (by simp) as ⟨v, hv, lv⟩
  step as ⟨w', hw'⟩
  simp only [with_capacity_val, List.length_nil, bytes_nil, List.nil_append] at hv lv
  step with fill_spec v w' (by omega) as ⟨r, hr⟩
  rw [if_pos ⟨h2, hc'⟩, Option.map_some, ownedOf, hr, hv, hs, bytes_take, hk, show w'.val - v.val.length = c.val by omega]
theorem head_spec (x : Slice U8) (h : x.val ≠ []) : Slice.index_usize x 0#usize ⦃ k => k.val = form (bytesOf x) ⦄ := by
  refine spec_mono (sidx x 0#usize (by simpa using List.length_pos_iff.2 h)) fun k hk => ?_
  rcases e : x.val with _ | ⟨y, l⟩
  · exact (h e).elim
  · simp [hk, e, form, bytesOf]
theorem u8_eq {a : U8} {k : ℕ} {b : U8} (hb : b.val = k) : a = b ↔ a.val = k := hb ▸ ⟨congrArg _, UScalar.eq_of_val_eq⟩
theorem part_spec (x : Slice U8) : cut.part x ⦃ r => r.map bytesOf = Spec.part (bytesOf x) ⦄ := by
  have := sig_val
  have := usize_big
  unfold cut.part Spec.part
  rw [bytes_length]
  dsimp only
  split
  · have h1 : 3309 < x.val.length := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨m, hm⟩
    split
    · refine spec_bind (head_spec x (List.ne_nil_of_length_pos (by omega))) fun k hk => ?_
      rw [signed_val, ← hk]
      split
      · step as ⟨j, hj⟩
        refine spec_bind (srange x 1#usize j 3309 (by scalar_tac) (by scalar_tac)) fun s ⟨hs, _⟩ => ?_
        rw [if_pos ⟨h1, by scalar_tac, by scalar_tac⟩]
        exact (spec_ok _).2 (by rw [Option.map_some, bytesOf, hs, bytes_cut]; rfl)
      · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl

theorem forms : Forms := fun hw => ⟨vote_len, by simp [plain_val, salted_val, signed_val], of_spec, trimmed_spec,
  fun v => ⟨form_spec v, content_spec v⟩, cert_bytes_spec hw,
  fun n h h' => ⟨opened_size_spec hw n h h', unpadded_spec hw n h h'⟩,
  fun x h => ⟨shorten_spec hw x h, restore_spec hw x h, part_spec x⟩⟩

theorem slice_empty_spec (x : Slice U8) : core.slice.Slice.is_empty x ⦃ b => b = true ↔ x.val = [] ⦄ := by
  step as ⟨b, hb⟩
  simp [hb]
theorem nobody_val : chain_relay.layout.NOBODY.val = nobody := by unfold chain_relay.layout.NOBODY; rfl
theorem cuts (S O R) : Cuts S O R := by
  intro X hX n x h1 h2
  have := sig_val
  have := max_eq hX.wide
  have ne : bytesOf x = [] ↔ x.val = [] := by simp [bytesOf, bytes]
  constructor
  · unfold cut.frame Relay.frameOf
    refine spec_bind (slice_empty_spec x) fun b hb => ?_
    by_cases e : x.val = []
    · rw [if_pos (hb.2 e), if_pos (ne.2 e)]; exact (spec_ok _).2 rfl
    rw [if_neg (mt hb.1 e), if_neg (mt ne.1 e)]
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (head_spec x e)
    simp only [ek, bind_tc_ok, signed_val, salted_val, ← hk, u8_eq (b := 2#u8) (k := 2) rfl, u8_eq (b := 1#u8) (k := 1) rfl]
    by_cases c2 : k.val = 2
    · rw [if_pos c2, if_pos c2]
      refine spec_bind (sto x 1#usize (List.length_pos_iff.2 e)) fun s ⟨hs, _⟩ => ?_
      step as ⟨v, hv⟩
      obtain ⟨y, l, el⟩ := List.exists_cons_of_ne_nil e
      have : byte y = 2 := Fin.ext (by simpa [form, bytesOf, el] using hk.symm.trans c2)
      simp [ownedOf, hv, hs, el, this]
    rw [if_neg c2, if_neg c2]
    by_cases c1 : k.val = 1
    · rw [if_pos c1, if_pos c1]
      step as ⟨o, ho⟩
      rw [bytes_length]
      rcases o with _ | a
      · rw [if_pos (by simp at ho; scalar_tac)]; simp
      · simp only [branch_some, bind_tc_ok]
        have ha : 3309 ≤ x.val.length ∧ a.val = x.val.length - 3309 := by simp at ho; scalar_tac
        refine spec_bind (sto x a (by omega)) fun s ⟨hs, _⟩ => ?_
        rw [if_neg (by omega), ← ha.2, bytesOf, ← bytes_take, ← hs]
        exact hX.frame n s h1 h2
    · rw [if_neg c1, if_neg c1]; exact hX.frame n x h1 h2
  · unfold cut.shape Relay.shapeOf
    refine spec_bind (slice_empty_spec x) fun b hb => ?_
    by_cases e : x.val = []
    · rw [if_pos (hb.2 e), if_pos (ne.2 e)]; exact (spec_ok _).2 rfl
    rw [if_neg (mt hb.1 e), if_neg (mt ne.1 e)]
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (head_spec x e)
    simp only [ek, bind_tc_ok, signed_val, salted_val, plain_val, ← hk, u8_eq (b := 2#u8) (k := 2) rfl, u8_eq (b := 1#u8) (k := 1) rfl,
      u8_eq (b := 0#u8) (k := 0) rfl]
    by_cases c0 : k.val = 0
    · rw [if_pos c0, if_pos c0]; exact spec_mono (hX.shape n x h1 h2) fun _ h => h.1
    rw [if_neg c0, if_neg c0]
    by_cases c1 : k.val = 1
    · rw [if_pos c1, if_pos c1]
      refine spec_bind (hX.shape n x h1 h2) ?_
      rintro (_ | y) ⟨hy, ly⟩ <;> rw [← hy]
      · simp
      · simp only [branch_some, bind_tc_ok]
        step with vpush y.signers _ (by have := ly y rfl; omega) as ⟨v, hv, _⟩
        simp [cutOf, hv, nats, nobody_val]
    rw [if_neg c1, if_neg c1]
    obtain ⟨y, l, el⟩ := List.exists_cons_of_ne_nil e
    have hy : k.val = y.val := by simpa [form, bytesOf, el] using hk
    have two : bytesOf x = [2] ↔ k.val = 2 ∧ x.val.length = 1 := by
      rw [hy, bytesOf, el]
      cases l <;> simp [Fin.ext_iff]
    split
    · split
      · rw [if_pos (two.2 ⟨‹_›, by scalar_tac⟩)]
        simp only [lift, bind_tc_ok]
        step as ⟨v, hv⟩
        step with Refine.Freshet.constants.2.1 as ⟨f, hf⟩
        have : v.val = [chain_relay.layout.NOBODY] := by rw [show v.val = v.slice.val from rfl, ← hv]; rfl
        simp [cutOf, this, hf, nats, nobody_val]
      · rw [if_neg (fun c => by have := (two.1 c).2; scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_neg (fun c => ‹¬ k.val = 2› (two.1 c).1)]; exact (spec_ok _).2 rfl

end Refine.ChainLocked
