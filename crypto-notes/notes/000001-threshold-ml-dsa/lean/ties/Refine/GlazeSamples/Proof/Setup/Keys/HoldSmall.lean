import Refine.GlazeSamples.Statement.SetupKeys
import Refine.GlazeSamples.Proof.Leaves.Rows
import Refine.GlazeSamples.Proof.Tie.Weights
import Refine.GlazeSamples.Proof.Wide.Number
import Refine.GlazeJoined.Proof.Sign.Respond
/-! # Differences and residues at a verifier -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Own.Holding
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open GlazeLasting.Trees (sec_deref sec_mut sec_new sl_at sl_up vec_at vec_mut get_set)
open MoulinUnaided.Ring (big wrap_eq big_add mul_i64_spec less_spec Mask)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 sub32 mul32)
open _root_.Refine.GlazeSamples.Tie.Weighing (q2_lt lanes4)

theorem half_spec : setup.keys.HALF ⦃ r => r.val = 8192 ⦄ := by
  unfold setup.keys.HALF
  have : params.DIFFERENCE_BITS.val = 14 := by simp [params.DIFFERENCE_BITS]
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi, this]; simp only [I32.size, I32.numBits]; decide
theorem word_spec (b : Slice U8) (i : Usize) (h : 7 * i.val + 7 ≤ b.length) :
    setup.keys.add_loop0_loop0 ⟨0#usize, 7#usize⟩ b i 0#u64 ⦃ r => r.val = number (((bytes b.val).drop (7 * i.val)).take 7) ⦄ := by
  have := Tags.room
  have top : b.val.length ≤ Usize.max := b.property
  rw [← bytes_drop, ← bytes_take]
  unfold setup.keys.add_loop0_loop0
  refine index_loop _ (fun k (s : U64) => s.val = number (bytes ((b.val.drop (7 * i.val)).take k))) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · intro j it it' s hj nx h1
    have hj : j.val < 7 := hj
    simp only [Slice.length] at h
    obtain ⟨a1, a2⟩ := GlazeJoined.Sign.number_snoc (b.val.drop (7 * i.val)) j.val (by simp; omega)
    simp only [setup.keys.add_loop0_loop0.body, nx, bind_tc_ok, lift]
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨x, ex⟩; step as ⟨n, en⟩; step as ⟨u, eu⟩
    have : x.val * 2 ^ (8 * j.val) < 2 ^ 8 * 2 ^ 48 := Nat.mul_lt_mul_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
    rw [en, Nat.shiftLeft_eq, show (UScalar.cast .U64 x).val = x.val by simp, Nat.mod_eq_of_lt (this.trans (by simp [U64.size, U64.numBits]))] at eu
    refine ⟨_, rfl, ?_⟩
    rw [a1, ← h1, List.getElem_drop, show b.val[7 * i.val + j.val] = x by simp [ex, e2, e1]]
    exact Scalar.or_high (h1 ▸ a2) eu
  · intro it it' s nx h1
    simp only [setup.keys.add_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem four_spec (f : I32) (x : Slice I32) (i : Usize) (w : U64) (hf : |f.val| ≤ 64) (hi : 4 * i.val + 4 ≤ x.length) (hx : ∀ l < 4, |x.val[4 * i.val + l]!.val| ≤ 2 ^ 30) :
    setup.keys.add_loop0_loop1 ⟨0#usize, 4#usize⟩ f x i w ⦃ r => r.length = x.length ∧ ∀ j < x.length, r.val[j]!.val =
      x.val[j]!.val + if j / 4 = i.val then f.val * (((w.val / 2 ^ (14 * (j % 4)) % 2 ^ 14 : ℕ) : ℤ) - 2 ^ 13) else 0 ⦄ := by
  have := Tags.room
  have top : x.val.length ≤ Usize.max := x.property
  have b14 : params.DIFFERENCE_BITS.val = 14 := by simp [params.DIFFERENCE_BITS]
  simp only [Slice.length] at hi ⊢
  unfold setup.keys.add_loop0_loop1
  refine index_loop _ (fun k (r : Slice I32) => r.val.length = x.val.length ∧ ∀ j < x.val.length, r.val[j]!.val =
    x.val[j]!.val + if j / 4 = i.val ∧ j % 4 < k then f.val * (((w.val / 2 ^ (14 * (j % 4)) % 2 ^ 14 : ℕ) : ℤ) - 2 ^ 13) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' r hl nx ⟨lr, hr⟩
    have hl : l.val < 4 := hl
    simp only [setup.keys.add_loop0_loop1.body, nx, bind_tc_ok, lift]
    have c : (UScalar.cast .U32 l).val = l.val := by scalar_tac
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    refine spec_bind half_spec fun h eh => ?_
    have c5 : (IScalar.hcast .U64 h).val = 8192 := by have := MoulinUnaided.Ring.hcast64 h; rw [eh] at this; omega
    step as ⟨i6, e6⟩; step as ⟨i7, e7⟩
    refine spec_bind half_spec fun h' eh' => ?_
    have c8 : (i3 &&& i7).val = w.val / 2 ^ (14 * l.val) % 2 ^ 14 := by
      rw [UScalar.val_and, e3, show i7.val = 2 ^ 14 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, e2, b14, c]
    have lt : (i3 &&& i7).val < 2 ^ 14 := c8 ▸ Nat.mod_lt _ (by norm_num)
    have c9 : (UScalar.hcast .I32 (i3 &&& i7)).val = (i3 &&& i7).val := by
      generalize i3 &&& i7 = z at lt; rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    generalize UScalar.hcast .I32 (i3 &&& i7) = z at c9
    step as ⟨d, ed⟩; step as ⟨i11, e11⟩; step as ⟨i12, e12⟩
    rw [sl_at r i12 (by omega), bind_tc_ok]
    step as ⟨i16, e16⟩; step as ⟨i17, e17⟩
    rw [sl_up r i17 _ (by omega), bind_tc_ok]
    have old := hr i12.val (by omega)
    rw [if_neg (by omega), add_zero] at old
    have bx := abs_le.1 (hx l.val hl)
    have bf := abs_le.1 hf
    have bd : |f.val * d.val| ≤ 64 * 8192 := by rw [abs_mul]; exact mul_le_mul hf (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)
    have bd' := abs_le.1 bd
    have m := mul32 f d (by rw [abs_lt]; omega)
    have a := add32 r.val[i12.val]! (core.num.I32.wrapping_mul f d) (by rw [m, old, e12, e11, abs_lt]; omega)
    refine (spec_ok _).2 ⟨_, rfl, by simpa using lr, fun j hj => ?_⟩
    rw [Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · next e => rw [a, m, old, ed, c9, c8, eh', if_pos (by omega), show j = i12.val by omega, show i12.val % 4 = l.val by omega]; norm_num
    · rw [hr j hj]; congr 2; exact propext ⟨fun q => ⟨q.1, by omega⟩, fun q => ⟨q.1, by omega⟩⟩
  · rintro it it' r nx ⟨lr, hr⟩
    simp only [setup.keys.add_loop0_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, fun j hj => by rw [hr j hj]; congr 2; exact propext ⟨fun q => q.1, fun q => ⟨q, Nat.mod_lt _ (by norm_num)⟩⟩⟩
theorem add_spec (b : Slice U8) (f : I32) (x : Slice I32) (hb : b.length = 17472) (lx : x.length = 9984) (hf : |f.val| ≤ 64) (hx : ∀ j < 9984, |x.val[j]!.val| ≤ 2 ^ 30) :
    setup.keys.add b f x ⦃ r => r.length = 9984 ∧ ∀ j < 9984, r.val[j]!.val = x.val[j]!.val + f.val * got (bytes b.val) j ⦄ := by
  unfold setup.keys.add setup.keys.add_loop0
  step as ⟨n, hn⟩
  have hn : n.val = 2496 := by rw [hn]; simp [lx]
  refine index_loop _ (fun k (r : Slice I32) => r.length = 9984 ∧ ∀ j < 9984, r.val[j]!.val = x.val[j]!.val + if j / 4 < k then f.val * got (bytes b.val) j else 0)
    _ _ _ _ (by simp) ⟨lx, by simp⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨lr, hr⟩
    simp only [setup.keys.add_loop0.body, nx, bind_tc_ok]
    refine spec_bind (word_spec b i (by omega)) fun w hw => spec_bind (four_spec f r i w hf (by omega) fun l hl => ?_) fun s ⟨ls, hs⟩ => (spec_ok _).2 ⟨_, rfl, ls.trans lr, fun j hj => ?_⟩
    · rw [hr _ (by omega), if_neg (by omega), add_zero]; exact hx _ (by omega)
    · rw [hs j (by omega), hr j hj]
      by_cases c : j / 4 = i.val
      · rw [if_neg (by omega), if_pos c, if_pos (by omega), hw, got, c, add_zero]
      · rw [if_neg c, add_zero]; congr 2; exact propext ⟨by omega, by omega⟩
  · rintro it it' r nx ⟨lr, hr⟩
    simp only [setup.keys.add_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, fun j hj => by rw [hr j hj, if_pos (by omega)]⟩
theorem got_le (b : Bytes) (i : ℕ) : |got b i| ≤ 8192 := by
  have := Nat.mod_lt (number ((b.drop (7 * (i / 4))).take 7) / 2 ^ (14 * (i % 4))) (show 0 < 2 ^ 14 by norm_num)
  rw [got, abs_le]; omega

variable [W : Wide.Laws]
theorem more_spec (s m : Slice I192) (f : I32) (ls : 4 ≤ s.length) (lm : 4 ≤ m.length) (hf : |f.val| ≤ 64)
    (hs : ∀ l < 4, 0 ≤ big s.val[l]! ∧ big s.val[l]! < 2 ^ 176) (hm : ∀ l < 4, 0 ≤ big m.val[l]! ∧ big m.val[l]! < 2 ^ 176) :
    setup.keys.more s m f ⦃ r => r.val.length = 4 ∧ ∀ l < 4, big r.val[l]! = (big s.val[l]! + big m.val[l]! * f.val) % Q2 ⦄ := by
  have := lanes4
  simp only [Slice.length] at ls lm
  unfold setup.keys.more setup.keys.more_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec I192) => r.val.length = 4 ∧ ∀ l < k, big r.val[l]! = (big s.val[l]! + big m.val[l]! * f.val) % Q2)
    _ _ _ _ (by simp) ⟨by simp [hv, lanes4], by simp⟩ ?_ ?_
  · rintro l it it' r hl nx ⟨lr, hr⟩
    simp only [setup.keys.more_loop.body, nx, bind_tc_ok, lift, sl_at s l (by omega), sl_at m l (by omega), sec_mut, uncurry_apply_pair, vec_mut r l (by omega)]
    obtain ⟨s0, s1⟩ := hs l.val (by omega); obtain ⟨m0, m1⟩ := hm l.val (by omega)
    have c : (IScalar.cast .I64 f).val = f.val := by scalar_tac
    have b : |big m.val[l.val]! * f.val| ≤ 2 ^ 176 * 64 := by rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg m0]; exact m1.le) hf (abs_nonneg _) (by norm_num)
    have b' : |big s.val[l.val]! + big m.val[l.val]! * f.val| ≤ 2 ^ 176 + 2 ^ 176 * 64 := (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg s0]; exact s1.le) b)
    refine spec_bind (mul_i64_spec _ _) fun p hp => spec_bind (big_add _ p) fun z hz => ?_
    rw [c, wrap_eq (b.trans_lt (by norm_num))] at hp
    rw [hp, wrap_eq (b'.trans_lt (by norm_num))] at hz
    refine spec_bind (W.reduce z (hz ▸ b'.trans_lt (by norm_num))) fun y hy => (spec_ok _).2 ⟨_, rfl, by simpa using lr, fun j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · next e => rw [hy, hz, e]
    · exact hr j (by omega)
  · rintro it it' r nx h
    simp only [setup.keys.more_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lanes4 ▸ h⟩
/-- Difference x on the mask values, in the message m. -/
def moved (m : Bytes) (x : ℕ) : ℕ := number (((m.drop (19200 + 17560 * (x / 4))).drop (17472 + 22 * (x % 4))).take 22)
theorem moves_spec (m : Slice U8) (cut each start n : Usize) (v : alloc.vec.Vec I192) (hm : 721600 ≤ m.length) (hc : cut.val = 17472) (he : each.val = 17560)
    (hs : start.val = 19200) (hn : n.val = 160) (lv : v.val.length = 160) :
    setup.keys.hold_loop0 ⟨0#usize, n⟩ m cut each start v 0#u64 ⦃ r => r.1.val.length = 160 ∧ (∀ x < 160, big r.1.val[x]! = moved (bytes m.val) x) ∧
      (r.2 = 0#u64 ↔ ∀ x < 160, moved (bytes m.val) x < Q2) ⦄ := by
  have := lanes4; have := Tags.room
  have b22 : wide.BYTES.val = 22 := by simp [wide.BYTES]
  obtain ⟨q0, q1⟩ := q2_lt
  simp only [Slice.length] at hm
  unfold setup.keys.hold_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I192 × U64) => r.1.val.length = 160 ∧ (∀ x < k, big r.1.val[x]! = moved (bytes m.val) x) ∧
    Mask r.2 (∃ x < k, ¬ moved (bytes m.val) x < Q2)) _ _ _ _ (by simp) ⟨lv, by simp, Mask.zero.congr (by simp)⟩ ?_ ?_
  · rintro x it it' ⟨r, off⟩ hx nx ⟨lr, hr, ho⟩
    dsimp only at lr hr ho
    simp only [setup.keys.hold_loop0.body, nx, bind_tc_ok, lift, sec_mut, sec_deref, uncurry_apply_pair, vec_mut r x (by omega)]
    step as ⟨i, e⟩
    rw [lanes4] at e
    have : i.val < 40 := by omega
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    rw [lanes4] at e4
    have : i4.val < 4 := by omega
    step as ⟨i5, e5⟩; step as ⟨a, ea⟩; step as ⟨i6, e6⟩
    rw [he] at e1; rw [b22] at e5 e6
    step as ⟨s, es, ls⟩
    refine spec_bind (W.number s (by simp at ls ⊢; omega)) fun z hz => ?_
    have ez : big z = moved (bytes m.val) x.val := by
      rw [hz, es, List.slice, bytes_take, bytes_drop, List.take_take, moved, List.drop_drop, show i6.val - a.val = 22 by omega, min_self]
      rw [show a.val = 19200 + 17560 * (x.val / 4) + (17472 + 22 * (x.val % 4)) by omega]
    rw [GlazeLasting.Trees.vec_atu _ x (by simpa [lr] using (by omega : x.val < 160)), bind_tc_ok, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_pos rfl]
    have lt := Wide.Own.number_lt22 ((bytes m.val).drop (19200 + 17560 * (x.val / 4)) |>.drop (17472 + 22 * (x.val % 4)))
    refine spec_bind W.modulus fun q hq => spec_bind (less_spec z q (by
      rw [ez, hq, moved]; generalize number _ = u at lt ⊢; generalize (Q2 : ℤ) = p at q0 q1 ⊢; have : (u : ℤ) < 2 ^ 176 := by exact_mod_cast lt
      rw [abs_lt]; constructor <;> linarith [Int.natCast_nonneg u])) fun b hb => (spec_ok _).2 ⟨_, rfl, by simpa using lr, fun j hj => ?_, ?_⟩
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · next e => rw [ez, e]
      · exact hr j (by omega)
    · refine (ho.or hb.not).congr ⟨?_, ?_⟩
      · rintro (⟨y, a, c⟩ | c)
        exacts [⟨y, by omega, c⟩, ⟨x.val, by omega, by rw [ez, hq] at c; exact_mod_cast c⟩]
      · rintro ⟨y, a, c⟩
        by_cases d : y = x.val
        · exact .inr (by rw [ez, hq, ← d]; exact_mod_cast c)
        · exact .inl ⟨y, by omega, c⟩
  · rintro it it' ⟨r, off⟩ nx ⟨lr, hr, ho⟩
    simp only [setup.keys.hold_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lr, hn ▸ hr, by rw [ho.eq_zero, hn]; simp⟩

end Refine.GlazeSamples.Keys.Own.Holding
