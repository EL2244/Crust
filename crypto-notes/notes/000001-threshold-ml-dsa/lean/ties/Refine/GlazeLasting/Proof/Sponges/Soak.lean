import Refine.GlazeLasting.Proof.Sponges.Round
import Refine.GlazeJoined.Proof.Cap.Digest
import Refine.Glaze.Proof.Draw.Stream
/-! # Words of a string, and blocks that enter a state -/
noncomputable section
namespace Refine.GlazeLasting.Sponges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open GlazeJoined.Tree (W get_W put_W le_bit)

@[simp] theorem rate_val : lanes.RATE.val = 136 := by simp [lanes.RATE]
theorem words_spec : lanes.WORDS ⦃ r => r.val = 17 ⦄ := by unfold lanes.WORDS; have := rate_val; step*
theorem word_run (b : Slice U8) (i : Usize) (h : 8 * i.val + 8 ≤ b.length) :
    lanes.word b i ⦃ r => r.val = number (((bytes b.val).drop (8 * i.val)).take 8) ⦄ := by
  unfold lanes.word
  have top : b.length ≤ Usize.max := b.property
  step as ⟨s, back, hs, hb⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨s1, e1, e2⟩
  step as ⟨s2, e3⟩
  have l : s2.val.length = 8 := by rw [e3]; simp at e2 ⊢; omega
  rw [u64_from_le, hb, Glaze.back_val (N := 8#usize) _ s2 l, e3, e1]
  simp [bytes, List.slice, h1, h3, h2, List.map_take, List.map_drop]
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1; apply Fin.ext; simp
/-- Eight bytes that enter at a word. -/
theorem xorAt_number (A : State) (w : ℕ) (x : Bytes) (hx : x.length = 8) (u : U64) (hu : u.val = number x) :
    xorAt A (8 * w) x = A.setIfInBounds w (lane A w ^^^ u.bv) := by
  have e : x = le 8 u.bv.toNat := by rw [show u.bv.toNat = u.val from rfl, hu, ← hx, le_number]
  rw [xorAt_word _ _ _ hx (by omega) u.bv (by rw [e]; exact le_bit u.bv), show 8 * w / 8 = w by omega]
theorem xorAt_append (A : State) (p : ℕ) (x y : Bytes) : xorAt A p (x ++ y) = xorAt (xorAt A p x) (p + x.length) y := by
  simp [xorAt, List.zipIdx_append]
theorem xorBlock_eq (A : State) (x : Bytes) : xorBlock A x = xorAt A 0 x := rfl
theorem soak_spec (a : Array U64 25#usize) (b : Slice U8) (k : Usize) (h : 136 * (k.val + 1) ≤ b.length) :
    lanes.soak a b k ⦃ r => st r = xorBlock (st a) (part (bytes b.val) (136 * k.val) 136) ⦄ := by
  unfold lanes.soak lanes.soak_loop
  have top : b.length ≤ Usize.max := b.property
  refine spec_bind words_spec fun n hn => ?_
  refine index_loop _ (fun w r => st r = xorAt (st a) 0 (((bytes b.val).drop (136 * k.val)).take (8 * w))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro w it it' r hw e hr
    simp only [lanes.soak_loop.body, e, bind_tc_ok, lift]
    refine spec_bind words_spec fun m hm => ?_
    have hb : 136 * k.val + 136 ≤ b.val.length := h
    step as ⟨i1, h1⟩
    rw [hm] at h1
    step as ⟨i2, h2⟩
    refine spec_bind (word_run b i2 (by omega)) fun u hu => ?_
    step with get_W r w (by simp; omega) as ⟨v, hv⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    have l : (((bytes b.val).drop (136 * k.val)).take (8 * w.val)).length = 8 * w.val := by simp; omega
    rw [show 8 * (w.val + 1) = 8 * w.val + 8 by omega, List.take_add, xorAt_append, ← hr, l, Nat.zero_add, List.drop_drop,
      xorAt_number _ _ _ (by simp; omega) u (by rw [hu]; congr 3; omega), hr', st_set, lane_st _ _ (by omega)]
    exact congrArg _ (congrArg (· ^^^ u.bv) hv)
  · intro it it' r e hr
    simp only [lanes.soak_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [hr, hn]; rfl⟩
/-- Word w of a state is the number in its bytes 8 w to 8 w + 7. -/
theorem read_word (A : State) (w : ℕ) : (lane A w).toNat = number (read (readByte A) (8 * w) 8) := by
  have e : read (readByte A) (8 * w) 8 = le 8 (lane A w).toNat := by
    refine List.ext_getElem (by simp [Mldsa.read]) fun i h1 h2 => ?_
    have : i < 8 := by simpa using h2
    simp only [Mldsa.read, List.getElem_ofFn, le, List.getElem_map, List.getElem_range]
    rw [readByte, show (8 * w + i) / 8 = w by omega, show (8 * w + i) % 8 = i by omega, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  rw [e, number_le, Nat.mod_eq_of_lt (by have := (lane A w).isLt; omega)]

end Refine.GlazeLasting.Sponges
