import Refine.AllLive.Proof.Party.Keys
import Refine.AllLive.Proof.Piece
import Refine.AllLive.Proof.Params
/-! # The masks: ten bytes give a value mod q, which a party adds or takes off -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)

/-- The number in the five bytes from place a on. -/
def five (b : Bytes) (a : ℕ) : ℕ := (b.getD a 0).val + (b.getD (a + 1) 0).val * 2 ^ 8 + (b.getD (a + 2) 0).val * 2 ^ 16 +
  (b.getD (a + 3) 0).val * 2 ^ 24 + (b.getD (a + 4) 0).val * 2 ^ 32
theorem five_lt (b : Bytes) (a : ℕ) : five b a < 2 ^ 40 := by
  have := (b.getD a 0).isLt; have := (b.getD (a + 1) 0).isLt; have := (b.getD (a + 2) 0).isLt
  have := (b.getD (a + 3) 0).isLt; have := (b.getD (a + 4) 0).isLt
  unfold five; omega
theorem le_part (b : Bytes) (a : ℕ) : Rime.le (part b a 10) = five b a + 2 ^ 40 * five b (a + 5) := by
  have zero (n : ℕ) : n + 0 = n := Nat.add_zero n
  simp only [Rime.le, Fin.sum_univ_succ, Fin.sum_univ_zero, part, fix, five, List.getD_eq_getElem?_getD, List.getElem?_drop,
    Fin.val_zero, Fin.val_succ, Nat.add_assoc, zero, Nat.reduceAdd]
  omega
theorem moved (x : U8) (k : ℕ) (hk : k ≤ 32) : (core.convert.num.FromU64U8.from x).val <<< k % U64.size = x.val * 2 ^ k := by
  have : x.val * 2 ^ k < 256 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (by omega) hk) (by positivity)
  rw [show (core.convert.num.FromU64U8.from x).val = x.val by simp, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
theorem half_spec (b : Slice U8) (a : Usize) (h : a.val + 5 ≤ b.val.length) :
    party.half b a ⦃ v => v.val = five (bytes b.val) a.val ⦄ := by
  have big : b.val.length ≤ Usize.max := by scalar_tac
  unfold party.half
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, e0⟩
  step as ⟨a1, f1⟩
  step as ⟨x1, e1⟩
  step as ⟨y1, g1, _⟩
  step as ⟨a2, f2⟩
  step as ⟨x2, e2⟩
  step as ⟨y2, g2, _⟩
  step as ⟨a3, f3⟩
  step as ⟨x3, e3⟩
  step as ⟨y3, g3, _⟩
  step as ⟨a4, f4⟩
  step as ⟨x4, e4⟩
  step as ⟨y4, g4, _⟩
  rw [moved _ _ (by omega)] at g1 g2 g3 g4
  have b0 : x0.val < 256 := by scalar_tac
  have b1 : x1.val < 256 := by scalar_tac
  have b2 : x2.val < 256 := by scalar_tac
  have b3 : x3.val < 256 := by scalar_tac
  have s0 : (core.convert.num.FromU64U8.from x0).val = x0.val := by simp
  have s1 := or_high (k := 8) (x := core.convert.num.FromU64U8.from x0) (by omega) g1
  have s2 := or_high (k := 16) (x := core.convert.num.FromU64U8.from x0 ||| y1) (by omega) g2
  have s3 := or_high (k := 24) (x := core.convert.num.FromU64U8.from x0 ||| y1 ||| y2) (by omega) g3
  rw [or_high (k := 32) (by omega) g4, s3, s2, s1, s0, five, ← f1, ← f2, ← f3, ← f4, Rust.bytes_getD (i := a.val) (by omega),
    Rust.bytes_getD (i := a1.val) (by omega), Rust.bytes_getD (i := a2.val) (by omega), Rust.bytes_getD (i := a3.val) (by omega),
    Rust.bytes_getD (i := a4.val) (by omega), e0, e1, e2, e3, e4]
theorem high_value : party.HIGH ⦃ v => v.val = 2 ^ 40 % q ⦄ := by
  have e : (UScalar.cast .U64 mldsa.ring.Q).val = q := by unfold mldsa.ring.Q; rfl
  unfold party.HIGH
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha, _⟩
  refine spec_mono (U64.rem_spec a (by rw [e]; decide)) fun v hv => ?_
  rw [hv, e, ha]; simp [U64.size, U64.numBits]
theorem word_set (v : List Poly) (l : ℕ) (i : Usize) (x : U32) (hl : l < v.length) (hi : i.val < 256) (p : ℕ) :
    word (v.set l ((v[l]!).set i x)) p = if p = 256 * l + i.val then x.val else word v p := by
  unfold word
  rw [get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, Refine.Mldsa.set_get _ _ _ _ (by simpa using hi), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]
theorem allRed_of {n : ℕ} {v : List Poly} (hl : n ≤ v.length) (h : ∀ p < 256 * n, word v p < q) : AllRed v n :=
  ⟨hl, fun l hl j hj => word_at v l j hj ▸ h _ (by omega)⟩

theorem add_mask_spec (b : Slice U8) (up : Bool) (z : Slice Poly) (hb : b.val.length = 12800) (hl : z.val.length = 5)
    (hz : AllRed z.val 5) : party.add_mask b up z ⦃ y => y.val.length = 5 ∧ AllRed y.val 5 ∧ fqs 5 y.val = fqs 5 z.val +
      let m := AllLive.maskOf fun p => part (bytes b.val) (10 * p.val) 10; if up then m else -m ⦄ := by
  have big := usize_big
  unfold party.add_mask party.add_mask_loop
  refine spec_bind (Usize.mul_spec (by simp [hl]; omega)) fun n hn => ?_
  have hn : n.val = 1280 := by rw [hn]; simp [hl]
  refine index_loop _ (fun k (s : Slice Poly) => s.val.length = 5 ∧ (∀ p < 1280, word s.val p < q) ∧ ∀ p < 1280, (word s.val p : Fq) =
    word z.val p + if p < k then (if up then (Rime.le (part (bytes b.val) (10 * p) 10) : Fq) else -(Rime.le (part (bytes b.val) (10 * p) 10) : Fq))
      else 0) _ _ _ _ (by simp) ⟨hl, fun p hp => word_lt hz hp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, red, val⟩
    unfold party.add_mask_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    refine spec_bind (half_spec b a' (by omega)) fun hi5 e5 => ?_
    have u5 := five_lt (bytes b.val) a'.val
    refine spec_bind (Refine.Mldsa.reduce_spec hi5 (by omega)) fun top et => ?_
    step as ⟨c, hc⟩
    refine spec_bind (half_spec b c (by omega)) fun lo e0 => spec_bind high_value fun w hw => ?_
    have u0 := five_lt (bytes b.val) c.val
    have tq : top.val < q := et ▸ Nat.mod_lt _ (by decide)
    have wq : w.val < q := hw ▸ Nat.mod_lt _ (by decide)
    have pr : top.val * w.val < q * q := Nat.mul_lt_mul'' tq wq
    have q23 : q * q < 2 ^ 46 := by decide
    have es : (core.num.U64.wrapping_add lo (core.num.U64.wrapping_mul (core.convert.num.FromU64U32.from top) w)).val =
        lo.val + top.val * w.val := by
      have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.size_UScalarTyU64, this,
        show (core.convert.num.FromU64U32.from top).val = top.val by simp]
      omega
    refine spec_bind (Refine.Mldsa.reduce_spec _ (by rw [es]; omega)) fun m hm => ?_
    have mq : m.val < q := hm ▸ Nat.mod_lt _ (by decide)
    have em : (m.val : Fq) = (Rime.le (part (bytes b.val) (10 * i.val) 10) : ℕ) := by
      rw [hm, es, le_part, e0, et, e5, hw, ha', ha, hc]
      push_cast [ZMod.natCast_mod]; ring
    step as ⟨d, hd⟩
    step as ⟨t, ht⟩
    refine spec_bind (slice_index s d (by omega)) fun row er => spec_bind (Refine.Mldsa.read_spec row t (by show _ < 256; omega)) fun x ex => ?_
    have ex : x.val = word s.val i.val := by rw [ex, er, hd, ht]; rfl
    have xq : x.val < q := ex ▸ red _ (by omega)
    have next : (if up = true then mldsa.ring.add x m else mldsa.ring.sub x m) ⦃ y => y.val < q ∧
        (y.val : Fq) = x.val + if up = true then (m.val : Fq) else -(m.val : Fq) ⦄ := by
      split
      · exact Refine.Mldsa.add_spec x m xq mq
      · exact spec_mono (Refine.Mldsa.sub_spec x m xq mq) fun y h => ⟨h.1, h.2.trans (sub_eq_add_neg _ _)⟩
    refine spec_bind next fun y ⟨yq, ey⟩ => ?_
    step as ⟨d', hd'⟩
    step as ⟨t', ht'⟩
    step as ⟨row', back, er', eb⟩
    step as ⟨new, en⟩
    have ws (p : ℕ) : word (back new).val p = if p = i.val then y.val else word s.val p := by
      rw [eb, en, er', Slice.set_val_eq, ← getElem!_pos s.val d'.val (by omega), word_set _ _ _ _ (by omega) (by omega),
        show 256 * d'.val + t'.val = i.val by omega]
    refine ⟨_, rfl, by rw [eb]; simp [l], fun p hp => ?_, fun p hp => ?_⟩
    · rw [ws]; split; exacts [yq, red p hp]
    · rw [ws]
      by_cases k : p = i.val
      · rw [if_pos k, ey, ex, val _ (by omega), em, k, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
      · rw [if_neg k, val p hp]; simp only [show p < i.val + 1 ↔ p < i.val by omega]
  · rintro it it' s e ⟨l, red, val⟩
    unfold party.add_mask_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, l, allRed_of l.ge red, funext fun p => ?_⟩
    have := val p.val p.isLt
    rw [if_pos (by have := p.isLt; omega)] at this
    refine this.trans ?_
    cases up <;> rfl
end AllLive.Tie
