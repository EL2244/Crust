import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.SpongeClaim
import Refine.MoulinMajorityFull.Proof.SpongeKeccak
open moulin_majority_full
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full_hash
open Refine.MoulinMajorityFull.Keccak.Spec (keccakF readByte lane stream)

theorem turns_past (f : State → State) (Z : State) (i : ℕ) :
    readByte (f^[(136 + i) / 136] Z) ((136 + i) % 136) = readByte (f^[i / 136] (f Z)) (i % 136) := by
  rw [Nat.add_div_left _ (by decide), Nat.add_mod_left, Function.iterate_succ_apply]
theorem stream_past (Z : State) : Xof.past (stream Z) 136 = stream (keccakF Z) := funext (turns_past keccakF Z)
theorem stream_first (Z : State) {i : ℕ} (h : i < 136) : stream Z i = readByte Z i := by
  rw [stream, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Function.iterate_zero_apply]
theorem lead_digits : ∀ n x : ℕ, lead (fun j => .ofNat 256 (x / 256 ^ j)) n = x % 256 ^ n
  | 0, x => by simp [lead, Nat.mod_one]
  | n + 1, x => by
    have e : Xof.past (fun j => .ofNat 256 (x / 256 ^ j)) 1 = fun j => .ofNat 256 (x / 256 / 256 ^ j) := by
      funext j; rw [Xof.past, Nat.div_div_eq_div_mul, ← pow_succ', Nat.add_comm]
    rw [lead_succ, e, lead_digits n, pow_succ', Nat.mod_mul]
    simp
theorem lead_lane (Z : State) {i : ℕ} (h : i < 17) : lead (Xof.past (stream Z) (8 * i)) 8 = (lane Z i).toNat := by
  rw [lead_congr (u := fun j => .ofNat 256 ((lane Z i).toNat / 256 ^ j)) fun j hj => ?_, lead_digits]
  · exact Nat.mod_eq_of_lt (lane Z i).isLt
  · rw [Xof.past, stream_first Z (by omega), readByte, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl

def heldAt (a : List U64) (start l : ℕ) : State := Vector.ofFn fun j => (a[start + 4 * j.val + l]!).bv
theorem heldAt_congr {a b : List U64} {s s' l : ℕ} (h : ∀ j < 25, a[s + 4 * j + l]! = b[s' + 4 * j + l]!) :
    heldAt a s l = heldAt b s' l := congrArg Vector.ofFn (funext fun j => by rw [h j j.isLt])
theorem stateOf_four (l : ℕ) (a : List U64) : stateOf 4 l a = heldAt a 0 l := by simp [stateOf, heldAt]
theorem lane_heldAt (a : List U64) (s l : ℕ) {j : ℕ} (h : j < 25) : lane (heldAt a s l) j = (a[s + 4 * j + l]!).bv := by
  simp [lane, heldAt, h]
theorem laneComing_eq (f : moulin_majority_full_hash.hash.Four) (l : ℕ) :
    laneComing f l = Xof.past (stream (heldAt f.room.val f.start.val l)) (8 * f.at.val) := rfl
theorem vec_set_val {T : Type} (v : alloc.vec.Vec T) (i : ℕ) (s : List T) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
theorem deref_eq {T : Type} (W : moulin_majority_full_hash.secret.Wipe T) (x : T) : moulin_majority_full_hash.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem deref_mut_eq {T : Type} (W : moulin_majority_full_hash.secret.Wipe T) (x : T) :
    moulin_majority_full_hash.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem new_eq {T : Type} (W : moulin_majority_full_hash.secret.Wipe T) (x : T) : moulin_majority_full_hash.secret.Secret.new W x = ok x := rfl

theorem four_permute_spec {f : moulin_majority_full_hash.hash.Four} (h : FourFormed f) : hash.Four.permute f ⦃ f' => FourFormed f' ∧ f'.at.val = 0 ∧
    ∀ l < 4, heldAt f'.room.val f'.start.val l = keccakF (heldAt f.room.val f.start.val l) ⦄ := by
  obtain ⟨h1, h2, -⟩ := h
  unfold hash.Four.permute
  simp only [deref_mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨s, back, e1, e2, e3⟩
  have ls : s.val.length = 200 := e2.trans (by omega)
  step as ⟨a, b, back', a1, a2, a3, a4, a5⟩
  have la : a.val.length = 100 := a1
  have lb : b.val.length = 100 := a2.trans (by simp [ls])
  refine spec_bind (permute_spec 4#usize (by decide) a b la lb) ?_
  rintro ⟨a', b'⟩ ⟨c1, c2, c3⟩
  have c1 : a'.val.length = 100 := c1
  have c2 : b'.val.length = 100 := c2
  simp only [Std.uncurry_apply_pair, spec_ok]
  obtain ⟨d, -⟩ := a5 a' b' c1 (c2.trans (by simp [ls]))
  refine ⟨⟨by rw [e3, vec_set_val, List.length_setSlice!, h1], h2, Nat.zero_le _⟩, rfl, fun l hl => ?_⟩
  have c := c3 l hl
  rw [show (4#usize).val = 4 from rfl, stateOf_four, stateOf_four] at c
  rw [heldAt_congr (a := f.room.val) (b := a.val) (s' := 0) fun j hj => ?_, ← c]
  · refine heldAt_congr fun j hj => ?_
    rw [e3, vec_set_val, List.getElem!_setSlice!_middle _ _ _ _ (by rw [d, List.length_append]; omega), d,
      List.getElem!_append_left _ _ _ (by omega)]
    congr 1; omega
  · rw [show a.val = _ from a3, List.getElem!_take_of_lt _ _ _ (show _ < 100 by omega), e1, List.getElem!_slice _ _ _ _ (by omega)]
    congr 1; omega

def Rows (t : ℕ → Xof) (d e : ℕ) (out out' : List U64) : Prop := out'.length = out.length ∧
  ∀ j < out.length, out'[j]!.val = if 4 * d ≤ j ∧ j < 4 * e then wordOfFour t (j - 4 * d) else out[j]!.val
theorem four_part_spec {f : moulin_majority_full_hash.hash.Four} (h : FourFormed f) (out : Slice U64) (d : Usize) (hd : d.val < out.val.length / 4) :
    hash.Four.part f out d ⦃ r => 0 < r.1.val ∧ d.val + r.1.val ≤ out.val.length / 4 ∧ FourFormed r.2.1 ∧
      (∀ l < 4, laneComing r.2.1 l = (laneComing f l).past (8 * r.1.val)) ∧
      Rows (laneComing f) d.val (d.val + r.1.val) out.val r.2.2.val ⦄ := by
  unfold hash.Four.part
  refine spec_bind (Pₘ := fun f' => FourFormed f' ∧ f'.at.val < 17 ∧ ∀ l < 4, laneComing f' l = laneComing f l) ?_ ?_
  · split
    · next e =>
      refine spec_mono (four_permute_spec h) fun f' c => ⟨c.1, by omega, fun l hl => ?_⟩
      rw [laneComing_eq, laneComing_eq, c.2.1, c.2.2 l hl, e, ← stream_past]
      exact past_zero _
    · next e =>
      have : f.at.val ≠ 17 := fun e' => e (UScalar.eq_of_val_eq e')
      exact (spec_ok _).2 ⟨h, by have := h.2.2; omega, fun _ _ => rfl⟩
  rintro g ⟨⟨h1, h2, -⟩, lt, same⟩
  have := out.property
  step as ⟨n, hn⟩
  have hn : n.val = out.val.length / 4 := by simpa using hn
  step as ⟨wanted, hw⟩
  step as ⟨left, hl⟩
  step as ⟨i2, h2'⟩
  step as ⟨fr, hf⟩
  refine spec_bind (Pₘ := fun c => 0 < c.val ∧ c.val ≤ wanted.val ∧ c.val ≤ left.val) ?_ ?_
  · split <;> rw [spec_ok] <;> scalar_tac
  rintro c ⟨c0, c1, c2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨o, back, o1, o2, o3⟩
  simp only [deref_eq, bind_tc_ok]
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨s1, e1, e2⟩
  have : o.length = s1.length := by rw [o2, e2]; omega
  step as ⟨s2, e3⟩
  step as ⟨i8, h8⟩
  have hs : s2.val.length = 4 * c.val := by rw [e3]; scalar_tac
  refine ⟨c0, by omega, ⟨h1, h2, by dsimp only; omega⟩, fun l hl => ?_, by simp [o3], fun j hj => ?_⟩
  · rw [← same l hl, laneComing_eq, laneComing_eq, past_past, ← Nat.mul_add, ← h8]
  · rw [o3, Slice.setSlice!_val]
    split
    · have m := Nat.mod_lt (j - 4 * d.val) (show 0 < 4 by decide)
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), e3, e1, List.getElem!_slice _ _ _ _ (by omega), wordOfFour,
        ← same _ m, laneComing_eq, past_past, ← Nat.mul_add, lead_lane _ (by omega), lane_heldAt _ _ _ (by omega)]
      congr 2; omega
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]

theorem wordOfFour_past {t u : ℕ → Xof} {d j : ℕ} (h : ∀ l < 4, u l = (t l).past (8 * d)) (hj : 4 * d ≤ j) :
    wordOfFour u (j - 4 * d) = wordOfFour t j := by
  rw [wordOfFour, h _ (Nat.mod_lt _ (by decide)), past_past, wordOfFour, show (j - 4 * d) % 4 = j % 4 by omega,
    show 8 * d + 8 * ((j - 4 * d) / 4) = 8 * (j / 4) by omega]
theorem four_words_code {f : moulin_majority_full_hash.hash.Four} (h : FourFormed f) (out : Slice U64) : moulin_majority_full_hash.hash.Four.words f out ⦃ r => FourFormed r.1 ∧
    (∀ l < 4, laneComing r.1 l = (laneComing f l).past (8 * (out.val.length / 4))) ∧
    Rows (laneComing f) 0 (out.val.length / 4) out.val r.2.val ⦄ := by
  unfold moulin_majority_full_hash.hash.Four.words hash.Four.words_loop
  refine loop.spec_decr_nat (fun x => out.val.length / 4 - x.2.2.val) (fun x => x.2.2.val ≤ out.val.length / 4 ∧ FourFormed x.1 ∧
    (∀ l < 4, laneComing x.1 l = (laneComing f l).past (8 * x.2.2.val)) ∧ Rows (laneComing f) 0 x.2.2.val out.val x.2.1.val)
    _ _ _ ?_ ⟨Nat.zero_le _, h, fun l _ => by dsimp only; rw [show (0#usize).val = 0 from rfl, Nat.mul_zero, past_zero], rfl,
      fun j _ => by rw [if_neg (by simp)]⟩
  rintro ⟨g, o, d⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  unfold hash.Four.words_loop.body
  dsimp only
  step as ⟨n, hn⟩
  have hn : n.val = out.val.length / 4 := by rw [← h4]; simpa using hn
  split
  · refine spec_bind (four_part_spec h2 o d (by scalar_tac)) ?_
    rintro ⟨c, g', o'⟩ ⟨c0, c1, c2, c3, c4, c5⟩
    dsimp only at c0 c1 c2 c3 c4 c5
    have := o.property
    step as ⟨d', hd⟩
    refine ⟨by omega, c2, fun l hl => by rw [c3 l hl, h3 l hl, past_past, hd, Nat.mul_add], ⟨by omega, fun j hj => ?_⟩, by omega⟩
    rw [c5 j (by omega), h5 j hj]
    split
    · next c => rw [if_pos (by omega), wordOfFour_past h3 c.1]; rfl
    · exact if_congr (by omega) rfl rfl
  · have e : d.val = out.val.length / 4 := by scalar_tac
    exact (spec_ok _).2 ⟨h2, e ▸ h3, h4, e ▸ h5⟩
theorem four_words (f : moulin_majority_full_hash.hash.Four) (out : Slice U64) (h : FourFormed f) : moulin_majority_full_hash.hash.Four.words f out ⦃ r =>
    FourFormed r.1 ∧ moulin_majority_full.hash.Four.words (readFour f) out = ok (readFour r.1, r.2) ⦄ := by
  refine spec_mono (four_words_code h out) ?_
  rintro ⟨g, o⟩ ⟨c1, c2, c3, c4⟩
  refine ⟨c1, congrArg ok (Prod.ext (congrArg moulin_majority_full.hash.Four.mk (funext fun l => ?_)) ?_)⟩
  · dsimp only [readFour]
    split
    · next hl => exact (c2 l hl).symm
    · rfl
  · refine (Slice.eq_iff ..).2 (List.ext_getElem (by simpa using c3.symm) fun j j1 j2 => UScalar.eq_of_val_eq ?_)
    have hj : j < out.val.length := c3 ▸ j2
    have := c4 j hj
    rw [getElem!_pos _ j j2, getElem!_pos _ j hj] at this
    rw [this]
    simp only [Slice.from_val, List.getElem_mapIdx, Nat.mul_zero, Nat.zero_le, true_and, Nat.sub_zero]
    split
    · show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, wordOfFour, wordOfFour, readFour]
      dsimp only
      rw [if_pos (Nat.mod_lt _ (by decide))]
      exact Nat.mod_eq_of_lt (lead_lt 8 _)
    · rfl
end Refine.MoulinMajorityFull.Keccak
