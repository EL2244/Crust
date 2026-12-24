import Refine.Digest.Proof.Code
import Refine.Digest.Proof.Sums

/-! # Rounding, words and bytes -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Rust Result ControlFlow

theorem Ω_val : Ω = 67083712 := by norm_num [Ω]

@[step] theorem omega_spec : digest.OMEGA ⦃ r => r.val = Ω ⦄ := by
  unfold digest.OMEGA Ω
  step*

@[step] theorem round_down_spec (x : U64) (hx : x.val < P) :
    digest.round_down x ⦃ r => r.val = roundDown x.val ⦄ := by
  have := P_val
  have := Ω_val
  have h1 := code_lt (z := x.val % Ω / 64) (by simp only [Ω_val]; omega)
  have h2 := code_lt (z := x.val / Ω) (by simp only [Ω_val]; omega)
  unfold digest.round_down roundDown
  step*

@[step] theorem round_up_spec (y : U64) (hy : y.val < 2 ^ 24) :
    digest.round_up y ⦃ r => r.val = Digest.roundUp y.val ⦄ := by
  have := Ω_val
  have h1 : uncode (y.val % 16 * 65536) ≤ 1048182 := by unfold uncode; omega
  have h2 : uncode (y.val / 16) ≤ 1048182 := by unfold uncode; omega
  unfold digest.round_up Digest.roundUp
  step*

/-- A sum of nibbles in rising places, one turn of a loop. -/
theorem nibble_turn (f : ℕ → ℕ) (hf : ∀ k, f k < 16) (k : ℕ) (hk : k < 16) :
    f k <<< (4 * k) % U64.size = f k * 16 ^ k ∧ ∑ j ∈ range k, f j * 16 ^ j + f k * 16 ^ k < 2 ^ 64 := by
  have h := sum_digits_lt 16 (k + 1) f hf
  have h' : 16 ^ (k + 1) ≤ 16 ^ 16 := Nat.pow_le_pow_right (by norm_num) hk
  rw [sum_range_succ] at h
  refine ⟨?_, by omega⟩
  rw [Nat.shiftLeft_eq, pow_mul, show U64.size = 2 ^ 64 by scalar_tac]
  exact Nat.mod_eq_of_lt (by norm_num only at *; omega)

@[step] theorem word_spec (f : Words256) (hf : Reduced f) (b w : Usize) (hb : b.val < 6) (hw : w.val < 16) :
    digest.word f b w ⦃ r => r.val =
      ∑ k ∈ range 16, roundDown f.val[16 * w.val + k]!.val / 16 ^ b.val % 16 * 16 ^ k ⦄ := by
  refine index_loop _ (fun n x => x.val = ∑ k ∈ range n, roundDown f.val[16 * w.val + k]!.val / 16 ^ b.val % 16 * 16 ^ k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e h
    have hk' : k.val < 16 := hk
    have turn := nibble_turn (fun k => roundDown f.val[16 * w.val + k]!.val / 16 ^ b.val % 16)
      (fun _ => Nat.mod_lt _ (by norm_num)) k.val hk'
    unfold digest.word_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2 = f.val[16 * w.val + k.val]! := by rw [hi2]; exact at_eq (by omega)
    have : i2.val < P := e2 ▸ (reduced_iff f).1 hf _ (by omega)
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have e8 : i8.val = roundDown f.val[16 * w.val + k.val]!.val / 16 ^ b.val % 16 * 16 ^ k.val := by
      rw [hi8, hi6, hi5, hi3, hi4, hi7, e2, Nat.shiftRight_eq_div_pow, pow_mul]; exact turn.1
    step as ⟨x1, hx1⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hx1, h, e8]⟩
  · intro it it' x e h
    unfold digest.word_loop.body
    simp only [e, bind_tc_ok]
    step*

theorem val_poly (f : Words256) (hf : Reduced f) (u : Fin 256) : (poly f u).val = f.val[u.val]!.val :=
  ZMod.val_natCast_of_lt ((reduced_iff f).1 hf _ u.isLt)

/-- The word that rounding puts at place i of the entry with the words f. -/
def wordAt (f : Words256) (i : ℕ) : ℕ :=
  ∑ k ∈ range 16, roundDown f.val[16 * (i % 16) + k]!.val / 16 ^ (i / 16) % 16 * 16 ^ k

@[step] theorem round_entry_spec (x : Array U64 10272#usize) (e : Usize) (he : e.val < 107) (f : Words256)
    (hf : Reduced f) : digest.Sum.round_loop0_loop0 ⟨0#usize, 96#usize⟩ x e f ⦃ r =>
      ∀ j, r.val[j]!.val = if j / 96 = e.val then wordAt f (j % 96) else x.val[j]!.val ⦄ := by
  refine index_loop _ (fun n r => ∀ j, r.val[j]!.val =
    if j / 96 = e.val ∧ j % 96 < n then wordAt f (j % 96) else x.val[j]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en h
    have hi' : i.val < 96 := hi
    unfold digest.Sum.round_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [ha, get_set _ _ _ (by show i5.val < 10272; omega)]
    by_cases c : j = i5.val
    · rw [if_pos c, if_pos (by omega), h3, h1, h2, show j % 96 = i.val by omega, wordAt]
    · rw [if_neg c, h j]
      exact if_congr (by omega) rfl rfl
  · intro it it' r en h
    unfold digest.Sum.round_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j => ?_⟩
    rw [h j]
    exact if_congr (by simp; omega) rfl rfl

theorem entries_val : digest.ENTRIES.val = 107 := by simp [digest.ENTRIES]

theorem toNat_bv (x : U64) : x.bv.toNat = x.val := rfl

theorem toWords_eq (V : Value) (f : Words256) (hf : Reduced f) (j : ℕ) (hj : j < 10272)
    (hv : poly f = V (place (j / 96)).1 (place (j / 96)).2) :
    toWords V ⟨j, hj⟩ = .ofNat 64 (wordAt f (j % 96)) := by
  unfold toWords wordAt
  refine congrArg (BitVec.ofNat 64) (sum_congr rfl fun k hk => ?_)
  rw [← hv, val_poly f hf, Fin.val_ofNat, show j % 96 % 16 = j % 16 by omega,
    Nat.mod_eq_of_lt (a := 16 * (j % 16) + k) (by have := mem_range.1 hk; omega)]

theorem round_loop_spec (s : digest.Sum) (V : Value) (hs : HoldsSum s V) (x : Array U64 10272#usize) :
    digest.Sum.round_loop0 ⟨0#usize, digest.ENTRIES⟩ s x ⦃ r =>
      ∀ j (hj : j < 10272), r.val[j]!.bv = toWords V ⟨j, hj⟩ ⦄ := by
  refine index_loop _ (fun n r => ∀ j (hj : j < 10272), j / 96 < n → r.val[j]!.bv = toWords V ⟨j, hj⟩)
    _ _ _ _ (Nat.zero_le _) (fun _ _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro e it it' r he en h
    rw [entries_val] at he
    unfold digest.Sum.round_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨f, hf, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun j hj hj' => ?_⟩
    have := hy j
    split_ifs at this with c
    · rw [toWords_eq V f hf j hj (c ▸ hv), ← this, ← toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [← h j hj (by omega)]
      exact BitVec.eq_of_toNat_eq (by rw [toNat_bv, toNat_bv, this])
  · intro it it' r en h
    unfold digest.Sum.round_loop0.body
    simp only [en, bind_tc_ok]
    step*
    exact ⟨_, rfl, fun j hj => h j hj (by rw [entries_val]; omega)⟩

theorem round_sum_spec (s : digest.Sum) (V : Value) (hs : HoldsSum s V) :
    digest.Sum.round s ⦃ d => words d = toWords V ⦄ := by
  unfold digest.Sum.round
  step with round_loop_spec s V hs as ⟨r, hr⟩
  exact funext fun j => hr j.val j.isLt

@[step] theorem value_spec (d : digest.Digest) (t : Row) (g : Fin 6) (e u : Usize) (h : Used t g)
    (he : e.val = entry t g) (hu : u.val < 256) : digest.Digest.value d e u ⦃ r =>
      r.val < P ∧ (r.val : ZMod P) = ofWords (words d) t g ⟨u.val, hu⟩ ⦄ := by
  have lt := (entry_spec t g h).1
  let nib (b : ℕ) := d.words.val[96 * e.val + 16 * b + u.val / 16]!.val / 16 ^ (u.val % 16) % 16
  have small : ∀ b, nib b < 16 := fun _ => Nat.mod_lt _ (by norm_num)
  have loop : digest.Digest.value_loop ⟨0#usize, 6#usize⟩ d e u 0#u64 ⦃ y =>
      y.val = ∑ b ∈ range 6, nib b * 16 ^ b ⦄ := by
    refine index_loop _ (fun n y => y.val = ∑ b ∈ range n, nib b * 16 ^ b) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro b it it' y hb en h
      have hb' : b.val < 6 := hb
      have turn := nibble_turn nib small b.val (by omega)
      unfold digest.Digest.value_loop.body
      simp only [en, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨i11, hi11⟩
      have e5 : i5 = d.words.val[96 * e.val + 16 * b.val + u.val / 16]! := by rw [hi5]; exact at_eq (by omega)
      have e11 : i11.val = nib b.val * 16 ^ b.val := by
        rw [hi11, hi9, hi8, hi10, hi7, hi6, e5, Nat.shiftRight_eq_div_pow, pow_mul]; exact turn.1
      step as ⟨y1, hy1⟩
      exact ⟨_, rfl, by rw [sum_range_succ, hy1, h, e11]⟩
    · intro it it' y en h
      unfold digest.Digest.value_loop.body
      simp only [en, bind_tc_ok]
      step*
  unfold digest.Digest.value
  step with loop as ⟨y, hy⟩
  have : y.val < 2 ^ 24 := hy ▸ sum_digits_lt 16 6 nib small
  have := P_val
  step as ⟨i, hi⟩
  step as ⟨p, hp⟩
  step as ⟨r, hr⟩
  refine ⟨by rw [hr, hp]; exact Nat.mod_lt _ (by omega), ?_⟩
  simp only [hr, hp, hi, hy, ZMod.natCast_mod, ofWords, Matrix.of_apply, Poly.of_apply, if_pos h, words]
  congr 2
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.1 hb
  simp only [Fin.val_ofNat, he]
  rw [Nat.mod_eq_of_lt (a := 96 * entry t g + 16 * b + u.val / 16) (by omega)]
  rfl

/-- The test on one coefficient: the difference mod P is at most ρ. -/
theorem rest_iff (x y : ZMod P) : (x - y).val ≤ ρ ↔ ∃ τ : ℤ, (0 ≤ τ ∧ τ ≤ ρ) ∧ y + τ = x := by
  refine ⟨fun h => ⟨(x - y).val, ⟨by positivity, by exact_mod_cast h⟩, by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring⟩, ?_⟩
  rintro ⟨τ, ⟨h0, h1⟩, rfl⟩
  have := P_val
  have hρ : ρ = 4195894 := rfl
  have := ZMod.val_intCast (n := P) τ
  rw [Int.emod_eq_of_lt h0 (by omega)] at this
  rw [add_sub_cancel_left]
  omega

theorem opens_entry_spec (d : digest.Digest) (b : Bool) (e : Usize) (he : e.val < 107) (f : Words256)
    (hf : Reduced f) : digest.Sum.opens_loop0_loop0 ⟨0#usize, 256#usize⟩ d b e f ⦃ r => r = true ↔ b = true ∧
      ∀ u, (poly f u - ofWords (words d) (place e.val).1 (place e.val).2 u).val ≤ ρ ⦄ := by
  obtain ⟨used, back⟩ := place_used _ he
  refine spec_mono (all_loop _ (fun u => ∀ h : u < 256,
    (poly f ⟨u, h⟩ - ofWords (words d) (place e.val).1 (place e.val).2 ⟨u, h⟩).val ≤ ρ) _ _ _ (by simp) ?_ ?_) ?_
  · intro u it it' x _ hu en
    have hu' : u.val < 256 := hu
    unfold digest.Sum.opens_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i, hi⟩
    have ei : i = f.val[u.val]! := by rw [hi]; exact at_eq rfl
    have : i.val < P := ei ▸ (reduced_iff f).1 hf _ hu'
    step with value_spec d _ _ e u used back.symm hu' as ⟨i1, h1, h1'⟩
    step as ⟨i2, h2, h2'⟩
    have key : i2.val = (poly f ⟨u, hu'⟩ - ofWords (words d) (place e.val).1 (place e.val).2 ⟨u, hu'⟩).val := by
      rw [← ZMod.val_natCast_of_lt h2, h2', h1', ei]; rfl
    have hρ : digest.REMAINDER.val = ρ := by simp [digest.REMAINDER, ρ]
    split <;> step*
  · intro it it' x en
    unfold digest.Sum.opens_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step*
  · intro r hr
    rw [hr]
    exact and_congr_right fun _ => ⟨fun h u => h u.val (Nat.zero_le _) u.isLt u.isLt, fun h u _ _ hu => h ⟨u, hu⟩⟩

theorem opens_spec (s : digest.Sum) (V : Value) (d : digest.Digest) (hs : HoldsSum s V) :
    digest.Sum.opens s d ⦃ b => b = true ↔ ∃ τ : Matrix Row (Fin 6) RZ,
      ∀ t g, Used t g → Within 0 ρ (τ t g) ∧ ofWords (words d) t g + red τ t g = V t g ⦄ := by
  refine spec_mono (all_loop _ (fun e => ∀ u,
    (V (place e).1 (place e).2 u - ofWords (words d) (place e).1 (place e).2 u).val ≤ ρ) _ _ _ (Nat.zero_le _) ?_ ?_) ?_
  · intro e it it' x _ he en
    rw [entries_val] at he
    unfold digest.Sum.opens_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨f, hf, hv⟩
    step with opens_entry_spec d x e he f hf as ⟨y, hy⟩
    exact ⟨_, rfl, hv ▸ hy⟩
  · intro it it' x en
    unfold digest.Sum.opens_loop0.body
    simp only [en, bind_tc_ok]
    step*
  · intro r hr
    rw [hr, entries_val]
    refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨τ, h⟩ => ⟨rfl, fun e _ he u => ?_⟩⟩
    · have each : ∀ t g u, Used t g → ∃ τ : ℤ, (0 ≤ τ ∧ τ ≤ ρ) ∧ ofWords (words d) t g u + τ = V t g u := by
        intro t g u used
        have := h _ (Nat.zero_le _) (entry_spec t g used).1 u
        rwa [(entry_spec t g used).2, rest_iff] at this
      choose! τ h1 h2 using each
      refine ⟨.of fun t g => .of (τ t g), fun t g used => ⟨fun u => h1 t g u used, ?_⟩⟩
      ext u
      exact h2 t g u used
    · obtain ⟨h1, h2⟩ := h _ _ (place_used e he).1
      exact (rest_iff _ _).2 ⟨_, h1 u, congrFun h2 u⟩

/-! ## Bytes -/

@[step] theorem digest_bytes_spec : digest.DIGEST_BYTES ⦃ r => r.val = 82176 ⦄ := by
  have := entries_val
  unfold digest.DIGEST_BYTES digest.WORDS
  step*

/-- Eight bytes from place 8 i on, as a number. -/
theorem number_eight (l : List U8) (i : ℕ) (h : 8 * i + 8 ≤ l.length) :
    number ((l.drop (8 * i)).take 8) = ∑ k ∈ range 8, l[8 * i + k]!.val * 256 ^ k := by
  have step : ∀ n j, j + n ≤ l.length →
      number ((l.drop j).take n) = ∑ k ∈ range n, l[j + k]!.val * 256 ^ k := by
    intro n
    induction n with
    | zero => simp [number]
    | succ n ih =>
      intro j hj
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, sum_digits_succ, number, List.foldr_cons,
        ← number, ih _ (by omega), at_eq (l := l) (i := j) (j := j + 0) rfl]
      simp only [Nat.add_assoc, Nat.add_comm 1]
  exact step 8 _ h

theorem to_bytes_spec (d : digest.Digest) : digest.Digest.to_bytes d ⦃ y => y.val.length = 82176 ∧
    ∀ i : Fin 10272, number ((y.val.drop (8 * i.val)).take 8) = (words d i).toNat ⦄ := by
  unfold digest.Digest.to_bytes
  step as ⟨n, hn⟩
  refine index_loop _ (fun k y => y.val.length = k ∧
    ∀ j < k, y.val[j]!.val = d.words.val[j / 8]!.val / 256 ^ (j % 8) % 256) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi en ⟨hl, h⟩
    unfold digest.Digest.to_bytes_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨y1, hy⟩
    refine ⟨_, rfl, by simp [hy, hl], fun j hj => ?_⟩
    rw [hy]
    by_cases c : j = i.val
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton, h6, UScalar.cast_val_eq, h5, h4, h3, h2, at_eq h1, c,
        Nat.shiftRight_eq_div_pow, pow_mul]
      rfl
    · rw [← h j (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega)]
      exact congrArg _ (at_eq rfl)
  · rintro it it' y en ⟨hl, h⟩
    unfold digest.Digest.to_bytes_loop.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, by omega, fun ⟨i, hi⟩ => ?_⟩
    rw [number_eight _ _ (by dsimp only; omega), words, toNat_bv]
    have lt : d.words.val[i]!.val < 2 ^ 64 := by scalar_tac
    rw [sum_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [h _ (by dsimp only; omega), show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]]
    simp only [sum_range_succ, range_zero, sum_empty]
    omega

theorem from_bytes_spec (y : Slice U8) : digest.Digest.from_bytes y ⦃ r => (r.isSome ↔ y.val.length = 82176) ∧
    ∀ d ∈ r, ∀ i : Fin 10272, (words d i).toNat = number ((y.val.drop (8 * i.val)).take 8) ⦄ := by
  unfold digest.Digest.from_bytes
  step as ⟨n, hn⟩
  split
  · step*
  · have hl : y.val.length = 82176 := by scalar_tac
    step as ⟨m, hm⟩
    have loop : ∀ x : Array U64 10272#usize, (∀ j < 10272, x.val[j]!.val = 0) →
        digest.Digest.from_bytes_loop ⟨0#usize, m⟩ y x ⦃ w => ∀ j < 10272,
          w.val[j]!.val = ∑ k ∈ range 8, y.val[8 * j + k]!.val * 256 ^ k ⦄ := by
      intro x hx
      refine index_loop _ (fun i w => ∀ j < 10272,
        w.val[j]!.val = ∑ k ∈ range (min 8 (i - 8 * j)), y.val[8 * j + k]!.val * 256 ^ k) _ _ _ _ (by simp)
        (fun j hj => by rw [hx j hj]; simp) ?_ ?_
      · intro i it it' w hi en h
        unfold digest.Digest.from_bytes_loop.body
        simp only [en, bind_tc_ok]
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨i8, h8⟩
        step as ⟨a, ha⟩
        refine ⟨_, rfl, fun j hj => ?_⟩
        rw [ha, get_set _ _ _ (by show i6.val < 10272; omega)]
        split_ifs with c
        · have old := h j hj
          rw [show min 8 (i.val - 8 * j) = i.val % 8 by omega] at old
          have byte : ∀ k, y.val[8 * j + k]!.val < 256 := fun _ => by scalar_tac
          have low := sum_digits_lt 256 (i.val % 8) _ byte
          have e7 : i7 = w.val[j]! := by rw [h7]; exact at_eq c.symm
          have e1 : i1 = y.val[8 * j + i.val % 8]! := by rw [h1]; exact at_eq (by omega)
          have e5 : i5.val = y.val[8 * j + i.val % 8]!.val * 2 ^ (8 * (i.val % 8)) := by
            have b := byte (i.val % 8)
            have p : 2 ^ (8 * (i.val % 8)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [h5, h2, h4, h3, e1, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by scalar_tac,
              UScalar.cast_val_eq, Nat.mod_eq_of_lt (a := y.val[8 * j + i.val % 8]!.val) (lt_trans b (by decide))]
            exact Nat.mod_eq_of_lt (by nlinarith)
          rw [show min 8 (i.val + 1 - 8 * j) = i.val % 8 + 1 by omega, sum_range_succ, ← old, ← e7,
            show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
          rw [← old, ← e7, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul] at low
          rw [← Rust.Scalar.or_high low e5]
          scalar_tac
        · rw [h j hj]
          congr 2
          omega
      · intro it it' w en h
        unfold digest.Digest.from_bytes_loop.body
        simp only [en, bind_tc_ok]
        step*
        refine ⟨_, rfl, fun j hj => ?_⟩
        rw [h j hj, show min 8 (m.val - 8 * j) = 8 by omega]
    have zeros : ∀ j < 10272, (Array.repeat 10272#usize 0#u64).val[j]!.val = 0 := fun j hj => by
      rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
      rfl
    step with loop _ zeros as ⟨w, hw⟩
    refine ⟨by simp [hl], fun d hd i => ?_⟩
    obtain rfl := Option.some.inj hd
    have := i.isLt
    rw [number_eight _ _ (by omega), words, toNat_bv, hw _ this]

theorem digests : Digests :=
  ⟨zero_spec, add_sum_spec, round_sum_spec, opens_spec, to_bytes_spec, from_bytes_spec⟩

end Refine.Digest
