import Refine.Pingo.Proof.Stream.Round
/-! # Bytes and words in a state, and the sponge on one or more blocks -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (State keccakP readByte xorByte xorBlock spongeP)
open Mldsa.Sponge (xorAt xorAt_snoc xorAt_word taken taken_run taken_run_end taken_nil absorbP_pad lane_ext lane_set)
open Mldsa (cshakeHead)
namespace Four

theorem number_bit (w : Bytes) (j : ℕ) : (number w).testBit j = (w.getD (j / 8) 0).val.testBit (j % 8) := by
  induction w generalizing j with
  | nil => simp [number]
  | cons a w ih =>
    rw [number_cons, Nat.add_comm, show 256 * number w = 2 ^ 8 * number w from rfl, Nat.testBit_two_pow_mul_add _ (show a.val < 2 ^ 8 from a.isLt)]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · rw [ih, show j / 8 = (j - 8) / 8 + 1 by omega, show (j - 8) % 8 = j % 8 by omega]; rfl
theorem xorAt_append (A : State) (p : ℕ) (u v : Bytes) : xorAt A p (u ++ v) = xorAt (xorAt A p u) (p + u.length) v := by
  simp [xorAt, List.zipIdx_append]
theorem bv_xor (x y : U64) : U64.bv (x ^^^ y) = U64.bv x ^^^ U64.bv y := UScalar.bv_xor x y
/-- A word xored into a lane is its eight bytes. -/
theorem xor_word (A : State) (i : ℕ) (w : Bytes) (hw : w.length = 8) (u : U64) (hu : u.val = number w) :
    A.setIfInBounds i (Fips204.Keccak.lane A i ^^^ u.bv) = xorAt A (8 * i) w := by
  rw [xorAt_word A (8 * i) w hw (by omega) u.bv fun j _ => by rw [← number_bit, ← hu]; rfl, show 8 * i / 8 = i by omega]
theorem xor_le (A : State) (i : ℕ) (u : U64) : A.setIfInBounds i (Fips204.Keccak.lane A i ^^^ u.bv) = xorAt A (8 * i) (le 8 u.val) :=
  xor_word A i _ (by simp) u (by rw [number_le]; exact (Nat.mod_eq_of_lt u.hBounds).symm)

/-- B is A with the byte g n xored in at each place n. -/
def Xor (A B : State) (g : ℕ → ℕ) : Prop := ∀ l < 25, ∀ j < 64,
  (Fips204.Keccak.lane B l).getLsbD j = ((Fips204.Keccak.lane A l).getLsbD j ^^ (g (8 * l + j / 8)).testBit (j % 8))
def byteAt (p : ℕ) (w : Bytes) (n : ℕ) : ℕ := if p ≤ n then (w.getD (n - p) 0).val else 0
theorem Xor.trans {A B C g h} (x : Xor A B g) (y : Xor B C h) : Xor A C fun n => g n ^^^ h n := fun l hl j hj => by
  rw [y l hl j hj, x l hl j hj, Nat.testBit_xor, Bool.xor_assoc]
theorem Xor.unique {A B C g h} (x : Xor A B g) (y : Xor A C h) (e : ∀ n < 200, g n = h n) : B = C :=
  lane_ext fun l hl => BitVec.eq_of_getLsbD_eq fun j hj => by rw [x l hl j hj, y l hl j hj, e _ (by omega)]
theorem xor_byte (A : State) (p : ℕ) (b : Fin 256) : Xor A (xorByte A p b) fun n => if n = p then b.val else 0 := fun l hl j hj => by
  rw [xorByte, lane_set]
  have hb : ∀ m, 8 ≤ m → b.val.testBit m = false := fun m hm =>
    Nat.testBit_lt_two_pow (b.isLt.trans_le (show 2 ^ 8 ≤ 2 ^ m from Nat.pow_le_pow_right (by norm_num) hm))
  by_cases h : p / 8 = l
  · rw [if_pos ⟨h, hl⟩, h, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    congr 1
    by_cases e : 8 * l + j / 8 = p
    · simp only [e, if_true]
      rw [show j - 8 * (p % 8) = j % 8 by omega]
      simp [hj, show ¬ j < 8 * (p % 8) by omega, show j % 8 < 64 by omega]
    · simp only [e, if_false, Nat.zero_testBit]
      by_cases f : j < 8 * (p % 8)
      · simp [f]
      · rw [hb _ (by omega)]; simp
  · rw [if_neg fun x => h x.1]
    simp [show ¬ 8 * l + j / 8 = p by omega]
theorem xor_at (A : State) (p : ℕ) (w : Bytes) : Xor A (xorAt A p w) (byteAt p w) := by
  induction w using List.reverseRecOn with
  | nil => intro l _ j _; simp [xorAt, byteAt]
  | append_singleton w b ih =>
    rw [xorAt_snoc]
    intro l hl j hj
    rw [ih.trans (xor_byte _ _ b) l hl j hj]
    congr 2
    generalize 8 * l + j / 8 = n
    unfold byteAt
    by_cases h : p ≤ n
    · simp only [h, if_true]
      rcases lt_trichotomy (n - p) w.length with e | e | e
      · rw [if_neg (by omega), List.getD_append _ _ _ _ e, Nat.xor_zero]
      · rw [if_pos (by omega), List.getD_eq_default _ _ e.ge, List.getD_append_right _ _ _ _ e.ge, e]; simp
      · rw [if_neg (by omega), List.getD_eq_default _ _ e.le, List.getD_eq_default _ _ (by simp; omega)]; rfl
    · simp [h, show ¬ n = p + w.length by omega]
theorem xorAt_comm (A : State) (p q : ℕ) (u v : Bytes) : xorAt (xorAt A p u) q v = xorAt (xorAt A q v) p u :=
  ((xor_at A p u).trans (xor_at _ q v)).unique ((xor_at A q v).trans (xor_at _ p u)) fun _ _ => Nat.xor_comm _ _

/-- The state before the first block of output. -/
def closed (d : Fin 256) (M : Bytes) : State := xorByte (xorByte (taken 136 24 M) (M.length % 136) d) 135 0x80
theorem sponge_closed (d : Fin 256) (hd : d.val < 128) (M : Bytes) (j : ℕ) :
    spongeP 136 24 d M j = readByte ((keccakP 24)^[j / 136 + 1] (closed d M)) (j % 136) := by
  rw [spongeP, absorbP_pad (by norm_num) _ _ hd, Function.iterate_succ_apply]; rfl
theorem ahead_of {x : stream.Four} {f : ℕ → Flow} (d : Fin 256) (hd : d.val < 128) (M : ℕ → Bytes)
    (hf : ∀ l < 4, f l = spongeP 136 24 d (M l)) (h : ∀ l < 4, lane x.state l = closed d (M l)) : Ahead x f 0 :=
  fun l hl => ⟨closed d (M l), fun j => by rw [hf l hl, sponge_closed d hd], h l hl⟩

/-- The block that holds a short label. -/
theorem head_eq (S : Bytes) (h0 : S ≠ []) (h : S.length < 32) :
    cshakeHead [] S = [1, 136, 1, 0, 1, Fin.ofNat 256 (8 * S.length)] ++ S ++ List.replicate (130 - S.length) 0 := by
  have e : ∀ n < 32, 0 < n → Fips204.Keccak.leftEncode (8 * n) = [1, Fin.ofNat 256 (8 * n)] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
  have e1 : Fips204.Keccak.leftEncode 136 = [1, 136] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
  have e0 : Fips204.Keccak.leftEncode (8 * 0) = [1, 0] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
  simp only [cshakeHead, Fips204.Keccak.bytepad, Fips204.Keccak.encodeString, e _ h (List.length_pos_iff.2 h0), e1, List.length_nil, e0]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons]
  rw [show (136 - (S.length + 1 + 1 + 1 + 1 + 1 + 1) % 136) % 136 = 130 - S.length by omega]
theorem head_length (S : Bytes) (h0 : S ≠ []) (h : S.length < 32) : (cshakeHead [] S).length = 136 := by
  rw [head_eq S h0 h]; simp; omega
theorem cshake_eq (l : String) (h : label l ≠ []) (M : Bytes) : cshake l M = spongeP 136 24 4 (cshakeHead [] (label l) ++ M) :=
  (Mldsa.labelled_eq _ _ h).symm

/-- Eight bytes of output are a lane. -/
theorem read_lane (f : Flow) (A : State) (i n : ℕ) (h : ∀ t < 8, f (i + t) = readByte A (8 * n + t)) :
    number (read f i 8) = (Fips204.Keccak.lane A n).toNat := by
  have e : read f i 8 = le 8 (Fips204.Keccak.lane A n).toNat := by
    refine List.ext_getElem (by simp [Mldsa.read]) fun t h1 _ => ?_
    have ht : t < 8 := by simpa [Mldsa.read] using h1
    simp only [Mldsa.read, le, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [h t ht, readByte, show (8 * n + t) / 8 = n by omega, show (8 * n + t) % 8 = t by omega, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  rw [e, number_le]; exact Nat.mod_eq_of_lt (Fips204.Keccak.lane A n).isLt

/-- A loop over the four lanes, whose turn l changes lane l alone. -/
theorem each_lane {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (tb : σ → Table) (F : ℕ → State → State) (s : σ)
    (hs : ∀ (i : Usize) it it' x, i.val < 4 → nextOf it = ok (some i, it') → body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧
      ∀ m, lane (tb x') m = if m = i.val then F m (lane (tb x) m) else lane (tb x) m ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, stream.LANES⟩, s) ⦃ r => ∀ m < 4, lane (tb r) m = F m (lane (tb s) m) ⦄ := by
  have e4 : stream.LANES.val = 4 := by simp [stream.LANES]
  refine index_loop _ (fun k x => ∀ m, lane (tb x) m = if m < k then F m (lane (tb s) m) else lane (tb s) m) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x (by omega) e) ?_
    rintro _ ⟨x', rfl, h'⟩
    refine ⟨x', rfl, fun m => ?_⟩
    rw [h' m, h m]
    split_ifs <;> first | omega | rfl
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun r hr => ⟨x, hr, fun m hm => by rw [h m, if_pos (by omega)]⟩

end Four
end Refine.Pingo
