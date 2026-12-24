import Refine.OgiveGame.Proof.Holds
import Refine.Ogive.Proof.Agrees.Decodes
/-! # Words and values on the circle -/
noncomputable section
namespace Refine.Ogive.Play.Scores
open Classical Finset Function Common
open Common.Hop
open _root_.Ogive (Word Counts Code below orElse test up)
variable {f : Shape} {Y : Setup f} {α σ : Type}

theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
/-- Bit e of a word, and 0 past its end. -/
def at' (w : Word) (e : ℕ) : Bool := if h : e < 64 then decide (w ⟨e, h⟩ = 1) else false
theorem word_eq (w : Word) : wordNat w = ∑ e ∈ range 64, if at' w e then 2 ^ e else 0 := by
  rw [wordNat, ← Fin.sum_univ_eq_sum_range (fun e => if at' w e then 2 ^ e else 0)]
  refine sum_congr rfl fun e _ => ?_
  rw [at', dif_pos e.2]
  rcases two_cases (w e) with h | h <;> simp [h, ZMod.val_one]
theorem word_bit (w : Word) (e : ℕ) : (wordNat w).testBit e = at' w e := by
  rw [word_eq, (bits_sum _ _).2]
  by_cases h : e < 64 <;> simp [at', h]
theorem at_add (v w : Word) (e : ℕ) : at' (v + w) e = (at' v e ^^ at' w e) := by
  unfold at'
  split
  · rename_i h
    rw [Pi.add_apply]
    generalize v ⟨e, h⟩ = a; generalize w ⟨e, h⟩ = b
    revert a b; decide
  · rfl
theorem word_add (v w : Word) : wordNat (v + w) = wordNat v ^^^ wordNat w :=
  Nat.eq_of_testBit_eq fun e => by rw [Nat.testBit_xor, word_bit, word_bit, word_bit, at_add]
theorem word_zero : wordNat 0 = 0 := by simp [wordNat]
theorem wordOf_bit (n : ℕ) (p : ℕ → Bool) (e : ℕ) : (wordOf n p).testBit e = (decide (e < n) && p e) := (bits_sum p n).2 e
theorem word_below {n : ℕ} (hn : n ≤ 64) (x : Word) (p : ℕ → Bool) (h : ∀ k : Fin 64, k.val < n → (p k ↔ x k = 1)) :
    wordNat (below n x) = wordOf n p := Nat.eq_of_testBit_eq fun e => by
  rw [word_bit, wordOf_bit, at']
  split
  · rename_i he
    by_cases l : e < n
    · have := h ⟨e, he⟩ l
      simp only [below, l, decide_true, Bool.true_and, if_true]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    · simp [below, l]
  · rw [decide_eq_false (by omega), Bool.false_and]

theorem first_length {m : ℕ} {n : ℕ} (h : n ≤ m) (x : Fin m → α) : (first n x).length = n := by simp [first, h]
theorem first_get [Inhabited α] {m n : ℕ} (x : Fin m → α) (k : Fin m) (h : k.val < n) : (first n x)[k.val]! = x k := by
  rw [first, getElem!_pos _ _ (by simp; omega)]; simp
theorem first_upTo {m n : ℕ} (h : n ≤ m) (x : Fin m → α) (y : ℕ → α) (e : ∀ k : Fin m, k.val < n → x k = y k) : first n x = upTo n y := by
  refine List.ext_getElem (by simp [first, upTo, h]) fun i h1 h2 => ?_
  have : i < n := by simpa [upTo] using h2
  simpa [first, upTo] using e ⟨i, by omega⟩ this

/-- A setup of three signers has from 1 to 7 bits on its circle. -/
theorem bits_le {Y : Setup .three} (h : Y.Fit) : 1 ≤ Y.ρ.bits ∧ Y.ρ.bits ≤ 7 := by
  have h1 : Y.ρ ∈ rows := h.1.1
  have h2 : Y.ρ.n ≠ 0 := by have := h.1.2; rw [if_pos (show Y.τ.form = .three from rfl)] at this; exact this.1
  revert h1 h2; generalize Y.ρ = ρ; revert ρ; decide
instance (ρ : Row) : NeZero (model ρ).G := ⟨(Nat.two_pow_pos _).ne'⟩
theorem val_lt (v : Y.Γ.ρ.Circle) : v.val < 2 ^ Y.ρ.bits := ZMod.val_lt v
theorem val_cast {m : ℕ} (h : m < 2 ^ Y.ρ.bits) : (m : Y.Γ.ρ.Circle).val = m := ZMod.val_natCast_of_lt h
theorem val_mod (m : ℕ) : (m : Y.Γ.ρ.Circle).val = m % Y.ρ.G := ZMod.val_natCast ..
theorem val_four (a b c : Y.Γ.ρ.Circle) : (a.val + b.val + c.val + Y.ρ.lo) % Y.ρ.G = (a + b + c + Y.Γ.ρ.lo).val := by
  rw [← val_mod]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  rfl
theorem told_field {s : ℕ} (hs : s ≤ 64) (x : Counts Y.Γ) (k : Fin 64) (h : k.val < s) :
    field (toldBytes s x) (Y.ρ.bits * k) Y.ρ.bits = (x k).val := by
  rw [toldBytes, field_pack _ _ (by rwa [first_length hs]) (by rw [first_get _ _ h]; exact val_lt _), first_get _ _ h]
theorem flat_getD (w : ℕ) : ∀ (v : List ℕ) e, (v.flatMap (lowBits w)).getD e false = (decide (e < w * v.length) && v[e / w]!.testBit (e % w))
  | [], e => by simp
  | a :: v, e => by
    rw [List.flatMap_cons]
    by_cases h : e < w
    · rw [List.getD_append _ _ _ _ (by simpa), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, decide_eq_true (by simp [Nat.mul_succ]; omega)]
      simp [lowBits, List.getD_eq_getElem?_getD, h]
    · rw [List.getD_append_right _ _ _ _ (by simpa using h), lowBits_length, flat_getD w v]
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        rw [Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.add_div_left _ hw]
        simp [Nat.mul_succ, Nat.add_comm]
theorem told_holds {s : ℕ} (hs : s ≤ 64) (x : Counts Y.Γ) : HoldsBits (toldBytes s x) (s * Y.ρ.bits) := by
  refine ⟨by rw [toldBytes, pack_length, first_length hs, Nat.mul_comm], fun e he => ?_⟩
  rw [toldBytes, pack, bitAt_bitString, flat_getD, first_length hs, decide_eq_false (by rw [Nat.mul_comm]; omega), Bool.false_and]
theorem told_of {s : ℕ} (hs : s ≤ 64) {b : Bytes} (h : HoldsBits b (s * Y.ρ.bits)) :
    ∃ x : Counts Y.Γ, x = below s x ∧ b = toldBytes s x := by
  refine ⟨below s fun k => (field b (Y.ρ.bits * k) Y.ρ.bits : ℕ), by funext k; simp only [below]; split <;> rfl, ?_⟩
  refine bits_ext (h.1.trans (told_holds hs _).1.symm) fun e => ?_
  rw [toldBytes, pack, bitAt_bitString, flat_getD, first_length hs]
  by_cases l : e < Y.ρ.bits * s
  · have w : 0 < Y.ρ.bits := Nat.pos_of_ne_zero fun z => by simp [z] at l
    have k : e / Y.ρ.bits < s := Nat.div_lt_of_lt_mul l
    rw [show e / Y.ρ.bits = (⟨e / Y.ρ.bits, by omega⟩ : Fin 64).val from rfl, first_get _ _ k]
    simp only [below, if_pos k]
    rw [val_cast (field_lt ..), field_testBit, Nat.div_add_mod, decide_eq_true l, decide_eq_true (Nat.mod_lt _ w)]
    rfl
  · rw [h.2 e (by rw [Nat.mul_comm]; omega), decide_eq_false l, Bool.false_and]

variable (g : Y.Tables)
theorem ev_up (p : Code f Y.Γ α) : eval g (up p).run = some (eval g p) := eval_optionLift g p
theorem ev_orElse (s : σ) (p : _root_.Ogive.Step f Y.Γ (α × σ)) :
    eval g (orElse s p) = (eval g p.run).elim (none, s) fun r => (some r.1, r.2) := eval_map ..
theorem ev_need (o : Option α) : eval g (_root_.Ogive.need o : _root_.Ogive.Step f Y.Γ α).run = o := rfl
theorem ev_test (p : Prop) : eval g (test p : _root_.Ogive.Step f Y.Γ Unit).run = if p then some () else none := rfl
theorem ev_H (x : Ogive.Point f Y.Γ) : eval g (Ogive.H x) = g (.inr (.inl x)) := rfl
theorem ev_F (x : Ogive.Keyed Y.Γ) : eval g (Ogive.F (f := f) x) = g (.inr (.inr x)) := rfl
end Refine.Ogive.Play.Scores
