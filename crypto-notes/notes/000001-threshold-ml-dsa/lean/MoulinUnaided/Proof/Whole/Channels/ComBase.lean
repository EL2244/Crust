import Moulin.Proof.Engine.FactsCo
import MoulinUnaided.Whole.Commit.Scheme
open Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
variable {a b : ℕ} {β γ : Type}

theorem drop_take_flatMap {m : ℕ} (f : β → List γ) (hf : ∀ y, (f y).length = m) (l : List β) (e : ℕ) (he : e < l.length) :
    ((l.flatMap f).drop (m * e)).take m = f l[e] := by
  induction l generalizing e with
  | nil => exact absurd he (Nat.not_lt_zero _)
  | cons y l ih =>
    rcases e with _ | e
    · simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      exact List.take_left' (hf y)
    · rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf y)]
      exact ih e (Nat.lt_of_succ_lt_succ he)
theorem flat_length (v : Fin a → Fin b → ℕ) : (flat v).length = a * b := by
  simp [flat, List.length_flatMap, List.map_ofFn, Function.comp_def]
theorem flat_getD (v : Fin a → Fin b → ℕ) (i : Fin a) (k : Fin b) : (flat v).getD (b * i + k) 0 = v i k := by
  have h := drop_take_flatMap (List.ofFn (n := b)) (fun _ => List.length_ofFn) (List.ofFn v) i (by simp)
  have h' := congrArg (·[k.val]?) h
  simp only [List.getElem?_take, k.2, if_true, List.getElem?_drop, List.getElem_ofFn, List.getElem?_ofFn] at h'
  rw [List.getD_eq_getElem?_getD, flat, h']
  simp
theorem Value.list_length (u : Value) : u.list.length = 1792 := flat_length _
theorem Digits.list_length (x : Digits) : x.list.length = 256 := List.length_ofFn

theorem ofDigits_low (B n a : ℕ) (h : a < B ^ n) : Nat.ofDigits B (List.ofFn fun k : Fin n => a / B ^ k.val % B) = a := by
  induction n generalizing a with
  | zero => simp at h ⊢; omega
  | succ n ih =>
    have hB : 0 < B := Nat.pos_of_ne_zero fun e => by simp [e] at h
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    have := ih (a / B) (by rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h)
    simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, this, Fin.val_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div a B
theorem ofDigits_digits {a : ℕ} (h : a < 4 ^ 256) : Nat.ofDigits 4 (digits a).list = a := ofDigits_low 4 256 a h
theorem digits_inj {a a' : ℕ} (h : a < 4 ^ 256) (h' : a' < 4 ^ 256) (e : digits a = digits a') : a = a' := by
  rw [← ofDigits_digits h, e, ofDigits_digits h']
theorem sigma_inj : Function.Injective sigma := fun σ σ' h => by
  have lt (σ : Fin 3 → Fp) (l : Fin 3) : (σ l).val < 17592186044416 := (ZMod.val_lt _).trans (by norm_num [P])
  have big (σ : Fin 3 → Fp) : ∑ l, (σ l).val * 2 ^ (44 * l.val) < 4 ^ 256 := by
    refine lt_of_lt_of_le (b := 4 ^ 66) ?_ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have := lt σ 0; have := lt σ 1; have := lt σ 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.coe_ofNat_eq_mod]
    norm_num
    omega
  have e := digits_inj (big σ) (big σ') h
  have := lt σ 0; have := lt σ 1; have := lt σ 2
  have := lt σ' 0; have := lt σ' 1; have := lt σ' 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.coe_ofNat_eq_mod] at e
  norm_num at e
  funext l
  refine ZMod.val_injective P ?_
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
theorem pieces_eq : pieces = 4 ^ 256 := by
  unfold pieces
  rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
theorem piece_digits (x : Piece) (l : List ℕ) : piece ((digits x.val).list ++ l) = x := by
  rw [piece, List.take_left' (Digits.list_length _), ofDigits_digits (pieces_eq ▸ ZMod.val_lt x), ZMod.natCast_zmod_val]

theorem small_zero {n : ℕ} [NeZero n] : small (0 : Fin 256 → Fin n) = 0 := ext_co fun i _ => by
  rw [small, co_poly, co_zero]
  split_ifs
  · unfold nth; split_ifs <;> rfl
  · rfl
theorem com_shift (K : ComKey) (x : Digits) (r : Bits) : com K x r = com K 0 r + com 0 x 0 := by
  funext g k
  rw [Pi.add_apply, Pi.add_apply]
  unfold com
  rw [← Int.cast_add, ← co_add]
  congr 2
  induction g using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; simp [small_zero]
  | cast g => simp only [Fin.snoc_castSucc]; simp
theorem opens_com (K : ComKey) (x : Digits) (r : Bits) : Opens K (com K x r).list x r.list := ⟨r, rfl, rfl⟩
end MoulinUnaided.Whole.LatticeCommit
