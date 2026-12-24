import Pingo.Engine.Proof.CircuitTable
/-! The circuit for the coin: the bits of the coin, the sum of the masks and the last adder (Lemma C1). -/
noncomputable section
namespace Pingo.Engine.Proof.Wires
open Function Finset

theorem telescope (a w c : ℕ → ℕ) (h0 : c 0 = 0) (n : ℕ) (h : ∀ l < n, a l + c l = w l + 2 * c (l + 1)) :
    ∑ l ∈ range n, 2 ^ l * a l = ∑ l ∈ range n, 2 ^ l * w l + 2 ^ n * c n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih fun l hl => h l (by omega), add_assoc, ← mul_add, add_comm (c n), h n (by omega)]
    ring
theorem number_range (b : ℕ → Bit) : number (fun l : Fin 13 => b l) = ((∑ l ∈ range 13, 2 ^ l * (b l).val : ℕ) : Coin.Score) := by
  rw [← Fin.sum_univ_eq_sum_range fun l => 2 ^ l * (b l).val]; simp [number]
theorem cast_two_pow (c : ℕ) : ((2 ^ 13 * c : ℕ) : Coin.Score) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
theorem full_adder : ∀ u x y : Bit, u.val + x.val + y.val = (u + x + y).val + 2 * ((u + y) * (x + y) + y).val := by decide

/-! The last adder -/
/-- The carry into bit `l` of the sum of `w` and `E`. -/
def cy (w E : ℕ → Bit) : ℕ → Bit
  | 0 => 0
  | l + 1 => (w l + cy w E l) * (E l + cy w E l) + cy w E l
theorem number_add (w E : ℕ → Bit) : number (fun l : Fin 13 => w l) + number (fun l : Fin 13 => E l) =
    number fun l : Fin 13 => w l + E l + cy w E l := by
  have := telescope (fun l => (w l).val + (E l).val) (fun l => (w l + E l + cy w E l).val) (fun l => (cy w E l).val) rfl 13
    fun l _ => full_adder ..
  rw [number_range w, number_range E, number_range fun l => w l + E l + cy w E l, ← Nat.cast_add, ← sum_add_distrib]
  simp only [← mul_add]
  rw [this, Nat.cast_add, cast_two_pow, add_zero]
theorem adder (w E : ℕ → Bit) (d : Fin 13 → Bit) :
    (∀ l : Fin 13, d l = w l + E l + if l = 0 then 0 else
      w (l.val - 1) * E (l.val - 1) + (1 + d (l - 1)) * (w (l.val - 1) + E (l.val - 1))) ↔
    ∀ l : Fin 13, d l = w l + E l + cy w E l := by
  have maj : ∀ w E c : Bit, w * E + (1 + (w + E + c)) * (w + E) = (w + c) * (E + c) + c := by decide
  have step : ∀ l : Fin 13, (l ≠ 0 → d (l - 1) = w (l.val - 1) + E (l.val - 1) + cy w E (l.val - 1)) →
      (if l = 0 then 0 else w (l.val - 1) * E (l.val - 1) + (1 + d (l - 1)) * (w (l.val - 1) + E (l.val - 1))) = cy w E l :=
    fun l h => by
      split_ifs with z
      · rw [z]; rfl
      · obtain ⟨k, hk⟩ : ∃ k, l.val = k + 1 := ⟨l.val - 1, by have : l.val ≠ 0 := fun e => z (Fin.ext e); omega⟩
        rw [h z, maj, hk]; rfl
  constructor
  · intro h l
    induction hn : l.val using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      subst hn
      rw [h l, step l fun z => ?_]
      rw [ih _ (by have := val_pred z; have : l.val ≠ 0 := fun e => z (Fin.ext e); omega) (l - 1) rfl, val_pred z]
  · exact fun h l => by rw [step l fun z => by rw [h (l - 1), val_pred z]]; exact h l

/-! Columns -/
/-- The sum of the bits of a list as integers is the bit sum plus twice the carries. -/
theorem column_sum (b : List Bit) (k : ℕ) :
    ((b.take (2 * k + 1)).map ZMod.val).sum = (b.take (2 * k + 1)).sum.val + 2 * ∑ j ∈ range k,
      (((b.take (2 * j + 1)).sum + (nth b (2 * j + 2)).sum) * ((nth b (2 * j + 1)).sum + (nth b (2 * j + 2)).sum) +
        (nth b (2 * j + 2)).sum).val := by
  have one : ∀ i, ((nth b i).map ZMod.val).sum = (nth b i).sum.val := fun i => by
    unfold nth; cases b.drop i <;> simp
  have next : ∀ i, b.take (i + 1) = b.take i ++ nth b i := fun i => List.take_add
  induction k with
  | zero => simpa [nth] using one 0
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, next, next (2 * k + 1), sum_range_succ]
    simp only [List.map_append, List.sum_append, one, ih]
    have := full_adder (b.take (2 * k + 1)).sum (nth b (2 * k + 1)).sum (nth b (2 * k + 2)).sum
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    omega

variable {T' nE far : ℕ} {x : In (FairBit nE) T' → Bit} {μ e : Place T' nE → Bit}
theorem length_column (l : Fin 13) : (column l : Global T' nE).length = T' + carries T' l := by
  simp only [column, List.length_append, List.length_map, List.length_finRange]
  split_ifs with z
  · rw [z]; rfl
  · have := l.isLt
    rw [carryWire, dif_pos (by omega), List.length_map, List.length_finRange, show l.val - 1 + 1 = l.val by omega]

/-- The sum of the carries out of column `l - 1`, as an integer. -/
def carried (x : In (FairBit nE) T' → Bit) (μ e : Place T' nE → Bit) : ℕ → ℕ
  | 0 => 0
  | l + 1 => if h : l < 12 then ∑ k, (term' x μ e (.shown (.carry ⟨l, h⟩ k))).val else
      ∑ j ∈ range (carries T' 13), (val' x μ e ((column 12).take (2 * j + 1) ++ nth (column 12) (2 * j + 2)) *
        val' x μ e (nth (column 12) (2 * j + 1) ++ nth (column 12) (2 * j + 2)) + val' x μ e (nth (column 12) (2 * j + 2))).val

variable (H : ∀ p : Place T' nE, (¬ ∃ l, .d l = p) → term' x μ e (.shown p) = form' x μ e far p)
include H
theorem column_eq (l : Fin 13) : ∑ a, (x (.inr (a, l))).val + carried x μ e l =
    (val' x μ e (column l)).val + 2 * carried x μ e (l + 1) := by
  have h := column_sum ((column l).map (term' x μ e)) (carries T' (l + 1))
  rw [List.take_of_length_le (by rw [List.length_map, length_column, carries]; omega)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [column, List.map_append, List.map_append, List.sum_append, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    congr 1
    split_ifs with z
    · rw [z]; rfl
    · obtain ⟨k, hk⟩ : ∃ k, l.val = k + 1 := ⟨l.val - 1, by omega⟩
      have := l.isLt
      rw [hk, carried, dif_pos (by omega), Nat.add_sub_cancel, carryWire, dif_pos (by omega), List.map_map, List.map_map,
        ← List.ofFn_eq_map, List.sum_ofFn]
      rfl
  · have n : ∀ i, nth ((column l : Global T' nE).map (term' x μ e)) i = (nth (column l) i).map (term' x μ e) := fun i => by
      simp [nth, List.map_take, List.map_drop]
    simp only [← List.map_take, n]
    congr 2
    rw [carried]
    split_ifs with k
    · rw [← Fin.sum_univ_eq_sum_range _ (carries T' (l + 1))]
      refine sum_congr rfl fun j _ => ?_
      rw [H _ (by simp)]
      simp [form', Place.prods, Place.lin, Place.scaled, val']
    · obtain rfl : l = 12 := Fin.ext (by have := l.isLt; simp only [Fin.coe_ofNat_eq_mod]; omega)
      simp only [val_append]
      rfl
theorem masks_sum : ∑ a : Fin T', number (fun l => x (.inr (a, l))) =
    number fun l : Fin 13 => val' x μ e (column (Fin.ofNat 13 l)) := by
  have := telescope (fun l => ∑ a, (x (.inr (a, Fin.ofNat 13 l))).val) (fun l => (val' x μ e (column (Fin.ofNat 13 l))).val)
    (carried x μ e) rfl 13 fun l hl => by
      have := column_eq H (Fin.ofNat 13 l)
      rwa [show (Fin.ofNat 13 l).val = l from Nat.mod_eq_of_lt hl] at this
  have h := congrArg (Nat.cast : ℕ → Coin.Score) this
  rw [Nat.cast_add, cast_two_pow, add_zero, ← number_range fun l => val' x μ e (column (Fin.ofNat 13 l))] at h
  rw [← h]
  simp only [mul_sum]
  rw [sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← number_range fun l => x (.inr (a, Fin.ofNat 13 l))]
  simp

/-! The bits of the coin -/
theorem val_digit (t : Fin 2) (b : Fin 4) : val' x μ e (lift t (shownAt (.J b))) =
    tb (((tableOf t).digit (lbits fun i => x (.inl (.inl (t, i))))).val.testBit b) := by
  have lf : ∀ w : Local, val' x μ e (lift t w) =
      lval (fun i => x (.inl (.inl (t, i)))) (fun c => term' x μ e (.shown (.cell t c))) w := fun w => by
    rw [val', lift, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => by cases s <;> rfl)
  rw [lf]
  refine lval_J (fun c => ?_) b
  rw [H _ (by simp)]
  simp [form', lform, Place.prods, Place.lin, Place.scaled, lf, comp_def]
theorem val_q {s : ℕ} (hs : s ≤ nE) :
    val' x μ e (qWire s) = ∏ i ∈ range s, bitAt (coinBits fun i => x (.inl i)).2 i := by
  have ch : ∀ k, val' x μ e (chainWire k) = bitAt (coinBits fun i => x (.inl i)).2 k := fun k => by
    unfold chainWire bitAt; split_ifs
    · simp [val', term', coinBits, tb_decide]
    · rfl
  induction s with
  | zero => simp [qWire, val', term']
  | succ s ih =>
    rcases s with _ | s
    · simp [qWire, ch]
    · rw [qWire, dif_pos (by omega), val_one, H _ (by simp), prod_range_succ, ← ih (by omega), ← ch]
      simp [form', Place.prods, Place.lin, Place.scaled, val_nil]
theorem val_high (l : ℕ) (hl : 8 ≤ l) : val' x μ e (eWire far l) =
    tb ((if Coin.ones (coinBits fun i => x (.inl i)).2 < nE then Coin.ones (coinBits fun i => x (.inl i)).2
      else far / 256).testBit (l - 8)) := by
  have fm : ∀ L : List ℕ, val' x μ e ((L.filter (·.testBit (l - 8))).flatMap fun s => qWire s ++ qWire (s + 1)) =
      (L.map fun s => (val' x μ e (qWire s) + val' x μ e (qWire (s + 1))) * tb (s.testBit (l - 8))).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => cases h : a.testBit (l - 8) <;> simp [List.filter_cons, h, ih, tb, val_append, add_assoc]
  rw [eWire, if_neg (by omega), if_neg (by omega), val_append, fm]
  have := first_zero (coinBits fun i => x (.inl i)).2 fun s => tb (s.testBit (l - 8))
  rw [← sum_congr rfl fun s hs => by rw [← val_q H (mem_range.1 hs).le, ← val_q H (s := s + 1) (mem_range.1 hs)]] at this
  refine (congrArg (· + _) this).trans ?_
  have q := (val_q H le_rfl).trans (run_eq _ le_rfl)
  by_cases k : Coin.ones (coinBits fun i => x (.inl i)).2 < nE
  · rw [if_neg (by omega)] at q
    rw [if_pos k, if_pos k]
    split_ifs
    · rw [q, add_zero]
    · exact add_zero _
  · rw [if_pos (by omega)] at q
    rw [if_neg k, if_neg k, zero_add]
    split_ifs with b
    · rw [q, b]; rfl
    · rw [Bool.not_eq_true] at b; rw [b]; rfl
omit H in
theorem coin_bits : ∀ (J₀ J₁ : Fin 16) (K : Fin 32), ∑ l ∈ range 13, 2 ^ l * (if l < 4 then J₀.val.testBit (l % 4)
    else if l < 8 then J₁.val.testBit (l % 4) else K.val.testBit (l - 8)).toNat = 256 * K.val + (16 * J₁.val + J₀.val) := by
  decide +kernel
theorem coin_sum {K : ℕ} (hn : nE ≤ 21) (hK : K < 32) (hf : far = 256 * K) :
    number (fun l : Fin 13 => val' x μ e (eWire far l)) = (Coin.coin nE far (coinBits fun i => x (.inl i)) : ℕ) := by
  have lo : ∀ l, l < 4 → (val' x μ e (eWire far l)).val =
      ((Coin.low.digit (coinBits fun i => x (.inl i)).1.1).val.testBit (l % 4)).toNat := fun l a => by
    rw [eWire, if_pos a, val_digit H, tb_val, show tableOf 0 = Coin.low from rfl]; rfl
  have hi : ∀ l, ¬ l < 4 → l < 8 → (val' x μ e (eWire far l)).val =
      ((Coin.high.digit (coinBits fun i => x (.inl i)).1.2).val.testBit (l % 4)).toNat := fun l a b => by
    rw [eWire, if_neg a, if_pos b, val_digit H, tb_val, show tableOf 1 = Coin.high from rfl]; rfl
  have top := fun l hl => (congrArg ZMod.val (val_high H l hl)).trans (tb_val _)
  rw [number_range fun l => val' x μ e (eWire far l)]
  refine congrArg Nat.cast ?_
  unfold Coin.coin Coin.digits
  generalize Coin.low.digit _ = J₀ at lo ⊢
  generalize Coin.high.digit _ = J₁ at hi ⊢
  have le := Coin.Proof.ones_le (coinBits fun i => x (.inl i)).2
  generalize Coin.ones _ = n at top le ⊢
  have := coin_bits J₀ J₁ ⟨if n < nE then n else far / 256, by split_ifs <;> omega⟩
  refine Eq.trans (sum_congr rfl fun l _ => congrArg (2 ^ l * ·) ?_) (this.trans ?_)
  · by_cases a : l < 4
    · rw [if_pos a, lo l a]
    · by_cases b : l < 8
      · rw [if_neg a, if_pos b, hi l a b]
      · rw [if_neg a, if_neg b, top l (by omega)]
  · simp only
    split_ifs <;> omega
omit H

theorem computes' {K : ℕ} (hn : nE ≤ 21) (hK : K < 32) (x : In (FairBit nE) T' → Bit) (μ e : Place T' nE → Bit)
    (h : ∀ p : Place T' nE, (¬ ∃ l, .d l = p) → e p = form' x μ e (256 * K) p + maskOf μ p) :
    (∀ l, e (.d l) = form' x μ e (256 * K) (.d l) + maskOf μ (.d l)) ↔ ∀ l, e (.d l) =
      digit ((Coin.coin nE (256 * K) (coinBits fun i => x (.inl i)) : ℕ) + ∑ a : Fin T', number fun l => x (.inr (a, l))) l := by
  have up' : ∀ b : Bit, up Bit b = b := by decide
  have H : ∀ p : Place T' nE, (¬ ∃ l, .d l = p) → term' x μ e (.shown p) = form' x μ e (256 * K) p := fun p n => by
    rw [term', up', h p n, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [masks_sum H, ← coin_sum H hn hK rfl, add_comm,
    number_add (fun l => val' x μ e (column (Fin.ofNat 13 l))) fun l => val' x μ e (eWire (256 * K) l), digit_number]
  refine Iff.trans (forall_congr' fun l => ?_) (adder (fun l => val' x μ e (column (Fin.ofNat 13 l)))
    (fun l => val' x μ e (eWire (256 * K) l)) fun l => e (.d l))
  have a : Fin.ofNat 13 l.val = l := by simp
  have b : l ≠ 0 → Fin.ofNat 13 (l.val - 1) = l - 1 := by revert l; decide
  refine Eq.congr_right ?_
  rw [form_d, up', a]
  split_ifs with z
  · exact add_zero _
  · rw [b z]; exact add_zero _

theorem coin_computes {K : ℕ} (hn : nE ≤ 21) (hK : K < 32) : (coinCircuit T' nE (256 * K)).Computes := fun x μ e h =>
  (forall_congr' fun l => Eq.congr_right (opened_eq x μ e (.d l))).trans
    (computes' hn hK x μ e fun p n => (h p n).trans (opened_eq x μ e p))

end Pingo.Engine.Proof.Wires
