import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Forgery.PackCut
import MoulinMajority.Counted.Proof.Programs.LawCodeBase
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
namespace MoulinMajority.Counted.Forgery.Route
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {E : Library} {n x y j : ℕ} {w : Val}

theorem digits_eq : ∀ {n : ℕ} (s : Fin n → Fin 256), digits s = _root_.Cost.body (List.ofFn s)
  | 0, _ => rfl
  | n + 1, s => by
    rw [List.ofFn_succ, body_cons, ← digits_eq, digits, digits, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
theorem size_digits (s : Fin n → Fin 256) : (digits s).size ≤ 8 * n := by
  have := body_lt (List.ofFn s); rw [List.length_ofFn, ← digits_eq] at this; exact Nat.size_le.2 this
theorem bytes_digits (s : Fin n → Fin 256) : bytesOf (num (digits s)) = s := funext fun i => Fin.ext (by
  have := body_getD (List.ofFn s) i
  rw [← digits_eq, ← pow8, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at this
  exact this)
theorem byte_slice {a h : ℕ} (e : 8 * a + 8 ≤ 8 * h) : slice x (8 * h) j / 256 ^ a % 256 = x / 256 ^ (h * j + a) % 256 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [pow8, pow8, show 256 = 2 ^ 8 from rfl]
  simp only [slice, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases l : i < 8
  · rw [decide_eq_true (show i + 8 * a < 8 * h by omega), Bool.true_and, show i + 8 * a + j * (8 * h) = i + 8 * (h * j + a) by ring]
  · simp [l]
theorem byte_joined {m i : ℕ} (hx : x.size ≤ 8 * m) :
    (x + y * 2 ^ (8 * m)) / 256 ^ i % 256 = if i < m then x / 256 ^ i % 256 else y / 256 ^ (i - m) % 256 := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [pow8, pow8, show 256 = 2 ^ 8 from rfl, add_comm x, mul_comm y]
  by_cases l : k < 8 <;> split_ifs with e <;>
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul_add _ (Nat.size_le.1 hx), l, decide_false, Bool.false_and]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]; congr 2; omega
theorem cat_bytes (hx : x.size ≤ 8 * 1280) : cat (bytesOf (num x)) (bytesOf (num y)) = bytesOf (num (x + y * 2 ^ (8 * 1280))) :=
  funext fun i => Fin.ext (by
    refine Eq.trans ?_ (byte_joined hx).symm
    unfold cat; split_ifs <;> rfl)
theorem code_read {s : Stream} (hj : j < 2 ^ 19) (h : ∀ i : Fin (2 ^ 25), i.val / 64 = j → (s i).val = x / 256 ^ i.val % 256) :
    code (s.read (64 * j) 64) = num (slice x 512 j + 1 * 2 ^ 512) := by
  rw [Back.read_block _ hj, ← Code.code_bytes (k := 64) (Nat.size_le.1 (size_slice x 512 j))]
  exact congrArg (fun f : Fin 64 → Fin 256 => code f) (funext fun i => Fin.ext
    ((h _ (by simp only; omega)).trans (byte_slice (h := 64) (by omega)).symm))
theorem size_joined {a b : ℕ} (hx : x.size ≤ a) (hy : y.size ≤ b) : (x + y * 2 ^ a).size ≤ a + b := by
  have := Nat.mul_le_mul_right (2 ^ a) (show y + 1 ≤ 2 ^ b from Nat.size_le.1 hy)
  have := Nat.size_le.1 hx
  rw [Nat.size_le, pow_add, mul_comm (2 ^ a)]; rw [add_mul] at *; omega

theorem spread_num (hx : x.size ≤ 2 ^ 28) : Ev E (num x) (bytesOf (num x) : Stream) stream (spreadCode 19 512) (97 * 2 ^ 28) :=
  ((spread_ev (a := 2 ^ 28 + 1) (by decide) (by decide) (by omega)).as fun _ p => And.intro (p.1.trans (by decide +kernel))
    fun j hj => (p.2 j hj).trans (code_read hj fun _ _ => rfl).symm).le (by decide +kernel)
abbrev joinCode : Code := .comp (spreadCode 19 512) (ap .add .fst (ap .shl .snd (.num (8 * 1280))))
theorem spread_two (hx : x.size ≤ 10240) (hy : y.size ≤ 2 ^ 28 - 10240) : Ev E (pair (num x) (num y))
    (cat (bytesOf (num x)) (bytesOf (num y))) stream joinCode (100 * 2 ^ 28) := by
  have X : Ev E (pair (num x) (num y)) x (sized 10241) .fst 1 := ⟨_, 1, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
  have Y : Ev E (pair (num x) (num y)) y (sized (2 ^ 28 - 10239)) .snd 1 := ⟨_, 1, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
  have Z := Y.shl (ev_num (8 * 1280) 15) le_rfl
  have s := size_joined (a := 8 * 1280) hx hy
  rw [cat_bytes hx]
  generalize 2 ^ (8 * 1280) = p at *
  exact ((inferInstance : Ev E _ (x + y * p) _ _ _).comp (m' := 97 * 2 ^ 28) fun w q => by
    rw [q.1]; exact spread_num (x := x + y * p) (by omega)).le (by omega)
theorem spread_head (hx : x.size ≤ 10240) : Ev E (num x) (cat (bytesOf (num x)) 0) heads (spreadCode 2 512) (2 ^ 16) :=
  ((spread_ev (a := 10241) (by decide) (by decide) (by omega)).as fun _ p => And.intro (p.1.trans (by decide +kernel))
    fun j hj => (p.2 j (by omega)).trans (code_read (by omega) fun i e => congrArg Fin.val (dif_pos (by omega))).symm).le (by decide +kernel)
end MoulinMajority.Counted.Forgery.Route
