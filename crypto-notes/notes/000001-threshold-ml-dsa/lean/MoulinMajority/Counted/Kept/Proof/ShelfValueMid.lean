import MoulinMajority.Counted.Kept.Proof.ShelfCode
import MoulinMajority.Counted.Kept.Proof.ShelfValueGen
open Cost Moulin MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Ans
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace MoulinMajority.Counted.Kept.Gen
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Cost.Kept (Table value)
open Cost.Kept.Sound
open MoulinMajority.Counted.Programs.Ans (bit tail tailC both' look)
open MoulinMajority.Counted.Forgery.Ans (four)
variable {E : Library} {w : Kept.Table} {N k U K : Val} {i j u v s n : ℕ} {c c' : Code} {H I T P : Prop}

def parts (i j u v : ℕ) (k : Val) (H : Prop) (s : ℕ) (N : Val) : Val :=
  pair (pair (num i) (num j)) (pair (pair (num u) (num v)) (pair (pair k (Ans.bit H)) (pair (num s) N)))
theorem bit_nat : (Ans.bit H).nat = if H then 1 else 0 := rfl
theorem bit_yes (h : H) : Ans.bit H = num 1 := by simp [Ans.bit, code, h]
theorem bit_no (h : ¬ H) : Ans.bit H = num 0 := bit_zero.2 h
theorem value_audit : value E w (ap .sub head audit) (parts i j u v k H s N) = some (Ans.bit (¬ (i = 129 ∧ audits u) ∧ H)) := by
  simp only [parts, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    Op.run, nat_num, num.injEq, ite_some, bit_nat]
  by_cases a : i = 129 <;> by_cases b : audits u <;> by_cases h : H <;> simp [a, b, h, Ans.bit, code, Val.nat]
theorem value_tie : value E w tie (parts i j u v k H s N) =
    some (Ans.bit (i = 113 ∧ j = 1121 ∧ u = 7249175142880567716409634230464365 ∧ H ∧ tail (s % 2 ^ 584) Moulin.P)) := by
  obtain ⟨o, e, rfl, -⟩ := value_ev (w := w) (Ans.tail_ev (E := E) (s % 2 ^ 584) Moulin.P (Nat.lt_succ_of_le (Ans.size_cut s 584)) (by decide +kernel))
  unfold tie
  generalize tail (s % 2 ^ 584) Moulin.P = Q at e
  generalize tailC = c at e
  generalize Moulin.P = p at e
  simp only [parts, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    Op.run, nat_num, num.injEq, e, ite_some, bit_zero]
  by_cases a : i = 113 <;> by_cases b : j = 1121 <;> by_cases d : u = 7249175142880567716409634230464365 <;> by_cases h : H <;>
    simp [a, b, d, h, Ans.bit, code]
theorem value_flags (h : value E w c U = some (Ans.bit P)) (h' : value E w c' U = some (Ans.bit T)) :
    value E w (.pair .fst (.pair (both' .snd (.comp c .fst)) (.pair (ap .sub .snd (.num 1)) (.comp c' .fst)))) (pair U (num n)) =
      some (pair U (pair (Ans.bit (n ≠ 0 ∧ P)) (pair (num (n - 1)) (Ans.bit T)))) := by
  simp only [value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    Op.run, nat_num, num.injEq, h, h', ite_some]
  by_cases e : n = 0 <;> simp [e, Ans.bit, code]
theorem value_high : value E w high (pair (parts i j u v k H s N) (pair (Ans.bit I) (pair (num n) (Ans.bit T)))) =
    some (pair (pair (parts i j u v k H s N) (pair (Ans.bit I) (pair (num n) (Ans.bit T)))) (if I then four 8 n u s else four 4 0 u v)) := by
  simp only [parts, value_id, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    ite_some, bit_zero]
  by_cases e : I <;> simp only [e, not_true, not_false_iff, if_true, if_false, four]
theorem value_keys : value E w keys (pair (pair (parts i j u v k H s N) (pair (Ans.bit I) (pair (num n) (Ans.bit T)))) K) =
    some (pair (pair (pair (Ans.bit (¬ T ∧ I)) (pair (if T then four 2 0 u v else K) (num 10240))) (pair (Ans.bit I) (pair K (num 268425216))))
      (pair (num 1) (pair (num n) (pair (num u) (num s))))) := by
  simp only [parts, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    ite_some, bit_zero, Op.run, bit_nat]
  by_cases e : I <;> by_cases e' : T <;> simp [e, e', four, Ans.bit, code]
theorem value_mid (hN : Ans.cells 300 N N) (hI : I ↔ look N k ≠ 0 ∧ ¬ (i = 129 ∧ audits u) ∧ H)
    (hT : T ↔ i = 113 ∧ j = 1121 ∧ u = 7249175142880567716409634230464365 ∧ H ∧ tail (s % 2 ^ 584) Moulin.P)
    (hK : K = if I then four 8 (look N k - 1) u s else four 4 0 u v) : value E w mid (parts i j u v k H s N) =
    some (pair (pair (pair (Ans.bit (¬ T ∧ I)) (pair (if T then four 2 0 u v else K) (num 10240))) (pair (Ans.bit I) (pair K (num 268425216))))
      (pair (num 1) (pair (num (look N k - 1)) (pair (num u) (num s))))) := by
  have a : value E w named (parts i j u v k H s N) = some (pair (parts i j u v k H s N) (num (look N k))) := by
    rw [← (Ans.look_eq hN k).1]
    simp only [parts, value_id, value_comp, value_pair, value_fst, value_snd, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run]
  rw [value_comp, value_comp, value_comp, a, Option.bind_some, value_flags value_audit value_tie, ← propext hI, ← propext hT, Option.bind_some,
    value_high, Option.bind_some, value_keys, hK]
theorem value_far {a b : ℕ} : value E w (ap .add (ap .sub sY (.num a)) (ap .sub sZ (.num b))) (parts i j u v k H s N) = some (num (i - a + (j - b))) := by
  simp only [parts, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num]
end MoulinMajority.Counted.Kept.Gen
