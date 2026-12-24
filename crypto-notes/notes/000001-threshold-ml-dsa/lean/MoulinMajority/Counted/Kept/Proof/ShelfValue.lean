import MoulinMajority.Counted.Kept.Proof.ShelfValueEnd
open Cost Cost.Kept MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs.Ans
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Kept.Gen
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Cost.Kept (Table value)
open Cost.Kept.Sound
open MoulinMajority.Counted.Programs.Ans (bit look)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN
open MoulinMajority.Counted.Forgery.Ans (headP nameN restN)
variable {E : Library} {w : Kept.Table} {N S t K u : Val} {i j k l m p x y z : ℕ} {H : Prop}

theorem mod_add (z i j : ℕ) : z % 2 ^ (i + j) = z % 2 ^ i + 2 ^ i * (z / 2 ^ i % 2 ^ j) := by rw [pow_add, Nat.mod_mul]
theorem div_div (z i j : ℕ) : z / 2 ^ i / 2 ^ j = z / 2 ^ (i + j) := by rw [Nat.div_div_eq_div_mul, pow_add]
theorem mod_div (z i j : ℕ) : z % 2 ^ (i + j) / 2 ^ i = z / 2 ^ i % 2 ^ j := by rw [pow_add, Nat.mod_mul_right_div_self]
theorem mod_mod (z : ℕ) (h : i ≤ j) : z % 2 ^ j % 2 ^ i = z % 2 ^ i := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)
theorem block_top (z i : ℕ) : z / 2 ^ i % 2 ^ 1088 / 2 ^ 536 = z / 2 ^ (i + 536) % 2 ^ 552 := by rw [← div_div]; exact mod_div _ 536 552
theorem block_name (z : ℕ) : z % 2 ^ 1088 / 2 ^ 24 % 2 ^ 512 = z / 2 ^ 24 % 2 ^ 512 :=
  (congrArg (· % 2 ^ 512) (mod_div z 24 1064)).trans (mod_mod _ (by decide))
theorem rejoin (x i j : ℕ) : x % 2 ^ i + x / 2 ^ i % 2 ^ j * 2 ^ i = x % 2 ^ (i + j) := by rw [mod_add, mul_comm]

theorem value_first {a b c d e f g : ℕ} : value E w (.pair (.pair (.pair (ap .low (ap .add (ap .low (ap .shr block (.num a)) (.num b)) (.num c)) (.num d))
    (ap .eq (ap .low block (.num e)) (.num f))) (ap .shr block (.num g))) (.pair block (.num 0))) (pair (pair u (num x)) t) =
    some (pair (pair (pair (num ((x / 2 ^ a % 2 ^ b + c) % 2 ^ d)) (Programs.Ans.bit (x % 2 ^ e = f))) (num (x / 2 ^ g))) (pair (num x) (num 0))) := by
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num,
    num.injEq]
  simp only [Programs.Ans.bit, code]; congr
theorem value_later {a b c : ℕ} : value E w (.pair (.pair (.comp .fst carry) (ap .shr block (.num a)))
    (.pair block (.pair (ap .add (.comp .snd carry) (ap .shl (ap .low block (.num b)) (.num c))) (.num 0)))) (pair (pair u (num x)) (pair (pair K (num p)) t)) =
    some (pair (pair K (num (x / 2 ^ a))) (pair (num x) (pair (num (p + x % 2 ^ b * 2 ^ c)) (num 0)))) := by
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num]
theorem value_none {c c' : Code} : value E w (.ite carry c c') (pair u (pair (num 0) t)) = value E w c' (pair u (pair (num 0) t)) := by
  simp only [value_ite, value_comp, value_fst, value_snd, Option.bind_some, fst_pair, snd_pair, if_true]
theorem value_some {c c' : Code} : value E w (.ite carry c c') (pair u (pair (pair K S) t)) = value E w c (pair u (pair (pair K S) t)) := by
  simp only [value_ite, value_comp, value_fst, value_snd, Option.bind_some, fst_pair, snd_pair, reduceCtorEq, if_false]
theorem kept_succ {C : _root_.Cost.Kept.Chain} {v : Val} {Λ : ℕ → ℕ} (h : C.kept E w z t m = some (u, Λ))
    (h' : value E (_root_.Cost.Kept.through m Λ w) C.step (pair (pair (num m) (num (z / 2 ^ (1088 * m) % 2 ^ 1088))) (pair u t)) = some v) :
    C.kept E w z t (m + 1) = some (v.fst, fun i => Λ i + 2 ^ (1088 * m) * ((snd^[i] v.snd).fst.nat % 2 ^ 1088)) := by
  rw [Chain.kept, h, Option.bind_some, h']; rfl
theorem kept_eq (m : ℕ) : ∃ Λ, chainS.kept E w z (num 0) (m + 1) =
    some (pair (pair (num ((z / 2 ^ 24 % 2 ^ 512 + 2 ^ 512) % 2 ^ 513)) (Programs.Ans.bit (Ans.headP z))) (num (z / 2 ^ (1088 * m + 536) % 2 ^ 552)), Λ) ∧
    Λ 0 = z % 2 ^ (1088 * (m + 1)) ∧ Λ 1 = 2 ^ 1088 * (z / 2 ^ 536 % 2 ^ (1088 * m)) := by
  induction m with
  | zero =>
    refine ⟨_, (kept_succ (u := num 0) (Λ := 0) rfl (value_none.trans value_first)).trans (congrArg some (Prod.ext ?_ rfl)), ?_, ?_⟩
    · rw [fst_pair, block_top, Nat.mul_zero, pow_zero, Nat.div_one, block_name, mod_mod _ (by decide)]; rfl
    · simp only [Function.iterate_zero, id, fst_pair, snd_pair, nat_num, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_mod, Pi.zero_apply, Nat.zero_add,
        Nat.one_mul, Nat.mul_one]
    · simp only [Function.iterate_one, snd_pair, Val.fst, nat_num, Nat.mul_zero, pow_zero, Nat.mod_one, Pi.zero_apply, Nat.zero_mod, Nat.add_zero]
  | succ m ih =>
    obtain ⟨Λ, e, e0, e1⟩ := ih
    refine ⟨_, (kept_succ e (value_some.trans value_later)).trans (congrArg some (Prod.ext ?_ rfl)), ?_, ?_⟩
    · rw [fst_pair, block_top]
    · simp only [Function.iterate_zero, id, fst_pair, snd_pair, nat_num, Nat.mod_mod, e0]
      rw [Nat.mul_succ 1088 (m + 1), mod_add]
    · simp only [Function.iterate_one, fst_pair, snd_pair, nat_num, e1]
      rw [mod_mod _ (by decide : 536 ≤ 1088), show 1088 * (m + 1) = 1088 * m + 536 + 552 by omega, ← div_div z (1088 * m + 536) 552, rejoin,
        Nat.mod_mod, show 1088 * m + 536 + 552 = 1088 * m + (552 + 536) by omega, mod_add (z / 2 ^ 536), div_div, add_comm 536, pow_add, Nat.mul_add,
        mul_comm (2 ^ (1088 * m)) (2 ^ (552 + 536)), Nat.mul_assoc]

theorem value_long {a : ℕ} : value E w (.pair sizes (.pair tops (.pair (.comp .fst carry) (.pair (ap .add (.comp .snd carry) (ap .shl topZ (.num a))) names))))
    (pair (pair (pair (num 0) (pair (num i) (num j))) (pair (num 0) (pair (num k) (num l)))) (pair (pair (pair K (Programs.Ans.bit H)) (num p)) (pair N t))) =
    some (parts i j k l K H (p + l * 2 ^ a) N) := by
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num, parts]
theorem value_brief {a b c d e f g : ℕ} : value E w (.pair sizes (.pair tops (.pair
    (.pair (ap .low (ap .add (ap .add (ap .low (ap .shr topZ (.num a)) (.num b)) (.ite (ap .sub (.comp .snd sizes) (.num g)) (.num c) (.num 0)))
      (ap .sub (ap .eq (ap .low topZ (.num e)) (.num f)) (ap .eq (ap .low topZ (.num e)) (.num f)))) (.num d)) (ap .eq (ap .low topZ (.num e)) (.num f)))
    (.pair (.ite (ap .sub (.comp .snd sizes) (.num g)) (ap .shr topZ (.num g)) (.num 1)) names))))
    (pair (pair (pair (num 0) (pair (num i) (num j))) (pair (num 0) (pair (num k) (num l)))) (pair u (pair N t))) =
    some (parts i j k l (num ((l / 2 ^ a % 2 ^ b + if j ≤ g then 0 else c) % 2 ^ d)) (l % 2 ^ e = f) (if j ≤ g then 1 else l / 2 ^ g) N) := by
  simp only [value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run,
    nat_num, parts, num.injEq, ite_some, ite_num, Nat.sub_self, Nat.add_zero, Nat.sub_eq_zero_iff_le]
  simp only [Programs.Ans.bit, code]; congr
theorem link (hN : Programs.Ans.cells 300 N N) (hy : y ≠ 0) (hz : z ≠ 0) (h : blocks y + blocks z ≠ 0) (w : Kept.Table) :
    ∃ u ∈ chainS.kept E (fun _ => none) z (num 0) (blocks z),
      value E (through S 0 y 0 (blocks z) u.2 w) fin
        (pair (pair (pair (num 0) (pair (num y.size) (num z.size))) (pair (num 0) (pair (num (top y)) (num (top z))))) (pair u.1 (pair N (pair S t)))) =
      value E w Ans.genS (pair (pair (num 12) (pair (num y) (num z))) (pair N (pair S t))) := by
  rw [value_genS hN hz]
  have P := past_zero' (y := z) (n := 536)
  have T := low_top z
  have U : top z = z / 2 ^ (1088 * blocks z) := rfl
  have B : blocks z = (z.size - 1) / 1088 := rfl
  generalize blocks z = m at *
  cases m with
  | zero =>
    have e : top z = z := by rw [U, Nat.mul_zero, pow_zero, Nat.div_one]
    have r : (if z.size ≤ 536 then 1 else top z / 2 ^ 536) = Ans.restN z := by rw [Ans.restN, Ans.pick, e]; exact if_congr P.symm rfl rfl
    refine ⟨(num 0, 0), rfl, ?_⟩
    rw [value_comp, value_none, value_brief, Option.bind_some, r]
    refine (congrArg (fun H => value E _ _ (parts _ _ _ _ _ H _ N)) (show _ = Ans.headP z by rw [e]; rfl)).trans
      (value_end hN hz ?_ ?_ ?_ (fun q => by omega) ?_)
    · rw [e, Nat.mul_zero, pow_zero, Nat.one_mul]; exact Nat.zero_add z
    · unfold Ans.restN Ans.pick; split_ifs with q; exacts [one_ne_zero, q]
    · change 0 / _ + _ = _
      rw [Nat.zero_div, Nat.zero_add, Nat.zero_sub, Nat.mul_zero, pow_zero, Nat.one_mul]
    · rw [e, nameN, Ans.pick, if_congr P.symm rfl rfl]; rfl
  | succ m =>
    obtain ⟨Λ, e, e0, e1⟩ := kept_eq (E := E) (w := fun _ => none) (z := z) m
    have q : pastN z 536 ≠ 0 := fun q => by have := P.1 q; omega
    have s : z / 2 ^ (1088 * m + 536) % 2 ^ 552 + top z * 2 ^ 552 = z / 2 ^ (1088 * m + 536) := by
      rw [U, show 1088 * (m + 1) = 1088 * m + 536 + 552 by omega, ← div_div z (1088 * m + 536) 552]; exact Nat.mod_add_div' ..
    refine ⟨_, e, ?_⟩
    rw [value_comp, value_some, value_long, Option.bind_some]
    refine value_end (Λ := Λ) hN hz (by rw [e0]; exact T) (fun q => ?_) ?_ (fun q => ?_) ?_
    · exact Nat.mul_ne_zero (top_ne hz) (by positivity) (Nat.eq_zero_of_add_eq_zero_left q)
    · rw [s, e1, Nat.mul_div_cancel_left _ (by positivity), Nat.add_sub_cancel, Ans.restN, Ans.pick, if_neg q, add_comm (1088 * m), ← div_div]
      exact Nat.mod_add_div ..
    · rw [s, show m = 0 by omega]; rfl
    · rw [nameN, Ans.pick, if_neg q]; rfl
end MoulinMajority.Counted.Kept.Gen
