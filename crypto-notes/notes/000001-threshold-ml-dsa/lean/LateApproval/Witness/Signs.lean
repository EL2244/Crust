import LateApproval.Proof.Honest.ThreeSigns
import LateApproval.Proof.Honest.Two
import LateApproval.Proof.Figures
import MoulinTables.Witness.Signs
import MoulinTables.Witness.Two.Signs

/-! # Honest runs behind the gate: both rows sign, the rate, and the bound is below one -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)

namespace Three.Witness
open MoulinTables MoulinTables.Witness
/-- **Both rows sign after a late approval.** Some end of the run meets all tests on both lists, and both messages are released, signed late and approved. -/
theorem rows_sign : ∀ p ∈ [large, small], ∀ (C C' S S' : Finset p.Party) (k r i : ℕ) (A : Rho × Mat) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    #S = p.T → #S' = p.T → i + 1 < k → k ≤ 16 → 11 ≤ r → ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧
      v.signers' = S' ∧ Runs C k v (A, s) ∧ ∃ e ∈ (run C C' k (fun _ => o) (A, s) (door.prompt (coordinate C v msg msg'))).support, let u := e.1.1.1
        (∃ x ∈ u.first, ∃ x' ∈ u.second, x.position = i ∧ Met (fun _ => o) (A, s) e.2 (v.first A.2 u.sums msg) (digitError r p.T₂) u.sums x ∧
          Met (fun _ => o) (A, s) e.2 (v.second A.2 u.sums x msg') (digitError r p.T₂) u.sums x') ∧
        ∀ ν, Excused C e.1.2 e.1.1.2 msg ν ∧ Excused C e.1.2 e.1.1.2 msg' ν := by
  intro p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  obtain ⟨v, s, o, a, b, c, d, runs, e, he, x, hx, x', hx', met⟩ := MoulinTables.Witness.rows_sign p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  rw [honestRun, ← run_prompt] at he
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  have ex := (signsLate p C C' k v _ _ msg msg' runs hC hf t ht).2.1
  exact ⟨v, s, o, a, b, c, d, runs, t, ht, ⟨x, hx, x', hx', met⟩, fun ν =>
    ⟨(ex ν).1 (Option.ne_none_iff_exists'.2 ⟨x, hx⟩), (ex ν).2 (Option.ne_none_iff_exists'.2 ⟨x', hx'⟩)⟩⟩
variable {p : Profile}
/-- The run from key generation on, behind the gate: the first list passes, and Verify accepts its signature with any number of hints. -/
def passes (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key); let y ← sample (followers C (v.points 0))
  let r ← (around C C' Q (door.gated (door.prompt (coordinate C { v with help := fun _ => y } (msg key.pub) (msg' key.pub))))).serve (keeper key) {}
  match r.1.1.1.first with | some o => verify call key.pub.pk (msg key.pub) o.made | none => pure False
theorem passes_eq (C C' : Finset p.Party) (Q v msg msg') : passes C C' Q v msg msg' = MoulinTables.passes C C' Q v msg msg' := by
  refine congrArg _ (funext fun key => congrArg _ (funext fun y => ?_))
  conv_rhs => rw [← transparent _ _ _ _ door (coordinate ..), Door.shut, MoulinTables.around, serve_map, serve_map, bind_map_left]
  rfl
/-- **The rate behind the gate** is that of the run with no gate. -/
theorem rate (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) (runs : ∀ key, KeyTest key.2 → Runs C Q v key) (one : v.stock = 1)
    (priced : p.Priced v.digits) (shared : (v.points 0).Shared C) : 0.53 * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg') :=
  passes_eq C C' Q v msg msg' ▸ Main.rate p C C' Q v msg msg' runs one priced shared
end Three.Witness

namespace Two.Witness
open MoulinTables (digitError KeyTest keyShare challengeShare)
open MoulinTables.Two MoulinTables.Two.Witness
/-- **Both rows in two rounds sign after a late approval.** -/
theorem rows_sign : ∀ p ∈ [large, middle], ∀ (C C' S S' : Finset p.Party) (k r i : ℕ) (A : Rho × Mat) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    #S = p.T → #S' = p.T → i + 1 < k → k ≤ 16 → 11 ≤ r → ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧
      v.signers' = S' ∧ Runs C k v (A, s) ∧ ∃ e ∈ (run C C' k (fun _ => o) (A, s) (door.prompt (coordinate C v msg msg'))).support, let u := e.1.1.1
        (∃ x ∈ u.first, ∃ x' ∈ u.second, x.position = i ∧ Met (fun _ => o) (A, s) e.2 (v.from A.2 u.sums v.signers msg 0 0) (digitError r p.T₂) u.sums x ∧
          Met (fun _ => o) (A, s) e.2 (v.from A.2 u.sums v.signers' msg' 1 (i + 1)) (digitError r p.T₂) u.sums x') ∧
        ∀ ν, Excused C e.1.2 e.1.1.2 msg ν ∧ Excused C e.1.2 e.1.1.2 msg' ν := by
  intro p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  obtain ⟨v, s, o, a, b, c, d, runs, e, he, x, hx, x', hx', met⟩ := MoulinTables.Two.Witness.rows_sign p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  rw [run_prompt] at he
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  have ex := (signsLate p C C' k v _ _ msg msg' runs hC hf t ht).2.1
  exact ⟨v, s, o, a, b, c, d, runs, t, ht, ⟨x, hx, x', hx', met⟩, fun ν =>
    ⟨(ex ν).1 (Option.ne_none_iff_exists'.2 ⟨x, hx⟩), (ex ν).2 (Option.ne_none_iff_exists'.2 ⟨x', hx'⟩)⟩⟩
variable {p : Profile}
/-- The run from key generation on, behind the gate. -/
def passes (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key); let y ← sample (followers C (v.points 0))
  let r ← (around C C' Q (door.gated (door.prompt (coordinate C { v with help := fun _ => y } (msg key.pub) (msg' key.pub))))).serve (keeper key) {}
  match r.1.1.1.first with | some o => verify call key.pub.pk (msg key.pub) o.made | none => pure False
theorem passes_eq (C C' : Finset p.Party) (Q v msg msg') : passes C C' Q v msg msg' = MoulinTables.Two.passes C C' Q v msg msg' := by
  refine congrArg _ (funext fun key => congrArg _ (funext fun y => ?_))
  conv_rhs => rw [← transparent _ _ _ _ door (coordinate ..), Door.shut, MoulinTables.Two.around, serve_map, serve_map, bind_map_left]
  rfl
/-- **The rate behind the gate** is that of the run with no gate. -/
theorem rate (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) (runs : ∀ key, KeyTest key.2 → Runs C Q v key) (one : v.stock = 1)
    (priced : p.Priced v.digits) (shared : (v.points 0).Shared C) : let r := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit) - 0.023
    0.31 ≤ r ∧ r * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg') :=
  passes_eq C C' Q v msg msg' ▸ MoulinTables.Main.rateTwo p C C' Q v msg msg' runs one priced shared
end Two.Witness

namespace Witness
open MoulinTables MoulinCores.Join
set_option exponentiation.threshold 800 in
/-- **The bound says something.** Up to `2^65` attempts and `2^128` calls and moves, at an end term of `2^-128`, it is under `2^-93` on each row, and under `2^-125.9` on
rows 2 and 2f. By a generic search among the challenges, all forgers meet the premise on the end term only under about `2^98` calls of the hash. The linear rule of security/margins.md gives it up to work `2^53` in the model Core. -/
theorem below_one (r : Row) {Q h m : ℕ} {x : ℝ} (hQ : Q ≤ 2 ^ 65) (hh : h ≤ 2 ^ 128) (hm : m ≤ 2 ^ 128) (hx : x ≤ bits 128) :
    numbers r Q h m 128 x < bits 93 ∧ (r = .two ∨ r = .twoFine → numbers r Q h m 128 x < bits 125.9) := by
  have a : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have b : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  have c : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have add := figures.2.2 h m hh hm
  have pw : (2 : ℝ) ^ (extra r + 128 / 256) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ (2 : ℝ) by cases r <;> norm_num [extra])).trans_eq (by norm_num)
  have mx : max (x + added h m) (bits 128) ≤ bits 128 + bits 210 := max_le (add_le_add hx add) (le_add_of_nonneg_right (bits_pos _).le)
  have main : 2 ^ (extra r + 128 / 256) * max (x + added h m) (bits 128) ≤ 4 * (bits 128 + bits 210) :=
    mul_le_mul pw mx ((bits_pos _).le.trans (le_max_right ..)) (by norm_num)
  have fl (n : ℕ) (e : r.farBits = n) : r.floor Q h m ≤ 1 / 2 ^ 204 + 2 ^ 66 * (1 / 2 ^ n) := by
    have : bits (n : ℝ) = 1 / 2 ^ n := by rw [bits, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]
    simp only [Row.floor, e, this, bits_ofNat 217, bits_ofNat 299, bits_ofNat 333, bits_ofNat 490]
    calc _ ≤ 1 / 2 ^ 217 + 1 / 2 ^ 299 + (2 ^ 128 + 1) * (1 / 2 ^ 333) + ((2 : ℝ) ^ 128 + 2 ^ 18 * (2 ^ 128 + 1)) * (2 ^ 128 + 1) * (1 / 2 ^ 490) +
          2 * 2 ^ 65 * (1 / 2 ^ n) := by gcongr
      _ ≤ _ := add_le_add (by norm_num) (by norm_num)
  have lo : 1.06 * (1 / 2 ^ 126) ≤ bits 125.9 := by
    have : (1.06 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      have := Real.log_two_gt_d9
      exact le_trans (by norm_num at *; linarith) (Real.add_one_le_exp _)
    rw [← bits_ofNat 126, bits, bits, show (-125.9 : ℝ) = 0.1 + -126 by norm_num, Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [bits_ofNat 128, bits_ofNat 210] at main
  rw [numbers, bits_ofNat 128, bits_ofNat 93]
  cases r with
  | two => have := fl 526 (by norm_num [Row.farBits]); exact ⟨by norm_num at *; linarith, fun _ => lt_of_lt_of_le (by norm_num at *; linarith) lo⟩
  | twoFine => have := fl 700 (by norm_num [Row.farBits]); exact ⟨by norm_num at *; linarith, fun _ => lt_of_lt_of_le (by norm_num at *; linarith) lo⟩
  | three => have := fl 160 (by norm_num [Row.farBits]); exact ⟨by norm_num at *; linarith, by simp⟩
  | twoSmall => have := fl 160 (by norm_num [Row.farBits]); exact ⟨by norm_num at *; linarith, by simp⟩
end Witness

end LateApproval
