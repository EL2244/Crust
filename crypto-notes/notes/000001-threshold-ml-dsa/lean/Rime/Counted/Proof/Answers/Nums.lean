import Rime.Counted.Proof.Answers.ShaLay
import Rime.Counted.Proof.Answers.Typed
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Finset
open Rime (Row bits)

def Tier.zero : Tier := ⟨0, 0, 0, 0, 0, 0, 0⟩
def Tier.add (S T : Tier) : Tier := ⟨S.u + T.u, S.r + T.r, S.rr + T.rr, S.g + T.g, S.s + T.s, S.sa + T.sa, S.sg + T.sg⟩
def Tier.le (S T : Tier) : Bool := S.u + 10 ≤ T.u && S.r ≤ T.r && S.rr ≤ T.rr && S.g ≤ T.g && S.s ≤ T.s && S.sa ≤ T.sa && S.sg ≤ T.sg
def upto (l : List (ℕ × Tier)) (w : ℕ) : Tier := l.foldr (fun e r => if w < e.1 then r else e.2.add r) .zero
def nums (calls : ℕ) (st h₀ h₁ : List ℕ) (T₀ T₁ : List (ℕ × Tier)) (i : ℕ) : ℕ :=
  if i = 3 then calls else if i < 60 then st.getD (i - 46) 0 else let k := (i - 60) % 80
    if k < 4 then (if i < 140 then h₀ else h₁).getD k 0 else let e := (if i < 140 then T₀ else T₁).getD ((k - 4) / 12) (0, .zero)
      [e.1, 0, e.2.u, 0, e.2.r, 0, e.2.rr, e.2.g, e.2.s, e.2.sa, e.2.sg].getD ((k - 4) % 12) 0
def Prints (c v : ℕ → ℕ) : Prop := ∀ i, i = 3 ∨ 46 ≤ i ∧ i < 54 ∨ 60 ≤ i ∧ i < 216 → c i = v i
def rhoBits (n : ℕ) : ℕ := 8 * (144 + 32 * n) + 1
def marks (n : ℕ) (sis : Bool) : List ℕ := if sis then [0, 1489, 1617, rhoBits n, 6657] else [0, 1489, 1569, 1617, rhoBits n, 6657]
def adds : ℕ → Bool → Bool → List Tier
  | 2, false, _ => [⟨10700, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨8200, 0, 0, 1, 0, 0, 0⟩, ⟨9400, 0, 0, 0, 3264, 0, 0⟩, ⟨14400, 0, 0, 0, 2176, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩]
  | 3, false, _ => [⟨10700, 0, 0, 1, 3264, 0, 1⟩, ⟨18200, 523, 2, 1, 6528, 0, 1⟩, ⟨10700, 0, 0, 1, 0, 0, 0⟩, ⟨12900, 0, 0, 0, 3264, 0, 0⟩, ⟨15500, 0, 0, 0, 2176, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩]
  | 4, false, _ => [⟨10700, 0, 0, 1, 3264, 0, 1⟩, ⟨18200, 523, 2, 1, 6528, 0, 1⟩, ⟨14300, 0, 0, 1, 0, 0, 0⟩, ⟨16500, 0, 0, 0, 3264, 0, 0⟩, ⟨16500, 0, 0, 0, 2176, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩]
  | _, false, _ => [⟨10800, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨24600, 0, 0, 1, 0, 0, 0⟩, ⟨20100, 0, 0, 0, 3264, 0, 0⟩, ⟨24500, 0, 0, 1, 2176, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩]
  | 2, true, false => [⟨15000, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨8200, 0, 0, 1, 0, 0, 0⟩, ⟨24300, 1533, 2, 0, 10880, 1088, 0⟩, ⟨41700, 0, 0, 1, 3264, 0, 0⟩, ⟨34800, 8716, 2, 0, 2176, 0, 0⟩]
  | 3, true, false => [⟨15300, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨10700, 0, 0, 1, 0, 0, 0⟩, ⟨30300, 1533, 2, 0, 13056, 1088, 0⟩, ⟨54000, 0, 0, 1, 3264, 0, 0⟩, ⟨34800, 8716, 2, 0, 2176, 0, 0⟩]
  | 4, true, false => [⟨15500, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨14400, 0, 0, 1, 0, 0, 0⟩, ⟨36400, 1533, 2, 0, 15232, 1088, 0⟩, ⟨67000, 0, 0, 2, 3264, 0, 0⟩, ⟨34800, 8716, 2, 0, 2176, 0, 0⟩]
  | _, true, false => [⟨15800, 0, 0, 1, 3264, 0, 1⟩, ⟨18100, 523, 2, 1, 6528, 0, 1⟩, ⟨24600, 0, 0, 1, 0, 0, 0⟩, ⟨42700, 1533, 2, 0, 17408, 1088, 0⟩, ⟨87300, 0, 0, 3, 3264, 0, 0⟩, ⟨34800, 8716, 2, 0, 2176, 0, 0⟩]
  | 2, true, true => [⟨19800, 0, 0, 2, 7616, 0, 2⟩, ⟨26300, 523, 2, 2, 6528, 0, 1⟩, ⟨24300, 1533, 2, 0, 10880, 1088, 0⟩, ⟨41700, 0, 0, 1, 3264, 0, 0⟩, ⟨32500, 8716, 2, 0, 0, 0, 0⟩]
  | 3, true, true => [⟨20100, 0, 0, 2, 7616, 0, 2⟩, ⟨28800, 523, 2, 2, 6528, 0, 1⟩, ⟨30300, 1533, 2, 0, 13056, 1088, 0⟩, ⟨54000, 0, 0, 1, 3264, 0, 0⟩, ⟨32500, 8716, 2, 0, 0, 0, 0⟩]
  | 4, true, true => [⟨20300, 0, 0, 2, 7616, 0, 2⟩, ⟨32500, 523, 2, 2, 6528, 0, 1⟩, ⟨36400, 1533, 2, 0, 15232, 1088, 0⟩, ⟨67000, 0, 0, 2, 3264, 0, 0⟩, ⟨32500, 8716, 2, 0, 0, 0, 0⟩]
  | _, true, true => [⟨20600, 0, 0, 2, 7616, 0, 2⟩, ⟨42700, 523, 2, 2, 6528, 0, 1⟩, ⟨42700, 1533, 2, 0, 17408, 1088, 0⟩, ⟨87300, 0, 0, 3, 3264, 0, 0⟩, ⟨32500, 8716, 2, 0, 0, 0, 0⟩]
def coins (k : ℕ) : Tier := ⟨k * perDig, 0, 0, 2 * k, 0, 0, 0⟩
def more (sis : Bool) (k : ℕ) : List Tier := if sis then [⟨57200, 0, 0, 0, 0, 0, 0⟩, .zero, .zero, coins k, .zero] else [.zero, .zero, .zero, .zero, coins k, .zero]
def table (ρ : Row) (up sis : Bool) (k : ℕ) : List (ℕ × Tier) :=
  (marks ρ.n sis).zip (List.zipWith .add (adds ρ.n up sis) (more sis k)) ++ if sis then [(pubBits ρ, ⟨2250000, 0, 0, 0, 0, 0, 0⟩)] else []
def longOf (ρ : Row) : ℕ := 100 + 4448 * ρ.n.choose (ρ.t - 1) + 32 * ρ.n + 192 * bits ρ.t * (ρ.K + 4)
def wholeOf (ρ : Row) : ℕ := (8 * longOf ρ + 1087) / 1088
def shaSteps (ρ : Row) (sis : Bool) (k : ℕ) : List ℕ :=
  [600020 + 517000 * sis.toNat + (104 + 16 * k) * longOf ρ + 3020 * k, 5 + 81 * sis.toNat, 5 + k + (2 + k) * wholeOf ρ, 1 + sis.toNat]
def ownTier' : Tier := ⟨1370, 0, 0, 1, 1344, 0, 1⟩
def patchTier' : Tier := ⟨45610, 0, 0, 1, 41664, 0, 1⟩
def kemNums (ρ : Row) := nums 1 [10770, 3, 8, 1, 20 + 8 * longOf ρ, 3, wholeOf ρ, 1] [2, 0, 1, 0] [2, 0, 1, 0] [(0, ownTier')] [(0, ⟨1120, 0, 0, 1, 1088, 0, 1⟩)]
def prfNums (ρ : Row) := nums 2 ([10770, 3, 8, 1] ++ shaSteps ρ false 0) [2, 0, 1, 0] [3, 0, 1, 0] [(0, ownTier')] (table ρ false false 0)
def keyNums (ρ : Row) := nums (ρ.t + 1) ([13610, 7, 8, 1] ++ shaSteps ρ false (ρ.t - 1)) [3, 0, 1, 0] [3, 0, 1, 0] [(0, patchTier')] (table ρ true false (ρ.t - 1))
def sisNums (ρ : Row) := nums (ρ.t + 1) ([13610, 7, 8, 1] ++ shaSteps ρ true (ρ.t - 1)) [3, 0, 1, 0] [8, 1, 2, 0] [(0, patchTier')] (table ρ true true (ρ.t - 1))

variable {a g q w j : ℕ} {S T : Tier} {l l' : List (ℕ × Tier)} {c : ℕ → ℕ}
theorem at_add : (S.add T).at a g q = S.at a g q + T.at a g q := by simp only [Tier.at, Tier.add]; ring
theorem at_zero : Tier.zero.at a g q = 0 := by simp [Tier.at, Tier.zero]
theorem at_le (h : S.le T) : S.at a g q + 10 ≤ T.at a g q := by
  simp only [Tier.le, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have : (S.r + S.rr * a) * a + S.g * g + (S.s + S.sa * a + S.sg * g) * q ≤ (T.r + T.rr * a) * a + T.g * g + (T.s + T.sa * a + T.sg * g) * q := by gcongr
  unfold Tier.at; omega
theorem upto_cons {e} : (upto (e :: l) w).at a g q = (if w < e.1 then 0 else e.2.at a g q) + (upto l w).at a g q := by
  rw [upto, List.foldr_cons]; split_ifs; exacts [(Nat.zero_add _).symm, at_add]
theorem upto_mono {θ} (h : θ ≤ w) : ∀ l, (upto l θ).at a g q ≤ (upto l w).at a g q
  | [] => le_rfl | e :: l => by have := upto_mono h l; rw [upto_cons, upto_cons]; split_ifs <;> omega
theorem upto_append : ∀ l, (upto (l ++ l') w).at a g q = (upto l w).at a g q + (upto l' w).at a g q
  | [] => by rw [List.nil_append, show upto [] w = .zero from rfl, at_zero, Nat.zero_add]
  | e :: l => by rw [List.cons_append, upto_cons, upto_cons, upto_append l, Nat.add_assoc]
theorem upto_zip : ∀ (m : List ℕ) (A B : List Tier), A.length = B.length →
    (upto (m.zip (List.zipWith .add A B)) w).at a g q = (upto (m.zip A) w).at a g q + (upto (m.zip B) w).at a g q
  | [], _, _, _ | _ :: _, [], [], _ => by simp [upto, at_zero]
  | i :: m, x :: A, y :: B, h => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, upto_cons, upto_zip m A B (by simpa using h), at_add]; split_ifs <;> omega
theorem upto_sum : ∀ (l : List (ℕ × Tier)) n, l.length ≤ n →
    ∑ t ∈ range n, (if w < (l.getD t (0, .zero)).1 then 0 else (l.getD t (0, .zero)).2.at a g q) = (upto l w).at a g q
  | [], n, _ => by simp [upto, at_zero]
  | e :: l, n + 1, h => by rw [sum_range_succ', upto_cons, ← upto_sum l n (by simpa using h), Nat.add_comm]; rfl
variable {k : ℕ} {st h₀ h₁ : List ℕ} {T₀ T₁ : List (ℕ × Tier)} (h : Prints c (nums k st h₀ h₁ T₀ T₁))
include h
theorem units_eq {p} (hj : j < 2) (l : (if j = 0 then T₀ else T₁).length ≤ 6) : units c a g j w p = let H := if j = 0 then h₀ else h₁
    H.getD 0 0 * w + H.getD 1 0 * w * w.size + H.getD 2 0 * g * ((w + H.getD 3 0) / 1088) + (upto (if j = 0 then T₀ else T₁) w).at a g (p - 1) := by
  have e (n) (hn : n < 76) : c (60 + 80 * j + n) = nums k st h₀ h₁ T₀ T₁ (60 + 80 * j + n) := h _ (by omega)
  rw [← upto_sum _ 6 l, units]
  simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  refine congrArg₂ _ (by interval_cases j <;> rfl) (sum_congr rfl fun t ht => ?_)
  have ht := mem_range.1 ht
  simp (disch := omega) only [e]
  interval_cases j <;> interval_cases t <;> simp [nums, Tier.at]
theorem steps_eq {y ℓ} (hj : j < 2) : steps y c j ℓ = st.getD (4 * j) 0 + st.getD (4 * j + 1) 0 * ℓ + y.g * (st.getD (4 * j + 2) 0 + st.getD (4 * j + 3) 0 * (ℓ / 1088)) := by
  rw [steps, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  interval_cases j <;> rfl
theorem calls_eq : c 3 = k := h 3 (.inl rfl)
end Rime.Counted.Answers
