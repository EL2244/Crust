import Moulin.Model.Functions
open Moulin Moulin.Proof
namespace Refine.MoulinMajorityFull

def le256 : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * le256 bs

def rhoPass (P : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | b :: bs, c => (c + b * P) % 256 :: rhoPass P bs ((c + b * P) / 256)

def rhoLoop (P : ℕ) (digits : List ℕ) : List ℕ :=
  digits.foldr (fun d bytes => rhoPass P bytes d) (List.replicate 32 0)

def horner (P : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldr (fun d acc => d + P * acc) 0

theorem length_rhoPass (P : ℕ) : ∀ (bs : List ℕ) (c : ℕ), (rhoPass P bs c).length = bs.length
  | [], _ => rfl
  | _ :: bs, c => by simp [rhoPass, length_rhoPass P bs]

theorem length_rhoLoop (P : ℕ) (digits : List ℕ) : (rhoLoop P digits).length = 32 := by
  induction digits with
  | nil => simp [rhoLoop]
  | cons d ds ih => simpa [rhoLoop, length_rhoPass] using ih

theorem low_add_mod (a k n : ℕ) (ha : a < 256) :
    (a + 256 * k) % 256 ^ (n + 1) = a + 256 * (k % 256 ^ n) := by
  have hk := Nat.div_add_mod k (256 ^ n)
  have hlt : k % 256 ^ n < 256 ^ n := Nat.mod_lt _ (by positivity)
  have e : a + 256 * k = a + 256 * (k % 256 ^ n) + 256 ^ (n + 1) * (k / 256 ^ n) := by
    rw [pow_succ]; nth_rw 1 [← hk]; ring
  have lt : a + 256 * (k % 256 ^ n) < 256 ^ (n + 1) := by
    rw [pow_succ]
    have : k % 256 ^ n + 1 ≤ 256 ^ n := hlt
    nlinarith
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

theorem le256_rhoPass (P : ℕ) : ∀ (bs : List ℕ) (c : ℕ),
    le256 (rhoPass P bs c) = (c + P * le256 bs) % 256 ^ bs.length
  | [], c => by simp [rhoPass, le256, Nat.mod_one]
  | b :: bs, c => by
    simp only [rhoPass, le256, List.length_cons]
    rw [le256_rhoPass P bs, ← low_add_mod _ _ _ (Nat.mod_lt _ (by norm_num))]
    congr 1
    have := Nat.mod_add_div (c + b * P) 256
    nlinarith [this]

theorem rhoPass_lt (P : ℕ) : ∀ (bs : List ℕ) (c : ℕ), ∀ x ∈ rhoPass P bs c, x < 256
  | [], _ => by simp [rhoPass]
  | b :: bs, c => by
    intro x hx
    simp only [rhoPass, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by norm_num)
    · exact rhoPass_lt P bs _ x hx

theorem rhoLoop_lt (P : ℕ) (digits : List ℕ) : ∀ x ∈ rhoLoop P digits, x < 256 := by
  cases digits with
  | nil => intro x hx; simp [rhoLoop] at hx; omega
  | cons d ds => exact rhoPass_lt P _ d

theorem le256_rhoLoop (P : ℕ) (digits : List ℕ) : le256 (rhoLoop P digits) = horner P digits % 256 ^ 32 := by
  induction digits with
  | nil =>
    have : le256 (List.replicate 32 0) = 0 := by simp [List.replicate, le256]
    rw [show rhoLoop P [] = List.replicate 32 0 from rfl, this]
    simp [horner]
  | cons d ds ih =>
    have hl : (rhoLoop P ds).length = 32 := length_rhoLoop P ds
    change le256 (rhoPass P (rhoLoop P ds) d) = (d + P * horner P ds) % 256 ^ 32
    rw [le256_rhoPass, hl, ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem getD_of_le256 : ∀ (bs : List ℕ) (_ : ∀ x ∈ bs, x < 256) (i : ℕ),
    bs.getD i 0 = le256 bs / 256 ^ i % 256
  | [], _, i => by simp [le256]
  | b :: bs, h, 0 => by
    have hb := h b (by simp)
    simp [le256, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  | b :: bs, h, i + 1 => by
    have hb := h b (by simp)
    have ih := getD_of_le256 bs (fun x hx => h x (by simp [hx])) i
    simp only [List.getD_cons_succ, le256, ih]
    congr 1
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hb, zero_add]

theorem digit_of_mod (x i : ℕ) (hi : i < 32) : x % 256 ^ 32 / 256 ^ i % 256 = x / 256 ^ i % 256 := by
  have e : (256 : ℕ) ^ 32 = 256 ^ i * 256 ^ (32 - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 256 (by omega)

theorem horner_ofFn (P : ℕ) : ∀ (n : ℕ) (f : Fin n → ℕ), horner P (List.ofFn f) = ∑ j : Fin n, f j * P ^ j.val
  | 0, f => by simp [horner]
  | n + 1, f => by
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change f 0 + P * horner P (List.ofFn fun i => f i.succ) = _
    rw [horner_ofFn P n, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

def rhoDigits (ω : Omega) : List ℕ := List.ofFn fun j : Fin 10 => (ω (j.castLE (by decide))).val

theorem rhoLoop_eq_rhoOf (ω : Omega) (i : Fin 32) :
    (rhoLoop Moulin.P (rhoDigits ω)).getD i 0 = (rhoOf ω i).val := by
  rw [getD_of_le256 _ (rhoLoop_lt _ _), le256_rhoLoop, rhoDigits, horner_ofFn, digit_of_mod _ _ i.isLt]
  simp [rhoOf]

theorem carry_step (P c b : ℕ) (hc : c < 2 * P) (hb : b < 256) :
    c + b * P < 258 * P ∧ (c + b * P) / 256 < 2 * P := by
  have h1 : c + b * P < 258 * P := by nlinarith
  refine ⟨h1, ?_⟩
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  nlinarith

theorem sum_fits : 258 * Moulin.P < 2 ^ 128 := by norm_num [Moulin.P]

end Refine.MoulinMajorityFull
