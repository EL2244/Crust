import Cost.Proof.Wire
import Rime.Counted.Proof.Answers.Typed
open Cost Cost.Circuit Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Cost.Flat
open Rime
open Common (Bytes)
open Cost.Data (code)
open Rime.Counted.Strings (nearIn pubHead underCode underOver)
variable {x : Caps} {E : Library} {v : Val}

theorem _root_.Cost.Flat.To.of_eq {c : Code} {w w' : Val} {m : ℕ} (h : To E v c w m) (e : w = w') : To E v c w' m := e ▸ h
def windV (z s n h R U : ℕ) : Val := pair (num z) (pair (num s) (pair (num n) (pair (num h) (pair (num R) (num U)))))
def windAt (z s n h R U : ℕ) : ℕ → ℕ | 0 => z | 1 => s | 2 => n | 3 => h | 4 => R | 5 => U | _ => 0
theorem wind_reads {z s n h R U : ℕ} (h0 : z.size ≤ 1) (h1 : s.size ≤ 2048) (h2 : n.size ≤ 65) (h3 : h.size ≤ 208) (h4 : R.size ≤ 3200) (h5 : U.size ≤ 1) :
    Reads E windCx winds (fun _ => 0) (windAt z s n h R U) (fun _ _ => 0) (windV z s n h R U) := by
  refine ⟨fun i => ?_, fun t u _ => ⟨.lit 0, le_rfl⟩⟩
  match i with
  | 0 => exact ⟨(To.now (j := 3) rfl).le (by decide), h0⟩
  | 1 => exact ⟨(To.now (j := 5) rfl).le (by decide), h1⟩
  | 2 => exact ⟨(To.now (j := 7) rfl).le (by decide), h2⟩
  | 3 => exact ⟨(To.now (j := 9) rfl).le (by decide), h3⟩
  | 4 => exact ⟨(To.now (j := 11) rfl).le (by decide), h4⟩
  | 5 => exact ⟨(To.now (j := 11) rfl).le (by decide), h5⟩
  | i + 6 => exact ⟨(To.lit 0).le (by decide), le_rfl⟩
theorem typed_wind {z s n h R U : ℕ} : (typedX (rowOf x)).val 0 (windAt z s n h R U) (fun _ _ => 0) =
    if nearIn x s n h (slice R 10 8) R ∨ pubHead x s n h ∧ U ≠ 0 then 1 else 0 := yes_typed
def amount (t p n : ℕ) : ℕ := if p % 2 ^ 208 = spell "rime/masked-65/session" then n - (144 + t) else n - (n - p / 2 ^ 1168 % 2 ^ 64)
theorem near_window {p n : ℕ} : nearIn x (p % 2 ^ 2048) n (p % 2 ^ 208) (slice p (154 + (n - (n - slice (p % 2 ^ 2048) 146 8))) 8) (slice p (n - ctTail x) 400) ↔
    nearIn x (p % 2 ^ 2048) n (p % 2 ^ 208) (slice (p / 2 ^ 1152 / 2 ^ (amount (ctTail x) p n * 2 ^ 3) % 2 ^ 3200) 10 8)
      (p / 2 ^ 1152 / 2 ^ (amount (ctTail x) p n * 2 ^ 3) % 2 ^ 3200) := by
  have e : p / 2 ^ 1152 / 2 ^ (amount (ctTail x) p n * 2 ^ 3) % 2 ^ 3200 = slice p (144 + amount (ctTail x) p n) 400 := by
    rw [slice, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega
  have d : spell "rime/keygen/view" ≠ spell "rime/masked-65/session" := by decide +kernel
  rw [e, slice_slice (by decide), slice_low (N := 2048) (a := 146) (by decide)]
  unfold nearIn
  refine and_congr_right' (and_congr_right' (or_congr_right (or_congr_right (and_congr_right' (or_congr_right (or_congr ?_ ?_))))))
  · refine and_congr_right fun h => ?_
    rw [amount, if_neg (h ▸ d), show 144 + (n - (n - p / 2 ^ 1168 % 2 ^ 64)) + 10 = 154 + (n - (n - slice p 146 8)) by unfold slice; omega]
  · refine and_congr_right fun h => and_congr_right' (and_congr_right' (and_congr_right fun c => ?_))
    rw [amount, if_pos h, show 144 + (n - (144 + ctTail x)) = n - ctTail x by omega]
theorem to_images (r : x.ρ ∈ Rime.rows) {u : Val} {p : ℕ} : To E (pair u (pair (pair (num 0) (pair (num 1) (num p))) v)) (imagesC x)
    (num (if p / 2 ^ (8 * (pubStart x + pubImages x)) % 2 ^ 1 = 0 then 0 else if under23 14 (slice p (pubStart x) (pubImages x)) then 1 else 0)) (62 * p.size + 250) := by
  obtain ⟨o, f1, f2⟩ := row_facts r
  have : pubStart x + pubImages x < 2 ^ 16 := o.pub
  have S : To E (pair u (pair (pair (num 0) (pair (num 1) (num p))) v)) strS (num p) 7 := .now rfl
  have k1 := sz (show 8 * (pubStart x + pubImages x) < 2 ^ 20 by omega); have k2 := sz (show 8 * pubStart x < 2 ^ 20 by omega)
  have k3 := sz (show 8 * pubImages x < 2 ^ 20 by omega)
  have G := (S.shr (.lit (8 * (pubStart x + pubImages x)))).low (.lit 1)
  have a1 := Nat.size_le_size (Nat.div_le_self p (2 ^ (8 * (pubStart x + pubImages x)))); have a2 := Nat.size_le_size (Nat.div_le_self p (2 ^ (8 * pubStart x)))
  by_cases c : p / 2 ^ (8 * (pubStart x + pubImages x)) % 2 ^ 1 = 0
  · rw [if_pos c]; exact (To.no (c ▸ G) (.lit 0)).le (by simp only [Nat.size_one, Nat.size_zero]; omega)
  · have big : 8 * (pubStart x + pubImages x) < p.size := Nat.lt_size.2 (not_lt.1 fun l => c (by rw [Nat.div_eq_of_lt l]; rfl))
    have u : underOver 14 ≤ 2130000 := by decide +kernel
    have I := To.of (under_fit (E := E) 14 (8 * pubImages x) (slice p (pubStart x) (pubImages x)) (by omega) slice_lt) fun _ q => q.1
    rw [if_neg c]
    refine (To.yes G (fun e => c (num.inj e)) (((S.shr (.lit _)).low (.lit _)).comp I)).le ?_
    simp only [Nat.size_one]; omega
theorem typed_run (r : x.ρ ∈ Rime.rows) (y : Bytes) :
    To E (pair (pair (num 0) (pair (num 1) (code y))) v) (typedC x) (num (if typed x y then 1 else 0)) (517000 + 80 * (code y).size) := by
  have o := (row_facts r).1
  change To E (pair (pair (num 0) (pair (num 1) (num (pack y)))) v) _ _ (_ + 80 * ((pack y).size + 1))
  have hs := size_pack y; have ty := (typed_in (x := x) y).trans typedIn_iff
  have hp : pack y % 2 ^ 2048 % 2 ^ 208 = pack y % 2 ^ 208 := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have one (h : y.length = pubStart x + pubImages x) : pack y / 2 ^ (8 * (pubStart x + pubImages x)) % 2 ^ 1 = 1 := by
    rw [← h, pack_eq, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (body_lt y)]; rfl
  rw [hp, near_window] at ty
  generalize pack y = p at *
  have sm (m : ℕ) := Library.Programs.Ans.small_size m
  have s1 : Nat.size 1168 = 11 ∧ Nat.size 1152 = 11 ∧ Nat.size 3200 = 12 ∧ Nat.size 2048 = 12 ∧ Nat.size 208 = 8 ∧ Nat.size 65 = 7 ∧ Nat.size 64 = 7 ∧ Nat.size 3 = 2 ∧
    (spell "rime/masked-65/session").size ≤ 208 := by decide +kernel
  have Y : To E (pair (pair (num 0) (pair (num 1) (num p))) v) strC (num p) 5 := .now rfl
  have l0 := ((Y.op .bits (.lit 0)).sub (x := p.size) (.lit 1)).shr (.lit 3)
  rw [show (p.size - 1) / 2 ^ 3 = y.length by omega] at l0
  have i0 : To E (num y.length) .id (num y.length) 1 := .now rfl
  have l1 : To E _ lenC _ (p.size + 4 * (p.size / 64) + 400) := (l0.comp (i0.sub (i0.sub (.lit (2 ^ 64))))).le (by
    have := sm p.size; have := sm y.length; have := Nat.size_le_size (Nat.sub_le p.size 1); have := Nat.size_le_size (Nat.sub_le y.length (2 ^ 64))
    simp only [Op.run, Val.nat, Nat.size_zero, Nat.size_one, Nat.size_pow]; omega)
  have hn : y.length - (y.length - 2 ^ 64) < 2 ^ 65 := by omega
  have hl (h : y.length - (y.length - 2 ^ 64) < 2 ^ 64) : y.length - (y.length - 2 ^ 64) = y.length := by omega
  generalize y.length - (y.length - 2 ^ 64) = n at *
  have n1 : n.size ≤ 65 := Nat.size_le.2 hn
  have S : To E (pair (num n) (pair (pair (num 0) (pair (num 1) (num p))) v)) strS (num p) 7 := .now rfl
  have N : To E (pair (num n) (pair (pair (num 0) (pair (num 1) (num p))) v)) .fst (num n) 1 := .now rfl
  have t1 : (144 + ctTail x).size ≤ 19 := Nat.size_le.2 (by have : ctTail x < 500000 := o.tail; omega)
  have lo (a k : ℕ) : (a % 2 ^ k).size ≤ k := Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have dv (a k : ℕ) : (a / k).size ≤ a.size := Nat.size_le_size (Nat.div_le_self ..)
  have am : To E (pair (num n) (pair (pair (num 0) (pair (num 1) (num p))) v)) (amountC (ctTail x)) (num (amount (ctTail x) p n * 2 ^ 3)) (3 * p.size + 1200) := by
    have t := (S.low (.lit 208)).eq (.lit (spell "rime/masked-65/session"))
    have := lo p 208; have := lo (p / 2 ^ 1168) 64; have := dv p (2 ^ 1168)
    have := Nat.size_le_size (Nat.sub_le n (144 + ctTail x)); have := Nat.size_le_size (Nat.sub_le n (p / 2 ^ 1168 % 2 ^ 64))
    have := Nat.size_le_size (Nat.sub_le n (n - p / 2 ^ 1168 % 2 ^ 64))
    unfold amount; split_ifs with c
    · rw [if_pos c] at t; exact ((To.yes t (by simp) (N.sub (.lit _))).shl (.lit 3)).le (by omega)
    · rw [if_neg c] at t; exact ((To.no t (N.sub (N.sub ((S.shr (.lit 1168)).low (.lit 64))))).shl (.lit 3)).le (by omega)
  have a1 : (amount (ctTail x) p n * 2 ^ 3).size ≤ 68 := shl_size (i := 65) (less_size (by unfold amount; split_ifs <;> omega) n1) le_rfl
  have W : To E _ (windC x) (windV _ _ _ _ _ _) (75 * p.size + 1900) := (((S.add (.lit 0)).low (.lit 1)).pair ((S.low (.lit 2048)).pair ((N.low (.lit 65)).pair
    ((S.low (.lit 208)).pair ((((S.shr (.lit 1152)).shr am).low (.lit 3200)).pair (to_images r)))))).le (by
      have := dv p (2 ^ 1152); have := dv (p / 2 ^ 1152) (2 ^ (amount (ctTail x) p n * 2 ^ 3))
      simp only [Nat.size_one, Nat.size_zero, Nat.add_zero]; omega)
  rw [Nat.mod_eq_of_lt hn] at W
  have e := (typedX (rowOf x)).run (σ := 0) (Γ := 0) (wind_reads (E := E) (lo (p + 0) 1) (lo p 2048) n1 (lo p 208) (lo (p / 2 ^ 1152 / 2 ^ (amount (ctTail x) p n * 2 ^ 3)) 3200)
    (U := if p / 2 ^ (8 * (pubStart x + pubImages x)) % 2 ^ 1 = 0 then 0 else if under23 14 (slice p (pubStart x) (pubImages x)) then 1 else 0)
    (by split_ifs <;> decide)) (fun _ h => absurd h (Nat.not_lt_zero _)) (typed_ok o)
  rw [typed_wind] at e
  have c6 := (typed_counts (rowOf x)).2.2.2.2.2
  refine ((((l1.pair (.now (j := 1) rfl)).comp W).comp e).le (by omega)).of_eq ?_
  refine congrArg num (if_congr ((or_congr_right (and_congr_right fun h => ?_)).trans ty.symm) rfl rfl)
  rw [if_neg (by rw [one ((hl h.2.2.2.1).symm.trans h.1)]; decide)]; split_ifs with c <;> simp [c]
instance plain_down {m} : ∀ {D}, Plain m (down D) 0 | 0 => inferInstanceAs (Plain m .id 0) | D + 1 => have := plain_down (m := m) (D := D); inferInstanceAs (Plain m (.comp _ _) (0 + 0))
theorem X.plain {m} {C : Cx} {D} (h : ∀ i, Plain m (C.atom i) 0) (h' : ∀ i, Plain m (C.read i) 0) (e : X) : Plain m (e.code C D) 0 := by
  induction e <;> unfold code <;> exact inferInstanceAs (Plain m _ _)
theorem plain_under {m} : ∀ k, Plain m (underCode k) 0
  | 0 => by unfold underCode; infer_instance | k + 1 => by have := plain_under (m := m) k; unfold underCode; infer_instance
theorem typed_plain (m) : Plain m (typedC x) 0 := by
  have := (typedX (rowOf x)).plain (m := m) (C := windCx) (D := 0) (fun i => by unfold windCx; dsimp only; split_ifs <;> infer_instance) fun _ => inferInstanceAs (Plain m (.num 0) 0)
  have := plain_under (m := m) 14
  unfold typedC windC imagesC
  generalize underCode 14 = u at *; generalize (typedX (rowOf x)).code windCx 0 = c at *
  exact inferInstanceAs (Plain m _ _)
def X.text (z D : ℕ) : X → ℕ
  | var _ => 2 * D + 3 | st _ => z + 2 * D + 2 | lit _ k => k + 1 | low e .. | shr e .. | shl e .. => e.text z D + 24
  | add a b | sub a b | mod a b | shv a b | eq a b => a.text z D + b.text z D + 3 | is e _ k _ => e.text z D + k + 4
  | ite c a b => c.text z D + a.text z D + b.text z D + 1 | look _ k e => e.text z D + 2 * z + 4 * D + k + 60
theorem down_size : ∀ D, (down D).size = 2 * D + 1 | 0 => rfl | D + 1 => by simp only [down, Code.size, down_size D]; omega
theorem X.size_le {C : Cx} {kw z D} (h : ∀ i, (C.atom i).size ≤ z ∧ (C.read i).size ≤ z) : ∀ e : X, e.Ok kw D → (e.code C D).size ≤ e.text z D := fun e => by
  induction e <;> intro o <;> simp only [Ok] at o <;> simp only [code, text, Code.size, down_size, Nat.size_one, Nat.size_pow]
  case st i => have := (h i).1; omega
  case lit => exact Nat.succ_le_succ (Nat.size_le.2 o)
  case low ih => have := ih o.1; have := sz (o.2.1.trans_lt o.2.2); omega
  case shr ih => have := ih o.1; have := sz o.2.2; omega
  case shl ih => have := ih o.1; have := sz (o.2.1.trans_lt o.2.2); omega
  case is ih => have := ih o.1; have := Nat.size_le.2 o.2.1; omega
  case ite i j k => have := i o.1; have := j o.2.1; have := k o.2.2; omega
  case look t k e ih => have := ih o.1; have := (h 0).1; have := (h t).2; have := Nat.size_le.2 o.2.2; omega
  case var => omega
  all_goals (rename_i i j; have := i o.1; have := j o.2; omega)
theorem X.text_erase {z D} (e : X) : e.erase.text z D = e.text z D := by induction e <;> simp_all only [erase, text]
theorem typed_text : (typedX ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).erase.text 11 0 ≤ 38000 := by decide +kernel
theorem under_text : (underCode 14).size ≤ 1000000 := (under_size 14).trans (by decide +kernel)
theorem term_size {P : Rw} (o : P.Ok) : ((typedX P).code windCx 0).size ≤ 38000 :=
  ((typedX P).size_le (C := windCx) (z := 11) (fun i => ⟨by
    unfold windCx; dsimp only; split_ifs <;> simp only [Code.size, down_size, Nat.size_zero] <;> omega, show 1 ≤ 11 by decide⟩) (typed_ok o)).trans
    (((X.text_erase _).symm.trans (congrArg (X.text 11 0) (typed_erase P))).trans_le typed_text)
theorem images_size {i j k : ℕ} {u : Code} (hi : i < 2 ^ 20) (hj : j < 2 ^ 20) (hk : k < 2 ^ 20) : (Code.ite (by' .low (by' .shr strS i) 1)
    (.comp u (by' .low (by' .shr strS j) k)) (.num 0)).size ≤ u.size + 100 := by
  have := sz hi; have := sz hj; have := sz hk
  simp only [Code.size, Nat.size_one, Nat.size_zero]; omega
theorem amount_size {t : ℕ} (h : t < 500000) : (amountC t).size ≤ 330 := by
  have t1 : (144 + t).size ≤ 19 := Nat.size_le.2 (by omega)
  have s1 : Nat.size 1168 = 11 ∧ Nat.size 208 = 8 ∧ Nat.size 64 = 7 ∧ Nat.size 3 = 2 ∧ (spell "rime/masked-65/session").size ≤ 208 := by decide +kernel
  unfold amountC; generalize spell "rime/masked-65/session" = h at *
  simp only [Code.size]; omega
theorem typed_size (r : x.ρ ∈ Rime.rows) : (typedC x).size ≤ 1040000 := by
  obtain ⟨o, f1, f2⟩ := row_facts r
  have : pubStart x + pubImages x < 2 ^ 16 := o.pub
  have a := term_size o
  have b : (imagesC x).size ≤ 1000100 := (images_size (by omega) (by omega) (by omega)).trans (Nat.add_le_add_right under_text _)
  have c : (amountC (ctTail x)).size ≤ 330 := amount_size o.tail
  have d : lenC.size ≤ 100 := by decide +kernel
  have s1 : Nat.size 1152 = 11 ∧ Nat.size 3200 = 12 ∧ Nat.size 2048 = 12 ∧ Nat.size 208 = 8 ∧ Nat.size 65 = 7 := by decide +kernel
  unfold typedC windC
  generalize imagesC x = u at *; generalize (typedX (rowOf x)).code windCx 0 = e at *; generalize amountC (ctTail x) = m at *; generalize lenC = l at *
  simp only [Code.size, Nat.size_one, Nat.size_zero]; omega
end Rime.Counted.Answers
