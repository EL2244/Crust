import Refine.GraupelKeygen.Proof.Rounds
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinCore.Proof.Fips.Base
/-! # Tables of values, and balanced digits in runs of five -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
/-- The list holds n entries, and entry a stands in R to f a. -/
def Tab {α β : Type} (R : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop :=
  l.length = n ∧ ∀ a (h : a < l.length), R l[a] (f a)
section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
theorem Tab.congr (h : Tab R l n f) (e : ∀ a < n, f a = g a) : Tab R l n g :=
  ⟨h.1, fun a ha => e a (h.1 ▸ ha) ▸ h.2 a ha⟩
theorem Tab.set (h : Tab R l n f) {k : ℕ} {x : α} (hx : R x (g k)) (e : ∀ a < n, a ≠ k → f a = g a) : Tab R (l.set k x) n g := by
  refine ⟨by simpa using h.1, fun a ha => ?_⟩
  have ha' : a < l.length := by simpa using ha
  by_cases c : a = k
  · subst c; simpa using hx
  · rw [List.getElem_set_ne (Ne.symm c), ← e a (h.1 ▸ ha') c]; exact h.2 a ha'
theorem Tab.replicate {x : α} {y : β} (h : R x y) : Tab R (List.replicate n x) n fun _ => y :=
  ⟨by simp, fun a ha => by simpa using h⟩
theorem tab_iff : Tab R l n f ↔ List.Forall₂ R l (upTo n f) := by
  rw [List.forall₂_iff_get]
  simp only [upTo_length, List.get_eq_getElem, upTo_getElem]
  exact ⟨fun h => ⟨h.1, fun i h1 _ => h.2 i h1⟩, fun h => ⟨h.1, fun i h1 => h.2 i h1 (by simpa [← h.1] using h1)⟩⟩
end
theorem map_eq_iff {α β γ : Type} (u : α → γ) (v : β → γ) (l : List α) (m : List β) :
    l.map u = m.map v ↔ List.Forall₂ (fun a b => u a = v b) l m := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
theorem tab_holding {ty : UScalarTy} {m : ℕ} {l : List (UScalar ty)} {n} {f : ℕ → ZMod m} : Tab Word l n f ↔ Holding l (upTo n f) := by
  rw [tab_iff, Holding, nats, map_eq_iff]; rfl
theorem tab_nats {ty : UScalarTy} {l : List (UScalar ty)} {n} {f : ℕ → ℕ} : Tab (fun x y => x.val = y) l n f ↔ nats l = upTo n f := by
  rw [tab_iff, nats, ← List.map_id (upTo n f), map_eq_iff]; simp
theorem ofFn_upTo {β : Type} (n : ℕ) (f : ℕ → β) : (List.ofFn fun i : Fin n => f i) = upTo n f :=
  List.ext_getElem (by simp) fun i _ _ => by simp
theorem tab_elts {l} {n} {f : ℕ → F} : Tab Elt l n f ↔ Elts l fun i : Fin n => f i := by rw [tab_iff, Elts, ofFn_upTo]
/-- A vector on Fin n, read at any number. -/
def anywhere {β : Type} [Zero β] {n : ℕ} (g : Fin n → β) (i : ℕ) : β := if h : i < n then g ⟨i, h⟩ else 0
theorem anywhere_fin {β : Type} [Zero β] {n : ℕ} (g : Fin n → β) (i : Fin n) : anywhere g i = g i := by simp [anywhere]
theorem elts_tab {l} {n} {g : Fin n → F} (h : Elts l g) : Tab Elt l n (anywhere g) :=
  tab_elts.2 (by simpa only [anywhere_fin] using h)

/-! ## Digits -/
def halfOf (d : ℕ) : ℕ := (3 ^ d - 1) / 2
theorem halfOf_two (d : ℕ) : 2 * halfOf d + 1 = 3 ^ d := by
  have : 3 ^ d % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold halfOf; generalize 3 ^ d = x at *; omega
theorem halfOf_succ (d : ℕ) : halfOf (d + 1) = 3 * halfOf d + 1 := by
  have := halfOf_two d; have := halfOf_two (d + 1); rw [pow_succ] at this; omega
theorem digit_raised : ∀ (k d x : ℕ), k < d → digit ((x : ℤ) - halfOf d) k = (x / 3 ^ k % 3 : ℕ) - 1
  | 0, d + 1, x, _ => by
    simp only [digit, Graupel.Keygen.Checks.bal, Function.iterate_zero, id, halfOf_succ, pow_zero, Nat.div_one]; push_cast; omega
  | k + 1, d + 1, x, h => by
    have e : ((x : ℤ) - halfOf (d + 1) - Graupel.Keygen.Checks.bal ((x : ℤ) - halfOf (d + 1))) / 3 = ((x / 3 : ℕ) : ℤ) - halfOf d := by
      simp only [Graupel.Keygen.Checks.bal, halfOf_succ]; push_cast; omega
    have := digit_raised k d (x / 3) (by omega)
    rw [digit] at this ⊢
    rw [Function.iterate_succ_apply, e, this, Nat.div_div_eq_div_mul, pow_succ']
theorem digit_zero (k : ℕ) : digit 0 k = 0 := by
  have : ∀ k, (fun u : ℤ => (u - Graupel.Keygen.Checks.bal u) / 3)^[k] 0 = 0 := fun k =>
    Function.iterate_fixed (by simp [Graupel.Keygen.Checks.bal]) k
  rw [digit, this]; rfl
/-- Digit k of a run. -/
def runDigit (v k : ℕ) : ℤ := (v / 3 ^ (k % 5) % 3 : ℕ) - 1
/-- Run number a of x. -/
def runOf (x a : ℕ) : ℕ := x / 243 ^ a % 243
theorem runOf_lt (x a : ℕ) : runOf x a < 243 := Nat.mod_lt _ (by norm_num)
theorem run_digit (x k : ℕ) : runDigit (runOf x (k / 5)) k = (x / 3 ^ k % 3 : ℕ) - 1 := by
  have hb : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e : 243 = 3 ^ (k % 5) * 3 ^ (5 - k % 5) := by rw [← pow_add, Nat.add_sub_cancel' hb.le]; norm_num
  have e' : (243 : ℕ) ^ (k / 5) * 3 ^ (k % 5) = 3 ^ k := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  unfold runDigit runOf
  congr 2
  generalize hy : x / 243 ^ (k / 5) = y
  conv_lhs => rw [e, Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), ← hy, Nat.div_div_eq_div_mul, e']
/-- A weight, centred and raised. -/
def lifted (n : ℕ) (w : ZMod (target n).p) : ℕ := (halfOf (target n).digits + w.valMinAbs).toNat
theorem target_facts {n : ℕ} (hn : n < 248) : (target n).p.Prime ∧ 2 ^ 22 < (target n).p ∧ (target n).p < 2 ^ 30 ∧
    (target n).p ≤ 3 ^ (target n).digits ∧ (target n).digits ≤ 19 := by
  obtain ⟨h1, -, h3, -⟩ := target_fine n hn
  obtain ⟨a, b, c⟩ := chain_fine _ h1
  exact ⟨a, b, c, Nat.le_pow_clog (by norm_num) _, h3⟩
theorem lifted_eq {n : ℕ} (hn : n < 248) (w : ZMod (target n).p) :
    (lifted n w : ℤ) = halfOf (target n).digits + w.valMinAbs ∧ lifted n w < 3 ^ (target n).digits := by
  obtain ⟨h1, h2, h3, h4, -⟩ := target_facts hn
  have : NeZero (target n).p := ⟨h1.ne_zero⟩
  have a := w.natAbs_valMinAbs_le
  have b := halfOf_two (target n).digits
  have c := h1.eq_two_or_odd
  unfold lifted
  omega
theorem digit_lifted {n : ℕ} (hn : n < 248) (w : ZMod (target n).p) {k} (hk : k < (target n).digits) :
    runDigit (runOf (lifted n w) (k / 5)) k = digit w.valMinAbs k := by
  rw [run_digit, ← digit_raised k _ _ hk, (lifted_eq hn w).1]; congr 1; ring
theorem pow19 {d : ℕ} (h : d ≤ 19) : 3 ^ d < 2 ^ 31 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h) (by norm_num)

theorem run_val : claims.RUN.val = 5 := by unfold claims.RUN; rfl
theorem runs_val : claims.RUNS.val = 4 := by unfold claims.RUNS; rfl
theorem run_values_val : claims.RUN_VALUES.val = 243 := by unfold claims.RUN_VALUES; rfl

theorem three_pow (i : U32) {d : ℕ} (hi : i.val = d) (hd : d ≤ 19) : core.num.I64.pow 3#i64 i ⦃ a => a.val = (3 ^ d : ℕ) ⦄ := by
  have p := pow19 hd
  have pw : ((3#i64).val : ℤ) ^ i.val = (3 ^ d : ℕ) := by rw [hi]; push_cast; rfl
  exact spec_mono (core.num.I64.pow_spec 3#i64 i (by generalize 3 ^ d = T at pw p; omega)) fun a ha => ha.trans pw
theorem raised_spec (weight : U64) (c : upload.Claim) {n : ℕ} (hc : ClaimIs c n) (hn : n < 248) (w : ZMod (target n).p)
    (hw : weight.val = w.val) : claims.raised weight c ⦃ r => r.val = lifted n w ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := target_facts hn
  obtain ⟨e1, e2, -⟩ := hc
  obtain ⟨l1, l2⟩ := lifted_eq hn w
  have : NeZero (target n).p := ⟨h1.ne_zero⟩
  have p := pow19 h5
  have b := halfOf_two (target n).digits
  have lt := w.val_lt
  have v := ZMod.valMinAbs_def_pos w
  rw [← hw] at lt v
  unfold claims.raised
  step as ⟨i, hi⟩
  step with three_pow i (d := (target n).digits) (by rw [hi]; scalar_tac) h5 as ⟨a, ha⟩
  generalize lifted n w = L at *
  generalize w.valMinAbs = m at *
  generalize halfOf (target n).digits = H at *
  generalize 3 ^ (target n).digits = T at *
  rw [← e1] at h2 h3 h4 lt v
  clear h1 this hw
  step with IScalar.hcast_inBounds_spec as ⟨a', ha'⟩
  step as ⟨u, hu⟩
  step as ⟨hf, hhf⟩
  step as ⟨m', hm⟩
  refine spec_bind (Pₘ := fun y : U64 => y.val = L) ?_ fun y hy => ?_
  · split
    · step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      split at v <;> scalar_tac
    · step as ⟨s, hs⟩
      split at v <;> scalar_tac
  · simp only [spec_ok]; scalar_tac
theorem digit_spec (v k : Usize) : claims.digit v k ⦃ r => r.val = runDigit v.val k.val ⦄ := by
  unfold claims.digit
  step with Usize.rem_spec k (y := claims.RUN) (by rw [run_val]; omega) as ⟨i, hi⟩
  rw [run_val] at hi
  step as ⟨j, hj⟩
  have p := pow19 (d := k.val % 5) (by omega)
  have pos : 0 < 3 ^ (k.val % 5) := by positivity
  step with three_pow j (d := k.val % 5) (by rw [hj]; scalar_tac) (by omega) as ⟨a, ha⟩
  unfold runDigit
  generalize 3 ^ (k.val % 5) = T at *
  step with IScalar.hcast_inBounds_spec as ⟨a', ha'⟩
  have e : a'.val = T := by omega
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with UScalar.hcast_inBounds_spec as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hd, hc, hb, e]
end Refine.GraupelKeygen
