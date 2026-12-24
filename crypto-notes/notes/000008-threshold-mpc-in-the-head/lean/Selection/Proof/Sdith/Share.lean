import Faest.Proof.Bits
import Selection.Proof.Sdith.Grinding
/-! The mean work of `sel` for random indices. -/
namespace Selection.Sdith.Share
open Faest Faest.Enum Seeds Ratio
open Faest.Prog hiding pure bind
variable {P : Params} (y : BitVec 512) {H : Hashes P} {E : Cipher 128 128}

abbrev Table (P : Params) (M : Nat) := Vector (BitVec (Tag.cipherIndices.len P)) M

def withTable {M : Nat} (H : Hashes P) (T : Table P M) : Hashes P
  | .cipherIndices, x => if x.length = 544 then T.getD (ofBits 544 x).toNat 0 else H .cipherIndices x
  | t, x => H t x

def withRows {M : Nat} (H : Hashes P) (T : Vector (BitVec (Tag.indices.len P)) M) : Hashes P
  | .indices, x => if x.length = 288 then T.getD (ofBits 288 x).toNat 0 else H .indices x
  | t, x => H t x

/-- The mean over random indices, by the two tables. -/
theorem expect_randomIndices (H : Hashes P) : ∃ M' M : Nat, (∀ x : BitVec 288, x.toNat < M') ∧ (∀ x : BitVec 544, x.toNat < M) ∧
    ∀ g, (randomIndices H).expect g = avg fun T' : Vector _ M' => avg fun T : Table P M => g (withTable (withRows H T') T) := by
  refine ⟨2 ^ 288, 2 ^ 544, fun x => x.isLt, fun x => x.isLt, fun g => ?_⟩
  rw [randomIndices]
  generalize 2 ^ 288 = M', 2 ^ 544 = M
  simp only [bind_eq, pure_eq, expect_bind, expect_pure]
  rw [(isUnif_bits _).vec M']
  refine avg_congr fun T' => ((isUnif_bits _).vec M _).trans (avg_congr fun T => congrArg g ?_)
  funext t x
  cases t <;> rfl

variable (row : BitVec 256) {M : Nat}

def text (E : Cipher 128 128) (n : Nat) : Bits :=
  toBits row ++ toBits (BitVec.ofNat 32 n) ++ toBits (E.enc (k₀ y) (x₀ y n)) ++ toBits (E.enc (k₁ y) (x₁ y n))

def slot (E : Cipher 128 128) (n : Nat) : Nat := (ofBits 544 (text y row E n)).toNat

theorem length_text (n) : (text y row E n).length = 544 := by simp [text, toBits]

theorem slot_inj {n n'} (h : n < 2 ^ 32) (h' : n' < 2 ^ 32) (e : slot y row E n = slot y row E n') : n = n' := by
  have := congrArg toBits (BitVec.eq_of_toNat_eq e)
  rw [toBits_ofBits (length_text ..), toBits_ofBits (length_text ..)] at this
  simp only [text, List.append_assoc] at this
  exact ofNat_inj h h' (toBits_append_inj (toBits_append_inj this).2).1

def found (T : Table P M) (E : Cipher 128 128) (n : Nat) : Option (Indices P) :=
  if passAt y P E n then admissible ((T.getD (slot y row E n) 0).setWidth _) else none

def missed (T : Table P M) (E : Cipher 128 128) : Nat → Bool
  | 0 => true
  | n + 1 => missed T E n && !(found y row T E n).isSome

theorem missed_set {n m} (hm : m ≤ n) (hn : n < 2 ^ 32) (T : Table P M) (hj : slot y row E n < M) (b) :
    missed y row (T.set _ b hj) E m = missed y row T E m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have : slot y row E n ≠ slot y row E m := fun e => by have := slot_inj y row hn (by omega) e; omega
    simp only [missed, ih (by omega), found, Vector.getD, Vector.toArray_set, Array.getD_eq_getD_getElem?,
      Array.getElem?_set_ne _ this]

theorem avg_found (hM : ∀ x : BitVec 544, x.toNat < M) {n} (hn : n < 2 ^ 32) :
    avg (fun T : Table P M => ind (missed y row T E n = true ∧ (found y row T E n).isSome = true)) =
      avg (fun T : Table P M => ind (missed y row T E n = true)) * (share P * ind (passAt y P E n = true)) := by
  have hj : slot y row E n < M := hM _
  rw [Eval.avg_set hj, ← avg_mul_right]
  refine avg_congr fun T => ?_
  have hs (b) : (T.set (slot y row E n) b hj).getD (slot y row E n) 0 = b := by
    rw [vec_getD_eq _ _ hj, Vector.getElem_set_self]
  simp only [missed_set y row (Nat.le_refl _) hn, ind_and, avg_mul_left, found, hs]
  congr 1
  cases passAt y P E n
  · simp [ind_false]
  · rw [ind_true rfl, Rat.mul_one, share_eq]
    exact Reg.setWidth (Nat.le_add_right _ _) fun x => ind ((admissible (P := P) x).isSome = true)

theorem missed_succ (T : Table P M) (n) : ind (missed y row T E (n + 1) = true) = ind (missed y row T E n = true) +
    -1 * ind (missed y row T E n = true ∧ (found y row T E n).isSome = true) := by
  cases hr : missed y row T E n <;> cases hp : (found y row T E n).isSome <;> simp [missed, hr, hp, ind] <;> decide +kernel

theorem avg_missed (hM : ∀ x : BitVec 544, x.toNat < M) {n} (hn : n ≤ 2 ^ 32) :
    avg (fun T : Table P M => ind (missed y row T E n = true)) = weight y P E n := by
  induction n with
  | zero => simp [missed, weight, ind_true]
  | succ n ih =>
    simp only [missed_succ, avg_add, avg_mul_left, avg_found y row hM (show n < 2 ^ 32 by omega), ih (by omega), weight]
    grind

noncomputable abbrev work (H : Hashes P) (E : Cipher 128 128) (left : Nat) : Rat :=
  Ratio.cost (cipherIn H) ((cipherIn H).fns E) (fun _ => 1) (search row left)

theorem work_step (hP : P.cipher = true) (T : Table P M) (left) : let y := H .keys (toBits row)
    work row (withTable H T) E (left + 1) = 2 + ind ((found y row T E (2 ^ 32 - 1 - left)).isSome = false) *
      work row (withTable H T) E left := by
  intro y
  have hh (t x) : withFns ((cipherIn (withTable H T)).fns E) ((cipherIn (withTable H T)).logged (hash t x)) =
      .pure (withTable H T t x, []) := rfl
  have hc (n) : ∃ L : List _, L.length = 2 ∧ withFns ((cipherIn (withTable H T)).fns E)
      ((cipherIn (withTable H T)).logged (challengeAt row (.ofNat 32 n))) = .pure (found y row T E n, L) := by
    refine ⟨[⟨k₁ y, x₁ y n, E.enc (k₁ y) (x₁ y n)⟩, ⟨k₀ y, x₀ y n, E.enc (k₀ y) (x₀ y n)⟩], rfl, ?_⟩
    simp only [challengeAt, hP, ite_true, bind_eq, pure_eq, logged_bind, withFns_bind, hh, pure_bind', logged_enc, found]
    by_cases hp : passAt y P E n = true
    · rw [ite_eq_left hp, ite_eq_left (by exact of_decide_eq_true hp)]
      have : withTable H T .cipherIndices (text y row E n) = T.getD (slot y row E n) 0 := by
        rw [withTable, ite_eq_left (length_text y row n)]; rfl
      simp only [logged_bind, withFns_bind, hh, pure_bind', logged_pure, withFns_pure, ← this]; rfl
    · rw [ite_eq_right hp, ite_eq_right (by exact fun e => hp (decide_eq_true e))]; rfl
  obtain ⟨L, hL, e⟩ := hc (2 ^ 32 - 1 - left)
  rw [work, search, bind_eq, cost_bind, ← expect_logged (cipherIn _), Ratio.cost, e, expect_pure, expect_pure,
    lsum_const, hL]
  cases found y row T E (2 ^ 32 - 1 - left)
  · rw [ind_true (by rfl)]; simp [work]
  · rw [ind_false nofun]; simp [cost_pure]

theorem step_arith {p s a w w' z x : Rat} (h1 : p * x ≤ 2 * w') (h2 : s * (a * w) ≤ s * z) (h5 : p * w ≤ s * a * w)
    (h3 : w' = w + -s * z) : p * (2 * w + x) ≤ 2 * w := by grind

theorem weight_arith (w s i : Rat) : w * (1 - s * i) = w + -s * (w * i) := by grind

theorem mean_work (hP : P.cipher = true) (hM : ∀ x : BitVec 544, x.toNat < M) {p : Rat} (h0 : 0 ≤ share P)
    (hp : p ≤ share P * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) (left n : Nat) (h : n + left = 2 ^ 32) :
    let y := H .keys (toBits row)
    p * icm (fun E => avg fun T : Table P M => ind (missed y row T E n = true) * work row (withTable H T) E left) ≤
      2 * icm (weight y P · n) := by
  intro y
  have hw : 0 ≤ icm (weight y P · n) := expect_nonneg _ fun _ => weight_nonneg y n
  induction left generalizing n with
  | zero =>
    have (E : Cipher 128 128) (T : Table P M) : work row (withTable H T) E 0 = 0 := rfl
    simp only [this, Rat.mul_zero, avg_zero, icm, expect_const] at hw ⊢
    exact Rat.mul_nonneg (by decide) hw
  | succ left ih =>
    have hn : n < 2 ^ 32 := h ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have h1 := ih (n + 1) (((Nat.add_right_comm n 1 left).trans (Nat.add_assoc ..)).trans h) (expect_nonneg _ fun _ => weight_nonneg y _)
    have h2 := Rat.mul_le_mul_of_nonneg_left (pass_step (P := P) y hn) h0
    have h5 := Rat.mul_le_mul_of_nonneg_right hp hw
    have h3 : icm (weight y P · (n + 1)) = icm (weight y P · n) +
        -share P * icm fun E => weight y P E n * ind (passAt y P E n = true) := by
      simp only [icm, ← expect_mul_left, ← expect_add, weight]
      exact congrArg _ (funext fun E => weight_arith ..)
    have h4 (T : Table P M) (E) (x : Rat) :
        ind (missed y row T E n = true) * (2 + ind ((found y row T E n).isSome = false) * x) =
        2 * ind (missed y row T E n = true) + ind (missed y row T E (n + 1) = true) * x := by
      cases hr : missed y row T E n <;> cases hp : (found y row T E n).isSome <;> simp [missed, hr, hp, ind]
    simp only [work_step row hP, show 2 ^ 32 - 1 - left = n by omega, y] at h4 ⊢
    have h6 (E) := avg_missed (P := P) (E := E) (H .keys (toBits row)) row hM (Nat.le_of_lt hn)
    simp only [h4, avg_add, avg_mul_left, h6]
    rw [icm, expect_add, expect_mul_left]
    exact step_arith h1 h2 h5 h3

theorem mean_sel (hP : P.cipher = true) (hM : ∀ x : BitVec 544, x.toNat < M) {p : Rat} (hp0 : 0 ≤ p) (h0 : 0 ≤ share P)
    (hp : p ≤ share P * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) (left : Nat) (h : 0 + left = 2 ^ 32) :
    p * avg (fun T : Table P M => meanCalls (cipherIn (withTable H T)) ((bits 256).bind (search · left))) ≤ 2 := by
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (avg_mono (g := fun T => icm fun E => avg fun row =>
    work row (withTable H T) E left) fun T => ?_) hp0) ?_
  · rw [meanCalls_eq]
    refine expect_mono _ fun E => Rat.le_trans (fresh_le_cost _) (le_of_eq' ?_)
    simp only [cost_bind, cost_bits, withFns_bits, Rat.zero_add, expect_bits]
  · simp only [icm]
    rw [← expect_avg_comm]
    simp only [fun E => avg_comm fun (T : Table P M) row => work row (withTable H T) E left]
    rw [expect_avg_comm, ← avg_mul_left]
    refine avg_le fun row => ?_
    simpa only [missed, weight, ind_true, Rat.one_mul, icm, expect_const, Rat.mul_one] using
      mean_work (H := H) row hP hM h0 hp left 0 h

end Selection.Sdith.Share

namespace Selection.Sdith

theorem selCallsFromShare : SelCallsFromShare := by
  intro P H s hP hs hle
  have ha : (0 : Rat) < 1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96 ∧
      (2 : Rat) ≤ 2 ^ 14 * (0.229 * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) := by cases P <;> decide +kernel
  have hp := Rat.mul_pos hs ha.1
  have h : s * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96) * (randomIndices H).expect selCalls ≤ 2 := by
    obtain ⟨M', M, -, hM, e⟩ := Share.expect_randomIndices H
    rw [e, ← Faest.avg_mul_left]
    refine Faest.avg_le fun T' => ?_
    have e (H : Hashes P) : selCalls H = Seeds.meanCalls (cipherIn H) ((Faest.Prog.bits 256).bind (search · (2 ^ 32))) := rfl
    have := Share.mean_sel (H := Share.withRows H T') hP hM (Rat.le_of_lt hp) (Rat.le_trans (Rat.le_of_lt hs) hle)
      (Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt ha.1)) (2 ^ 32) (Nat.zero_add _)
    simpa only [← e] using this
  generalize (randomIndices H).expect selCalls = x at *
  generalize (1 : Rat) / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96 = a at *
  have h1 : x ≤ 2 / (s * a) := by
    have := Faest.div_le_div_right' (Rat.le_of_lt hp) h
    rwa [show s * a * x / (s * a) = x by grind] at this
  refine ⟨h1, fun h2 => Rat.not_lt.1 fun h3 => ?_⟩
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt ha.1)
  have h5 := Rat.mul_lt_mul_of_pos_left h3 hp
  have h6 := ha.2
  grind

end Selection.Sdith
