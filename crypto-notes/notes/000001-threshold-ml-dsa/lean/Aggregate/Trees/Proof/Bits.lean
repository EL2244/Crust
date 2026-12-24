import Aggregate.Circuit.Proof.Fidelity.PathPos
import Aggregate.Circuit.Proof.Fidelity.VerifierForces
import Aggregate.Trees.Statement.Rows
open Aggregate.Iop.Fields

/-! # Arithmetic on bits, and the gadgets of the tree's rules -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Tree.Rec
open Aggregate.Iop.Fields (K)

theorem and_two (a b : ℕ) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
  rw [pow_one] at this
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h']
theorem xor_two (a b : ℕ) : (a ^^^ b) % 2 = (a + b) % 2 := Nat.xor_mod_two_eq

/-- If c holds the carries out, then the sum is the XOR with the carries in. -/
theorem carries : ∀ (k m n c e : ℕ), m + n + c ≤ k → e < 2 →
    (m ^^^ (2 * c + e)) &&& (n ^^^ (2 * c + e)) = c ^^^ (2 * c + e) → m + n + e = m ^^^ n ^^^ (2 * c + e) := by
  intro k
  induction k with
  | zero =>
    intro m n c e h he _
    obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ n = 0 ∧ c = 0 := by omega
    simp
  | succ k ih =>
    intro m n c e h he H
    by_cases z : m + n + c = 0
    · obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ n = 0 ∧ c = 0 := by omega
      simp
    have d2 : (2 * c + e) / 2 = 2 * (c / 2) + c % 2 := by omega
    have H1 := congrArg (· / 2) H
    simp only [Nat.and_div_two, Nat.xor_div_two, d2] at H1
    have H0 := congrArg (· % 2) H
    simp only [and_two, xor_two] at H0
    have I := ih (m / 2) (n / 2) (c / 2) (c % 2) (by omega) (by omega) H1
    have a1 : (m ^^^ n ^^^ (2 * c + e)) / 2 = m / 2 + n / 2 + c % 2 := by simp only [Nat.xor_div_two, d2, I]
    have a0 : (m ^^^ n ^^^ (2 * c + e)) % 2 = (m + n + e) % 2 := by
      rw [xor_two, Nat.add_mod, xor_two]; omega
    clear H H1 I ih h z d2
    generalize m ^^^ n ^^^ (2 * c + e) = v at a0 a1 ⊢
    have f (x : ℕ) : (x + (2 * c + e)) % 2 = (x % 2 + e) % 2 := by omega
    rw [f, f, f] at H0
    rw [← Nat.div_add_mod v 2, a0, a1, show (m + n + e) % 2 = (m % 2 + n % 2 + e) % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one m with p | p <;> rcases Nat.mod_two_eq_zero_or_one n with q | q <;>
      rcases Nat.mod_two_eq_zero_or_one c with r | r <;> rw [p, q, r] at H0 ⊢ <;> interval_cases e <;> omega

theorem word_double {n : ℕ} (h : n < 2 ^ 63) : word n * word 2 = word (2 * n) := by
  have e : word 2 = Circuit.xK := by simpa using Paths.word_two_pow (i := 1) (by norm_num)
  have top : n.testBit 63 = false := Nat.testBit_lt_two_pow h
  rw [e, word, word, sum_range_succ, sum_range_succ' _ 63, top]
  simp [add_mul, sum_mul, Nat.testBit_succ, pow_succ, Nat.mul_div_cancel_left, Nat.testBit_zero]

theorem word_shift (d : ℕ) {n : ℕ} (h : n * 2 ^ d < 2 ^ 64) : word n * word (2 ^ d) = word (n * 2 ^ d) := by
  induction d with
  | zero => simp [show word 1 = 1 from pinned.one]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [word]
    have hd : 2 ^ d < 2 ^ 63 := by rw [pow_succ] at h; nlinarith
    rw [pow_succ, ← mul_assoc] at h
    rw [pow_succ, mul_comm (2 ^ d) 2, ← word_double hd, ← mul_assoc, ih (by omega), word_double (by omega)]
    congr 1; ring

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}
  (L : Laws X lb) (hw : ∀ n < 2 ^ 64, X.wd n = word n)
include L hw

omit L in
theorem num_word {n : ℕ} (h : n < 2 ^ 64) : Ran.num (X.wd n) = n :=
  word_injOn (Top.word_num _).2 h (by rw [(Top.word_num _).1, hw n h])
omit L in
theorem holds_num {a : Lc R} {n : ℕ} (h : Holds X σ a n) : Ran.num (vk σ a) = n := by
  rw [vk_eq h.2, num_word hw h.1]
omit L in
theorem holds_of {a : Lc R} (h : InK σ a) : Holds X σ a (Ran.num (vk σ a)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(Top.word_num _).2, ?_⟩
  rw [vk_eq hk, hw _ (Top.word_num _).2, (Top.word_num _).1, hk]
omit L in
theorem holds_own (i : ℕ) : Holds X σ (mine X.O i) (stated σ i) := by
  have := holds_of (σ := σ) hw (a := mine X.O i) ⟨_, ev_var _⟩
  rwa [mine, vk_var] at this
omit hw in
theorem holds_add {a b : Lc R} {m n : ℕ} (h : Holds X σ a m) (h' : Holds X σ b n) : Holds X σ (add X.O a b) (m ^^^ n) :=
  ⟨Nat.xor_lt_two_pow h.1 h'.1, by rw [ev_add, h.2, h'.2, L.wdXor _ h.1 _ h'.1, map_add]⟩
omit hw in
theorem holds_sub {a b : Lc R} {m n : ℕ} (h : Holds X σ (add X.O a b) m) (h' : Holds X σ b n) : Holds X σ a (m ^^^ n) :=
  ⟨Nat.xor_lt_two_pow h.1 h'.1, by
    rw [L.wdXor _ h.1 _ h'.1, map_add, ← h.2, ← h'.2, ev_add]; linear_combination (-ev σ b) * X.two⟩
omit hw in
theorem holds_eq {a b : Lc R} {m n : ℕ} (h : Holds X σ a m) (h' : Holds X σ b n) (e : ev σ a = ev σ b) : m = n :=
  L.wdInj h.1 h'.1 ((algebraMap K R).injective (by rw [← h.2, ← h'.2, e]))
omit hw in
theorem holds_nil : Holds X σ ([] : Lc R) 0 := ⟨by norm_num, by simp [L.wd_zero]⟩
omit hw L in
theorem holds_const (h1 : σ (stmt 0) = 1) {n : ℕ} (h : n < 2 ^ 64) : Holds X σ (const X.O n) n := ⟨h, ev_const h1 n⟩
omit L in
theorem holds_scale {a : Lc R} {n d : ℕ} (h : Holds X σ a n) (hd : n * 2 ^ d < 2 ^ 64) (hd' : d < 64) :
    Holds X σ (scale X.O a (X.O.ck (2 ^ d))) (n * 2 ^ d) :=
  ⟨hd, by rw [ev_scale, h.2, X.ck, ← map_mul, hw _ h.1, hw _ hd, hw _ (Nat.pow_lt_pow_right (by norm_num) hd'),
    word_shift d hd]⟩
theorem spec_claim (i : ℕ) (v : Lc R) : Spec X σ (claim X.O i v) fun _ => ∀ n, Holds X σ v n → stated σ i = n :=
  (spec_eqK _ _).mono fun _ _ h _ hn => holds_eq L (holds_own hw i) hn h

theorem lt_of_mask {n k j : ℕ} (hn : n < 2 ^ 64) (hk : k ≤ 64) (hj : j < 2 ^ k) {want : ℕ} (hw' : want < 2 ^ k)
    (h : n &&& (2 ^ 64 - 2 ^ k + j) = want) : n < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_cases h64 : i < 64
  swap
  · exact Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ 64 - 2 ^ k + j = 2 ^ k * (2 ^ (64 - k) - 1) + j := by
    rw [Nat.mul_sub, ← pow_add, show k + (64 - k) = 64 by omega, mul_one]
  have t := congrArg (·.testBit i) h
  simp only [Nat.testBit_and, e, Nat.testBit_two_pow_mul_add _ hj, if_neg (show ¬ i < k by omega),
    Nat.testBit_two_pow_sub_one, Nat.testBit_lt_two_pow (hw'.trans_le (Nat.pow_le_pow_right (by norm_num) hi))] at t
  simpa [show i - k < 64 - k by omega] using t

theorem spec_plus (x y : Lc R) : Spec X σ (plus X.O x y) fun s =>
    ∃ m n, Holds X σ x m ∧ Holds X σ y n ∧ Holds X σ s (m + n) := by
  refine spec_hintK.bind fun out => (spec_assertMasked L out _ (by norm_num) 0 (by norm_num)).bind fun _ =>
    (spec_and L _ _).bind fun both => (spec_eqK _ _).bind fun _ =>
    .pure fun _ he ⟨a, b, ha, hb, hab⟩ ⟨c, hc, hm⟩ _ => ?_
  have c63 : c < 2 ^ 63 := lt_of_mask L hw hc.1 (by norm_num) (j := 0) (by norm_num) (want := 0) (by norm_num) (by simpa using hm)
  have hi := holds_scale hw (d := 1) hc (by omega) (by norm_num)
  rw [pow_one] at hi
  have hx := holds_sub L ha hi
  have hy := holds_sub L hb hi
  have e := holds_eq L hab (holds_add L hc hi) he
  refine ⟨_, _, hx, hy, ?_⟩
  have := carries _ (a ^^^ c * 2) (b ^^^ c * 2) c 0 le_rfl (by norm_num) (by
    rw [add_zero, mul_comm 2 c, Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_right, e])
  rw [add_zero] at this
  rw [this, add_zero, mul_comm 2 c]
  exact holds_add L (holds_add L hx hy) hi

theorem spec_atMost (low high : Lc R) : Spec X σ (atMost X.O low high) fun _ =>
    ∀ m n, Holds X σ low m → Holds X σ high n → m ≤ n :=
  spec_hintK.bind fun _ => (spec_plus L hw _ _).bind fun _ => (spec_eqK _ _).mono
    fun _ _ he ⟨a, b, ha, _, hs⟩ _ m n hm hn => by
      rw [← holds_eq L hs hn he, holds_eq L hm ha rfl]; omega

theorem spec_below (a b : Lc R) : Spec X σ (below X.O a b) fun _ =>
    ∃ m n, Holds X σ a m ∧ Holds X σ b n ∧ m < n ∧ n % 2 = 1 := by
  refine spec_hintK.bind fun d => spec_hintK.bind fun out =>
    (spec_assertMasked L a _ (by norm_num) 1 (by norm_num)).bind fun _ =>
    (spec_assertMasked L b _ (by norm_num) 1 (by norm_num)).bind fun _ =>
    (spec_assertMasked L d _ (by norm_num) 0 (by norm_num)).bind fun _ =>
    (spec_assertMasked L out _ (by norm_num) 0 (by norm_num)).bind fun _ =>
    (spec_and L _ _).bind fun maj => (spec_eqK _ _).bind fun _ => (spec_eqK _ _).mono
    fun _ h1 e2 e1 ⟨p, q, hp, hq, hpq⟩ ⟨c, hc, mc⟩ ⟨g, hg, _⟩ ⟨n, hn, mn⟩ ⟨m, hm, _⟩ _ _ => ⟨m, n, hm, hn, ?_, ?_⟩
  · have c16 : c < 2 ^ 16 := lt_of_mask L hw hc.1 (by norm_num) (j := 0) (by norm_num) (want := 0) (by norm_num)
      (by simpa using mc)
    have hi := holds_add L (holds_scale hw (d := 1) hc (by omega) (by norm_num)) (holds_const h1 (n := 1) (by norm_num))
    have x1 : c * 2 ^ 1 ^^^ 1 = 2 * c + 1 := by
      rw [Nat.xor_one_of_even ⟨c, by omega⟩]; omega
    rw [x1, pow_one] at hi
    rw [← holds_eq L (holds_add L hm hi) hp rfl, ← holds_eq L (holds_add L hg hi) hq rfl] at hpq
    have := carries _ m g c 1 le_rfl (by norm_num) (holds_eq L hpq (holds_add L hc hi) e1)
    rw [holds_eq L (holds_add L (holds_add L hm hg) hi) hn e2] at this
    omega
  · have := congrArg (· % 2) mn
    simp only [and_two] at this
    norm_num at this
    omega

theorem spec_middleLevel (a : Lc R) : Spec X σ (middleLevel X.O a) fun _ => ∃ n, Holds X σ a n ∧ IsLevel n :=
  (spec_assertMasked L a _ (by norm_num) 65 (by norm_num)).mono fun _ _ ⟨n, hn, h⟩ => ⟨n, hn, by
    have n7 : n < 2 ^ 7 := lt_of_mask L hw hn.1 (by norm_num) (j := 65) (by norm_num) (want := 65) (by norm_num)
      (by simpa using h)
    unfold IsLevel
    interval_cases n <;> simp_all⟩

/-- The integer in lane l of a column of words. -/
def lane : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: r, l => (a.testBit l).toNat + 2 * lane r l

theorem spec_ripple (l : List (Lc R × Lc R)) (carry : Lc R) : Spec X σ (ripple X.O l carry) fun out =>
    ∀ g, Holds X σ carry g → ∃ A B S, List.Forall₂ (fun x a => Holds X σ x.1 a) l A ∧
      List.Forall₂ (fun x a => Holds X σ x.2 a) l B ∧ List.Forall₂ (Holds X σ) out S ∧ S.length = l.length + 1 ∧
      ∀ i, lane S i = lane A i + lane B i + (g.testBit i).toNat := by
  induction l generalizing carry with
  | nil => exact .pure fun _ g hg => ⟨[], [], [g], .nil, .nil, .cons hg .nil, rfl, fun i => by simp [lane]⟩
  | cons x l ih =>
    refine (spec_andWires L _ _).bind fun w => (ih _).bind fun r =>
      .pure fun _ hr ⟨m, n, hm, hn, w0, _, w2⟩ g hg => ?_
    have ha := holds_sub L hm hg
    have hb := holds_sub L hn hg
    obtain ⟨A, B, S, hA, hB, hS, hl, hs⟩ := hr _ (holds_add L (holds_add L w2 w0) ha)
    refine ⟨_, _, _, .cons ha hA, .cons hb hB, .cons (holds_add L w0 hb) hS, by simp [hl], fun i => ?_⟩
    simp only [lane, hs i, Nat.testBit_xor, Nat.testBit_and]
    cases m.testBit i <;> cases n.testBit i <;> cases g.testBit i <;> simp <;> omega

theorem spec_ordered (sw y₀ y₁ : Lc R) : Spec X σ (ordered X.O sw y₀ y₁) fun z =>
    ∀ b : Bool, ev σ sw = (if b then 1 else 0) → ∀ r, ev σ (z r) = ev σ (if r ^^ b then y₁ else y₀) :=
  (spec_mulKK _ _).bind fun m => .pure fun _ hm b hb r => by
    rw [ev_add, hm, hb, ev_add]
    cases b <;> cases r <;> simp
    · linear_combination (ev σ y₀) * X.two
    · linear_combination (ev σ y₁) * X.two

end Aggregate.Tree
