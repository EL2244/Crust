import Aggregate.Honest.Proof.Packed.Node
import Aggregate.Honest.Statement.PairsTest

/-! # From tests on data to the root -/

namespace Aggregate.Honest.Packed
open Finset Aggregate.Honest.Reg

theorem allK_spec {f : ℕ → Bool} : ∀ {n i : ℕ}, allK f n i = true → ∀ j < n, f (i + j) = true
  | n + 1, i, h, j, hj => by
    replace h : @Bool.rec (fun _ => Bool) false (allK f n (i + 1)) (f i) = true := h
    cases e : f i <;> rw [e] at h
    · cases h
    cases j with
    | zero => exact e
    | succ j => rw [← add_assoc, add_right_comm]; exact allK_spec h j (by omega)
theorem all_of {f : ℕ → Bool} {n : ℕ} (h : allK f n 0 = true) (j : ℕ) (hj : j < n) : f j = true := by simpa using allK_spec h j hj
theorem walk_spec {f : ℕ → ℕ → Bool} : ∀ {n : ℕ} {l : List ℕ} {i : ℕ}, walk f n l i = true → n ≤ l.length ∧ ∀ j < n, f (i + j) (l.getD j 0) = true
  | 0, _, _, _ => ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, x :: l, i, h => by
    replace h : @Bool.rec (fun _ => Bool) false (walk f n l (i + 1)) (f i x) = true := h
    cases e : f i x <;> rw [e] at h
    · cases h
    obtain ⟨a, b⟩ := walk_spec h
    refine ⟨Nat.succ_le_succ a, fun j hj => ?_⟩
    cases j with
    | zero => exact e
    | succ j => rw [← add_assoc, add_right_comm]; exact b j (by omega)

/-! ## Steps between points -/

/-- The part of the exponent that the low six bits of a leaf's number give. -/
def flipped (y : ℕ) : ℕ := total (fun b => if y.testBit b then 2 ^ (12 - b) else 0) 13 0
theorem flipped_add (Y : ℕ) {t : ℕ} (ht : t < 64) : flipped (2 ^ 6 * Y + t) = flipped (2 ^ 6 * Y + 0) + flipped t := by
  simp only [flipped, total_eq, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.testBit_two_pow_mul_add _ ht, Nat.testBit_two_pow_mul_add _ (by norm_num)]
  by_cases c : b < 6
  · simp [c]
  · simp [c, Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]
theorem point_cast (h i : ℕ) : (point h i : ZMod (prime h)) =
    (gen h : ℕ) ^ (i / 2 ^ 9 % 512 + flipped (i / 2 ^ 18 * 2 ^ 9 + i % 2 ^ 9) * ((prime h - 1) / 8192)) := by
  have b : ∀ y, flipped y ≤ 8191 := fun y => by
    rw [flipped, total_eq, zero_add]
    exact (sum_le_sum (g := fun b => 2 ^ (12 - b)) fun b _ => by split_ifs <;> simp).trans (by decide)
  have := Nat.mul_le_mul (b (i / 2 ^ 18 * 2 ^ 9 + i % 2 ^ 9)) (show (prime h - 1) / 8192 ≤ 1023 by unfold prime; split_ifs <;> decide)
  rw [point, power_eq _ _ _ _ _ (by rw [flipped] at this; omega), Nat.cast_one, one_mul, flipped]

/-- The small tests on a half: sizes, exponents and steps. -/
noncomputable def smallK (K : Kind) (h : ℕ) (F : Form) (H : Half) : Bool :=
  decide (H.Sized ∧ H.q = prime h ∧ (F.n ≤ 64 ∧ F.first = K.first ∧ F.count = K.count ∧ K.first + K.count ≤ 2 * H.words ∧ H.words ≤ 256 ∧
    K.first ≤ 144 ∧ 2 * H.words ≤ K.first + K.count + 292) ∧ H.rows.length = 64) &&
  allK (fun j => decide (if K.ex j < 64 then dig 32 F.high j = 256 else K.ex j % 64 = 0 ∧ dig 32 F.high j = K.ex j / 64 ∧ K.ex j / 64 < 256))
    K.count 0 &&
  allK (fun r => decide (dig 32 H.steps r = point h (turned r) ∧ power (prime h) 24 1 (dig 32 H.steps r) 64 = 1)) 64 0
/-- The lanes for coefficient k hold the rows of the table T. -/
noncomputable def rowsK (K : Kind) (T : List (List ℕ)) (F : Form) (H : Half) (k : ℕ) : Bool := now k false fun k =>
  decide ((H.rows.getD k []).length = F.n + 2) && allK (fun s => now ((H.rows.getD k []).getD s 0) false fun x =>
    Nat.beq (x >>> (64 * (2 * H.words))) 0 && allK (fun v => now (dig 64 x v) false fun e => Nat.blt e 8388608 && Nat.beq e
      (if K.first ≤ v ∧ v < K.first + K.count then (if s = 0 ∧ K.ex (v - K.first) = k then 1 else 0) else
        if s = 0 then 0 else now (K.col v) 0 fun j => rowAt T (if s = 1 then F.n else s - 2) (j / 4) (64 * (j % 4) + k))) (2 * H.words) 0) (F.n + 2) 0

variable {K : Kind} {R : Rows} {F : Form} {H H0 H1 : Half}

theorem fits {h : ℕ} {T} (hT : ∀ s ≤ F.n, ∀ c < 73, ∀ u < 256, R.at h s c u = rowAt T s c u) (a : smallK K h F H = true)
    (b : Span (rowsK K T F H) 0 64) : Fits K R h F H := by
  simp only [smallK, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, a5⟩, a6⟩ := a
  refine ⟨a1, a2, a3, fun j hj => of_decide_eq_true (all_of a5 j hj), ⟨a4, fun k hk => ?_⟩, fun r hr => ?_⟩
  · have c := b k (Nat.zero_le _) hk
    rw [rowsK, now_eq, Bool.and_eq_true, decide_eq_true_eq] at c
    refine ⟨c.1, fun s hs v => ?_⟩
    have d := all_of c.2 s hs
    rw [now_eq, Bool.and_eq_true] at d
    by_cases e : 2 * H.words ≤ v
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' e
      rw [entry, if_pos e, ← dig_right, Nat.eq_of_beq_eq_true d.1]
      exact ⟨Has.zero _, by norm_num⟩
    · have g := all_of d.2 v (by omega)
      simp only [now_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at g
      have lt : K.col v < 148 + 144 ∨ K.col v < 292 := by unfold Kind.col; split_ifs <;> omega
      rw [entry, if_neg e, hT _ (by split_ifs <;> omega) _ (by omega) _ (by omega), ← g.2]
      exact ⟨rfl, g.1⟩
  · obtain ⟨c, d⟩ := of_decide_eq_true (all_of a6 r hr)
    have t : turned r < 64 := by unfold turned; omega
    refine ⟨by simpa [d] using (power_eq (prime h) 24 1 (dig 32 H.steps r) 64 (by norm_num)).symm, fun a => ?_⟩
    rw [c, point_cast, point_cast, point_cast, ← pow_add,
      show (64 * a + turned r) / 2 ^ 18 * 2 ^ 9 + (64 * a + turned r) % 2 ^ 9 = 2 ^ 6 * (a / 4096 * 8 + a % 8) + turned r by omega,
      show 64 * a / 2 ^ 18 * 2 ^ 9 + 64 * a % 2 ^ 9 = 2 ^ 6 * (a / 4096 * 8 + a % 8) + 0 by omega, flipped_add _ t,
      show turned r / 2 ^ 18 * 2 ^ 9 + turned r % 2 ^ 9 = turned r by omega, show (64 * a + turned r) / 2 ^ 9 = 64 * a / 2 ^ 9 by omega,
      show turned r / 2 ^ 9 % 512 = 0 by omega]
    congr 1; ring

/-! ## The root -/

variable {salt : List UInt64} {dom : ℕ}

/-- The hash of the words before the cap and the cap, from the 64 digests of height eight in W. -/
noncomputable def top (salt : List UInt64) (dom : ℕ) (pre : List UInt64) (W : List ℕ) : List UInt64 :=
  Reg.hash salt 0 0x1d (pre ++ (List.range 16).flatMap (tower salt (dom + 1) (fun c => digest (entryAt W c)) 1))

theorem top_eq (g0 : Fits K R 0 F H0) (g1 : Fits K R 1 F H1) (pos : 0 < H0.words) {V W pre} {ns : List ℕ} (hs : ns = salt.map (·.toNat))
    (nodes : Span (fun b => nodeK F H0 H1 ns dom b (entryAt V b)) 0 16384)
    (blocks : Span (fun c => blockK ns (dom + 1) (fun i => entryAt V (256 * c + i)) (entryAt W c)) 0 64) :
    Reg.hash salt 0 0x1d (pre ++ (List.range 16).flatMap (tower salt (dom + 1) (hashed K R F.n H0.words H1.words salt dom) 9)) =
      top salt dom pre W := by
  subst hs
  refine congrArg (fun x => Reg.hash salt 0 0x1d (pre ++ x)) (List.flatMap_congr fun i hi => ?_)
  have hi := List.mem_range.1 hi
  refine congrArg _ (List.flatMap_congr fun j hj => ?_)
  have hj := List.mem_range.1 hj
  refine Eq.trans ?_ (block_spec (blocks (4 * i + j) (Nat.zero_le _) (by omega)))
  refine (tower_add _ 4 4 (4 * i + j) 0).symm.trans (tower_congr 4 0 fun x hx => ?_)
  exact node_spec g0 g1 pos (nodes _ (Nat.zero_le _) (by omega))

theorem tower_succ {f : ℕ → List UInt64} (d i : ℕ) : tower salt dom f (d + 1) i =
    Reg.hash salt 1 dom ((List.range 4).flatMap fun j => tower salt dom f d (4 * i + j)) := rfl

/-- The kinds of leaves of the module form and of pairs. -/
def modular : Kind := ⟨144, 44, exponent⟩
@[inherit_doc modular] def paired (S : Pair.Shape) : Kind := ⟨128, S.np, Pair.exponent S⟩

theorem shared_cols {n h i : ℕ} {k : ℕ × Array (Array ℕ)} (hk : k.2 = columns R n h k.1) :
    (if power (prime h) 24 1 (point h i) 64 = k.1 then k.2 else columns R n h (power (prime h) 24 1 (point h i) 64)) =
      columns R n h (power (prime h) 24 1 (point h i) 64) := by
  split_ifs with a
  exacts [by rw [hk, a], rfl]

theorem root_module (R : Rows) (n : ℕ) (salt : List UInt64) : root R n salt = Reg.hash salt 0 0x1d ([8, 3, 8, 512, 25, 19, 4, 2, 1, n.toUInt64] ++
    (List.range 16).flatMap (tower salt (886794 + 1) (hashed modular R n 168 94 salt 886794) 9)) := by
  have half : ∀ h k i m, k.2 = columns R n h k.1 → half R n k h i m = leaf modular R n h i m := fun h k i m hk => by
    simp only [Reg.half, shared_cols hk, words, mul_eq, leaf]
    refine List.map_congr_left fun w _ => congrArg Nat.toUInt64 (congrArg₂ (fun a b => a + 2 ^ 32 * b) ?_ ?_) <;>
      (simp only [value, modular, Kind.col, Nat.sub_sub]; split_ifs <;> first | omega | with_reducible rfl)
  have low : ∀ k k', k.2 = columns R n 0 k.1 → k'.2 = columns R n 1 k'.1 → ∀ d i,
      low R n salt k k' d i = tower salt (886794 + 1) (hashed modular R n 168 94 salt 886794) d i := fun k k' a b d => by
    induction d with
    | zero => exact fun i => by rw [Reg.low, half _ _ _ _ a, half _ _ _ _ b]; rfl
    | succ d ih => exact fun i => (congrArg (Reg.hash salt 1 _) (List.flatMap_congr fun j _ => ih (4 * i + j))).trans (tower_succ d i).symm
  have high : ∀ d i, high R n salt d i = tower salt (886794 + 1) (hashed modular R n 168 94 salt 886794) (d + 3) i := fun d => by
    induction d with
    | zero => exact fun i => by rw [Reg.high, low _ _ (by simp only [shared]) (by simp only [shared])]
    | succ d ih => 
      intro i
      rw [Reg.high, spread_eq, ← List.flatMap_def, ite_self, funext fun j => ih (4 * i + j)]
      exact (tower_succ (d + 3) i).symm
  simp only [root, spread_eq, ← List.flatMap_def, funext (high 6)]

theorem root_pair (S : Pair.Shape) (R : Rows) (n : ℕ) (salt : List UInt64) : Pair.root S R n salt = Reg.hash salt 0 0x1d (S.pre ++
    (List.range 16).flatMap (tower salt (S.dom + 1) (hashed (paired S) R n S.m0 S.m1 salt S.dom) 9)) := by
  have half : ∀ h k i m, k.2 = columns R n h k.1 → Pair.half S R n k h i m = leaf (paired S) R n h i m := fun h k i m hk => by
    simp only [Pair.half, shared_cols hk, leaf]
    refine List.map_congr_left fun w _ => congrArg Nat.toUInt64 (congrArg₂ (fun a b => a + 2 ^ 32 * b) ?_ ?_) <;>
      (simp only [value, paired, Kind.col, Nat.sub_sub]; split_ifs <;> first | omega | with_reducible rfl)
  have low : ∀ k k', k.2 = columns R n 0 k.1 → k'.2 = columns R n 1 k'.1 → ∀ d i,
      Pair.low S R n salt k k' d i = tower salt (S.dom + 1) (hashed (paired S) R n S.m0 S.m1 salt S.dom) d i := fun k k' a b d => by
    induction d with
    | zero => exact fun i => by rw [Pair.low, half _ _ _ _ a, half _ _ _ _ b]; rfl
    | succ d ih => exact fun i => (congrArg (Reg.hash salt 1 _) (List.flatMap_congr fun j _ => ih (4 * i + j))).trans (tower_succ d i).symm
  have high : ∀ d i, Pair.high S R n salt d i = tower salt (S.dom + 1) (hashed (paired S) R n S.m0 S.m1 salt S.dom) (d + 3) i := fun d => by
    induction d with
    | zero => exact fun i => by rw [Pair.high, low _ _ (by simp only [shared]) (by simp only [shared])]
    | succ d ih => 
      intro i
      rw [Pair.high, spread_eq, ← List.flatMap_def, ite_self, funext fun j => ih (4 * i + j)]
      exact (tower_succ (d + 3) i).symm
  simp only [Pair.root, spread_eq, ← List.flatMap_def, funext (high 6)]

end Aggregate.Honest.Packed
