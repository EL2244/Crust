import Aggregate.Honest.Proof.Kernel.Defs
import Aggregate.Kernel.Proof.BytesRead
import Aggregate.Kernel.Proof.Product
import Aggregate.Kernel.Proof.RowsHit

/-! # The tests on rows are sound -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields

namespace Aggregate.Honest.Kernel

theorem allK_spec {f : ℕ → Bool} : ∀ {k i : ℕ}, allK f k i = true → ∀ j, i ≤ j → j < i + k → f j = true
  | 0, _, _, _, _, _ => by omega
  | k + 1, i, h, j, a, b => by
    obtain ⟨h1, h2⟩ := and_rec.1 h
    rcases Nat.eq_or_lt_of_le a with rfl | a
    exacts [h1, allK_spec (i := i + 1) h2 j a (by omega)]

/-- The number n is the packed form of e. -/
def Is (n : ℕ) (e : E4) : Prop := n < 2 ^ 256 ∧ el n = e

theorem Is.zero : Is 0 0 := ⟨by positivity, el_zero⟩
theorem Is.one : Is 1 1 := ⟨by norm_num, (el_pack 1).trans emb_one⟩
theorem Is.of (p : Q) : Is (pack p) (emb p) := ⟨pack_lt p, el_pack p⟩
theorem Is.cast {n e e'} (h : Is n e) (he : e = e') : Is n e' := he ▸ h
theorem Is.xor {a b x y} (ha : Is a x) (hb : Is b y) : Is (Nat.xor a b) (x + y) :=
  ⟨Nat.xor_lt_two_pow ha.1 hb.1, by rw [← ha.2, ← hb.2]; exact (congrArg emb (ofN_xor' a b)).trans (emb_add _ _)⟩
theorem Is.eq {a b x y} (ha : Is a x) (hb : Is b y) (h : Nat.beq a b = true) : x = y := by
  rw [← ha.2, ← hb.2, Nat.eq_of_beq_eq_true h]
theorem Is.nmul {a b x y} (ha : Is a x) (hb : Is b y) : Is (Kernel.nmul a b) (x * y) ∧ Is (nmulG a b) (x * y) := by
  rw [← ha.2, ← hb.2, ← pack_ofN' ha.1, ← pack_ofN' hb.1, nmul_pack, nmulG_pack, el_pack, el_pack, ← emb_mul]
  exact ⟨.of _, .of _⟩
theorem Is.mul {a b x y} (ha : Is a x) (hb : Is b y) : Is (mulK a b) (x * y) := by
  cases a
  · exact Is.zero.cast (by rw [← ha.2, el_zero, zero_mul])
  cases b
  · exact Is.zero.cast (by rw [← hb.2, el_zero, mul_zero])
  · exact (ha.nmul hb).1
theorem Is.sum {f : ℕ → ℕ} {g : ℕ → E4} : ∀ {k}, (∀ i < k, Is (f i) (g i)) → Is (sumK f k) (∑ i ∈ range k, g i)
  | 0, _ => Is.zero
  | k + 1, h => ((h k (by omega)).xor (Is.sum fun i hi => h i (by omega))).cast (by rw [sum_range_succ, add_comm])

theorem is_word {w : ℕ} (hw : w < 2 ^ 64) (i : ℕ) (hi : i < 4) :
    Is (w <<< (64 * i)) (Y ^ i * algebraMap K E4 (word w)) := by
  have e : w = (UInt64.ofNat w).toNat := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw]
  generalize UInt64.ofNat w = x at e
  subst e
  have z : ∀ p : Q, pack p = x.toNat <<< (64 * i) → emb p = Y ^ i * algebraMap K E4 (wd x) →
      Is (x.toNat <<< (64 * i)) (Y ^ i * algebraMap K E4 (word x.toNat)) := fun p a b => a ▸ (Is.of p).cast b
  interval_cases i
  · exact z ⟨x, 0, 0, 0⟩ (by simp [pack, nv_eq]) (by simp [emb_eq])
  · exact z ⟨0, x, 0, 0⟩ (by simp [pack, nv_eq]) (by simp [emb_eq, mul_comm])
  · exact z ⟨0, 0, x, 0⟩ (by simp [pack, nv_eq]) (by simp [emb_eq, mul_comm])
  · exact z ⟨0, 0, 0, x⟩ (by simp [pack, nv_eq]) (by simp [emb_eq, mul_comm])

theorem Is.smul {a w x} (ha : Is a x) (hw : w < 2 ^ 64) : Is (smulK a w) (x * algebraMap K E4 (word w)) := by
  have p : ∀ i < 4, a = 1 <<< (64 * i) → x = Y ^ i := fun i hi e => by
    have := (is_word (w := 1) (by norm_num) i hi).2
    rw [← ha.2, e, this, show word 1 = 1 from wd_one, map_one, mul_one]
  cases w
  · exact Is.zero.cast (by rw [show word 0 = 0 from wd_zero, map_zero, mul_zero])
  rename_i w
  have e : smulK a (w + 1) = cond (Nat.beq a 1) (w + 1) (cond (Nat.beq a (2 ^ 64)) ((w + 1) <<< 64)
      (cond (Nat.beq a (2 ^ 128)) ((w + 1) <<< 128) (cond (Nat.beq a (2 ^ 192)) ((w + 1) <<< 192) (nmulG a (w + 1))))) := by
    simp only [← rec_cond]; rfl
  simp only [e, Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs with a0 a1 a2 a3
  · exact p 0 (by omega) a0 ▸ is_word hw 0 (by omega)
  · exact p 1 (by omega) a1 ▸ is_word hw 1 (by omega)
  · exact p 2 (by omega) a2 ▸ is_word hw 2 (by omega)
  · exact p 3 (by omega) a3 ▸ is_word hw 3 (by omega)
  · exact (ha.nmul ((is_word hw 0 (by omega)).cast (by simp))).2

variable {D : Dat} {T : Tab}

/-- The table that the columns hold. -/
noncomputable def table (T : Tab) (z : ℕ) : K := word (colK T (z / 64) >>> (64 * (z % 64)) % 2 ^ 64)

theorem table_zero {z : ℕ} (h : 64 * T.n ≤ z) : table T z = 0 := by
  have : colK T (z / 64) = 0 := by
    rw [colK, show Nat.ble T.n (z / 64) = true from Nat.ble_eq_true_of_le (by omega)]
  rw [table, this, Nat.zero_shiftRight]
  exact wd_zero

theorem word_eq {ly : Layout} (hl : ly.lu = 6) (n : ℕ) {c : ℕ} (hc : c < 64) :
    wordK T n c < 2 ^ 64 ∧ word (wordK T n c) = table T (ly.phys (c + 64 * n)) := by
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  have e : ly.phys (c + 64 * n) = n % 64 + 64 * (64 * (n / 64) + c) := by
    rw [Layout.phys, hl, show (c + 64 * n) / 64 = n by omega, show (c + 64 * n) % 64 = c by omega, add_comm c]; rfl
  rw [table, e, show (n % 64 + 64 * (64 * (n / 64) + c)) / 64 = 64 * (n / 64) + c by omega,
    show (n % 64 + 64 * (64 * (n / 64) + c)) % 64 = n % 64 by omega]
  rfl

theorem entries_is (h0 : valAt D 0 = 1) {ly : Layout} (hl : ly.lu = 6) (c base : ℕ) : ∀ k n, Is (entriesK D T c base k n)
    ((rowList k n).map fun e => el (valAt D c) * el (valAt D e.2) *
      algebraMap K E4 (table T (ly.phys (e.1 + 64 * base)))).sum
  | 0, _ => Is.zero
  | k + 1, n => by
    have w := word_eq (T := T) hl base (show n &&& 63 < 64 from Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num))
    have p := prodAt_eq (D := D) nmul_pack h0 c (n >>> 6 &&& 16383)
    rw [← prodK_eq] at p
    exact ((Is.smul p w.1).xor (entries_is h0 hl c base k (n >>> 20))).cast (by rw [w.2]; rfl)

theorem dot_is (h0 : valAt D 0 = 1) {ly : Layout} (hl : ly.lu = 6) {N : ℕ} (hN : ∀ y, N ≤ y → table T (ly.phys y) = 0)
    (sh : ℕ) : ∀ l : List Hit, Is (dotK D T sh l)
      (∑ y ∈ range N, (l.map (gives D nmul sh y)).sum * algebraMap K E4 (table T (ly.phys y)))
  | [] => Is.zero.cast (by simp)
  | ⟨m, k, c⟩ :: l => by
    have ih := dot_is h0 hl hN sh l
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, gives]
    show Is (@Nat.rec (fun _ => ℕ) (dotK D T sh l) (fun _ _ => Nat.xor (entriesK D T k c
      (Nat.land (rowNum D (f16 m sh)) 255) (Nat.shiftRight (rowNum D (f16 m sh)) 8)) (dotK D T sh l)) (f16 m sh)) _
    cases e : f16 m sh with
    | zero => exact ih.cast (by simp [gives])
    | succ id =>
      refine ((entries_is h0 hl k c _ _).xor ih).cast (congrArg₂ _ ?_ rfl)
      simp only [Nat.succ_ne_zero, if_false, blockEl, rowOf, lit_at, lane_rowGo nmul_pack h0, rowNum, getK_eq]
      have lt := rowList_lt (Nat.land (D.rows.get (id + 1)) 255) (Nat.shiftRight (D.rows.get (id + 1)) 8)
      generalize rowList _ _ = es at lt
      induction es with
      | nil => simp
      | cons x es ih =>
        have hx := lt x (.head _)
        rw [List.map_cons, List.sum_cons, ih fun e he => lt e (.tail _ he)]
        have one : ∑ y ∈ range N, (if x.1 + 64 * c = y then el (valAt D k) * el (valAt D x.2) else 0) *
            algebraMap K E4 (table T (ly.phys y)) = el (valAt D k) * el (valAt D x.2) *
              algebraMap K E4 (table T (ly.phys (x.1 + 64 * c))) := by
          simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]
          split_ifs with h
          · rfl
          · rw [hN _ (not_lt.1 h), map_zero, mul_zero]
        rw [← one, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [List.map_cons, List.sum_cons, ← add_mul]
        congr 1
        split_ifs <;> first | omega | simp

variable {E : Type} [Field E] [Algebra E E4] {S : Sys K E E4} {L : Terms}

/-- The blocks give the products, the groups and the linear rows. -/
theorem blocks_sound (hD : D.ok = true) (ha : D.agrees L = true) (hM : S.Ms S.ty = mats L 0) (hl : S.ly.lu = 6)
    (hm : S.ly.mi = D.ly.mi) (hN : ∀ y, 2 ^ S.ly.mu ≤ y → table T (S.ly.phys y) = 0)
    (h : ∀ R < 2 ^ S.ly.mi, blockK D T R = true) : S.Items12 (table T) ∧ ∀ x < 2 ^ S.ly.m, S.MW (table T) 3 x = 0 := by
  simp only [Dat.ok, Bool.and_eq_true, decide_eq_true_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hd⟩, h0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hD
  simp only [Dat.agrees, Bool.and_eq_true, decide_eq_true_eq] at ha
  have row : ∀ (j : Fin 4) R (half r : ℕ), R < 2 ^ S.ly.mi → half < 2 → r < 16 →
      Is (atK D T R (4 * j + half) r) (S.MW (table T) j (32 * R + (16 * half + r))) := fun j R half r hR hh hr => by
    refine (dot_is h0 hl hN _ _).cast (sum_congr rfl fun y _ => ?_)
    rw [hM, mats_hits nmul_pack h0 (hd ▸ hk) ha.2 j (hd ▸ hm ▸ hR) (by omega), partK_eq, hitsIn,
      subGo_sum D nmul _ (show Nat.mul 16 r ≤ 240 by show 16 * r ≤ 240; omega)]
    congr 4
    show 256 * (4 * j + half) + 16 * r = _
    ring
  have cut : ∀ x < 2 ^ S.ly.m, x / 32 < 2 ^ S.ly.mi := fun x hx => by rw [Layout.m, pow_add] at hx; omega
  have each := fun R hR r (hr : r < 16) => and_rec.1 (allK_spec (and_rec.1 (h R hR)).1 r (Nat.zero_le _) (by omega))
  refine ⟨⟨fun x hx hb => ?_, fun g hg => ?_⟩, fun x hx => ?_⟩
  · have lo : x % 32 < 16 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hb
      omega
    have e : x = 32 * (x / 32) + (16 * 0 + x % 32) := by omega
    have r := fun j => row j _ 0 _ (cut x hx) two_pos lo
    rw [e]
    exact ((r 0).mul (r 1)).eq (r 2) (each _ (cut x hx) _ lo).1
  · have r := fun j l (hl : l < 16) => (row j g 1 l hg one_lt_two hl).cast
      (congrArg _ (show 32 * g + (16 * 1 + l) = l + 16 + 32 * g by omega))
    exact (Is.sum fun l hl => (r 0 l hl).mul (r 1 l hl)).eq (Is.sum (r 2)) (and_rec.1 (h g hg)).2
  · have lo : x % 16 < 16 := by omega
    have both := and_rec.1 (each _ (cut x hx) _ lo).2
    obtain e | e : x = 32 * (x / 32) + (16 * 0 + x % 16) ∨ x = 32 * (x / 32) + (16 * 1 + x % 16) := by omega
    · rw [e]; exact (row 3 _ 0 _ (cut x hx) two_pos lo).eq Is.zero both.1
    · rw [e]; exact (row 3 _ 1 _ (cut x hx) one_lt_two lo).eq Is.zero both.2

end Aggregate.Honest.Kernel
