import MoulinMajority.Proof.LinkFindSoftBase
import MoulinMajority.Proof.LinkFindSoftKey
open Moulin Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Linking.Soft
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding MoulinMajority.Linking.Keep
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {N : ℕ}

abbrev Point (N : ℕ) := (Dig × Dig) ⊕ Dig × Spot' N
def tail5 (nu rid : Dig) (s : Slot) (j : Fin 8) : List Bytes := [List.ofFn rid, List.ofFn nu, le 2 s.1, le 2 s.2, le 2 j]
def cellOf : Point N → Ora ⊕ Cell
  | .inl x => .inr (.pub (.g (label "audit") (encode [List.ofFn x.1, List.ofFn x.2])))
  | .inr (nu, .inl x, rid, s, j) => .inr (.pub (.g (label "dither") (encode (List.ofFn x :: tail5 nu rid s j))))
  | .inr (nu, .inr c, rid, s, j) => .inr (.own (2, c, label "dither", encode (tail5 nu rid s j)))
def readOf : (x : Point N) → Two Ora.Ans Cell.Ans (cellOf x) → Stream
  | .inl _, v | .inr (_, .inl _, _), v | .inr (_, .inr _, _), v => v
theorem enc_eq {l l' : List Bytes} (n : l.length ≤ 6) (h : ∀ p ∈ l, p.length ≤ 64) (e : encode l = encode l') : l = l' := by
  refine Byte.encode_inj l l' ((Byte.encode_length_le l fun p m => Byte.small_lt (by have := h p m; omega)).trans_lt (Byte.small_lt ?_)) e
  have := List.sum_le_card_nsmul (l.map fun p => 256 + p.length) 320 fun x m => by
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m; have := h p mp; omega
  simp only [List.length_map, smul_eq_mul] at this; omega
theorem tail5_short (nu rid s j) : ∀ p ∈ tail5 nu rid s j, p.length ≤ 64 := by simp [tail5, Byte.le_length]
theorem tail5_inj {nu rid s j nu' rid' s' j'} (e : tail5 nu rid s j = tail5 nu' rid' s' j') : nu = nu' ∧ rid = rid' ∧ s = s' ∧ j = j' := by
  simp only [tail5, List.cons.injEq, List.ofFn_inj, and_true] at e
  have two {m : ℕ} {a b : Fin m} (hm : m ≤ 256) (u : le 2 a = le 2 b) : a = b := Fin.ext (Byte.le_inj (by omega) (by omega) u)
  exact ⟨e.2.1, e.1, Prod.ext (two (by norm_num) e.2.2.1) (two (by norm_num) e.2.2.2.1), two (by norm_num) e.2.2.2.2⟩
theorem cellOf_inj : Injective (cellOf (N := N)) := by
  have ne : label "audit" ≠ label "dither" := by decide
  rintro (⟨a, b⟩ | ⟨nu, x | c, rid, s, j⟩) (⟨a', b'⟩ | ⟨nu', x' | c', rid', s', j'⟩) e <;>
    simp only [cellOf, Sum.inr.injEq, Cell.pub.injEq, Fun.g.injEq, Cell.own.injEq, Prod.mk.injEq, reduceCtorEq, ne, ne.symm, false_and, true_and] at e
  · have := enc_eq (by simp) (by simp) e
    simp only [List.cons.injEq, List.ofFn_inj, and_true] at this; rw [this.1, this.2]
  · have := enc_eq (by simp [tail5]) (List.forall_mem_cons.2 ⟨by simp, tail5_short _ _ _ _⟩) e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tail5_inj (List.cons.inj this).2; rw [List.ofFn_inj.1 (List.cons.inj this).1]
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := tail5_inj (enc_eq (by simp [tail5]) (tail5_short _ _ _ _) e.2); rw [Fin.ext e.1]
theorem readOf_law (x : Point N) : (laws Ora.law Cell.law (cellOf x)).map (readOf x) = unif Stream := by
  rcases x with _ | ⟨_, _ | _, _⟩ <;> exact PMF.map_id _
def Fits (A : Type) [Fintype A] (b : ℕ) : Prop := ∃ m ≤ b, Fintype.card A ≤ 2 ^ m
section
variable {A B : Type} [Fintype A] [Fintype B] {a b : ℕ}
theorem Fits.prod (h : Fits A a) (h' : Fits B b) : Fits (A × B) (a + b) := by
  obtain ⟨m, u, v⟩ := h; obtain ⟨m', u', v'⟩ := h'
  exact ⟨m + m', add_le_add u u', by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul v v'⟩
theorem Fits.arrow [inst : Fintype (A → B)] (h : Fits B b) (n : Fintype.card A ≤ a) : Fits (A → B) (b * a) := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  obtain ⟨m, u, v⟩ := h
  exact ⟨m * Fintype.card A, Nat.mul_le_mul u n, by rw [Fintype.card_fun, pow_mul]; exact Nat.pow_le_pow_left v _⟩
theorem Fits.sum (h : Fits A a) (h' : Fits B b) : Fits (A ⊕ B) (a + b + 1) := by
  obtain ⟨m, u, v⟩ := h; obtain ⟨m', u', v'⟩ := h'
  refine ⟨m + m' + 1, by omega, ?_⟩
  rw [Fintype.card_sum, pow_succ, mul_two]
  exact add_le_add (v.trans (Nat.pow_le_pow_right two_pos (by omega))) (v'.trans (Nat.pow_le_pow_right two_pos (by omega)))
theorem Fits.equiv (e : A ≃ B) (h : Fits B b) : Fits A b := by rwa [Fits, Fintype.card_congr e]
theorem Fits.mono (h : Fits A a) (u : a ≤ b) : Fits A b := h.imp fun _ v => ⟨v.1.trans u, v.2⟩
end
theorem fits_fin {n b : ℕ} (h : n ≤ 2 ^ b) : Fits (Fin n) b := ⟨b, le_rfl, by rwa [Fintype.card_fin]⟩
theorem card_choice (h : N ≤ 2 ^ 300) : Fits (Choice N) (2 ^ 40) := by
  have slot : Fintype.card Slot ≤ 8256 := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have dig : Fits Dig (8 * 64) := (fits_fin (by norm_num)).arrow (Fintype.card_fin _).le
  have fs : Fits (Finset (Fin 129)) 129 := ⟨129, le_rfl, by rw [Fintype.card_finset, Fintype.card_fin]⟩
  have fp : Fits Fp 44 := ⟨44, le_rfl, by rw [ZMod.card]; norm_num⟩
  have val : Fits (Both Fp) (44 * 2816) := .equiv Find.flatEquiv (fp.arrow (Fintype.card_fin _).le)
  have b : Fits (Fin 64) 6 := fits_fin (by norm_num)
  exact (((fits_fin (b := 6) (by norm_num)).prod (fits_fin (b := 7) (by norm_num))).prod (b.prod (fs.prod (fs.prod (dig.prod
    (((dig.sum (fits_fin h)).arrow slot).prod (val.arrow slot))))))).mono (by norm_num)
theorem tiny {C m : ℕ} {n : ℝ} (hm : m ≤ 2 ^ 40) (hC : C ≤ 2 ^ m) (hn : 2 ^ 80 ≤ n) :
    (C : ℝ≥0∞) * .ofReal (Real.exp (n * (1 / 2 ^ 39 - 1 / 2 ^ 33 * Real.log 2))) ≤ .ofReal (1 / 2 ^ 33) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have c : (C : ℝ) ≤ Real.exp (2 ^ 40) := by
    calc (C : ℝ) ≤ 2 ^ m := by exact_mod_cast hC
      _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) m
      _ ≤ _ := by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.2 (by exact_mod_cast hm)
  have l := Real.log_two_gt_d9
  have e : n * (1 / 2 ^ 39 - 1 / 2 ^ 33 * Real.log 2) ≤ -(2 ^ 46) := by nlinarith
  refine (mul_le_mul c (Real.exp_le_exp.2 e) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show (2 : ℝ) ^ 40 + -(2 ^ 46) = -(2 ^ 46 - 2 ^ 40) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 ^ 46 - 2 ^ 40)])
def Worse (W : Point N → Stream) : Prop := ∃ κ : Choice N,
  .ofReal (1 / 2 ^ 33) < avg (unif Dig) fun nu => mark κ (fun x => W (.inl x)) fun s => W (.inr (nu, s))
theorem worse_rare (h : N ≤ 2 ^ 300) : avg (unif (Point N → Stream)) (fun W => flag (Worse W)) ≤ .ofReal (1 / 2 ^ 33) := by
  obtain ⟨m, hm, hC⟩ := card_choice h
  have n : (2 : ℝ) ^ 80 ≤ Fintype.card Dig := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast
    calc (2 : ℝ) ^ 80 = 256 ^ 10 := by norm_num
      _ ≤ 256 ^ 64 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  refine (avg_sum_type (ι := Dig × Dig) (κ := Dig × Spot' N) fun A S => flag (∃ κ : Choice N,
    .ofReal (1 / 2 ^ 33) < avg (unif Dig) fun nu => mark κ A fun s => S (nu, s))).trans_le ?_
  refine (avg_mono _ fun A => (union _ _ fun κ => ?_).trans (tiny hm hC n)).trans_eq (avg_const ..)
  exact (avg_curry fun S : Dig → Spot' N → Stream => flag (.ofReal (1 / 2 ^ 33) < avg (unif Dig) fun nu => mark κ A (S nu))).trans_le
    (tail (mark κ A) (mark_le κ A) (by positivity) (by positivity) (mark_mean κ A))
end MoulinMajority.Linking.Soft
namespace MoulinMajority.ByteBlame.Finding
open Shared.Games Common MoulinMajority.Linking MoulinMajority.Linking.Soft
open Common.Hop.Key (avg_const avg_mono)
theorem soft : Soft := fun G N ok h => by
  obtain ⟨p, p1, p2⟩ := Soft.whole cellOf cellOf_inj readOf readOf_law (Worse (N := N))
  refine ⟨[p], .ofReal (1 / 2 ^ 33), ?_, fun g _ => iSup₂_le fun θ fit => ?_⟩
  · rw [List.map_singleton, List.sum_singleton, p1]
    refine (add_le_add (worse_rare h) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (1 / 2 ^ 33 + 1 / 2 ^ 33 : ℝ) = 1 / 2 ^ 32 by norm_num,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  rw [List.map_singleton, List.sum_singleton, p2]
  refine (avg_mono _ fun nu => chance_le g ok fit nu).trans ?_
  have e (nu : Dig) : ditherAt (N := N) g nu = fun s => readOf (.inr (nu, s)) (g (cellOf (.inr (nu, s)))) :=
    funext fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl
  by_cases u : Worse (N := N) fun j => readOf j (g (cellOf j))
  · rw [flag, if_pos u]; exact le_add_right ((avg_mono _ fun _ => mark_le ..).trans_eq (avg_const ..))
  · simp only [e]; exact le_add_left (not_lt.1 fun w => u ⟨_, w⟩)
end MoulinMajority.ByteBlame.Finding
