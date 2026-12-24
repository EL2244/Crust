import Mathlib
/-! Theorem 3(d): the step, with and without issuance, and the cap over a whole history. -/
namespace StorageCounting

/-- Notes worth at least v contribute at least v each to the sum. -/
theorem ms_count_mul_le_sum (v : ℕ) (m : Multiset ℕ) :
    m.countP (fun x => v ≤ x) * v ≤ m.sum := by
  refine Multiset.induction_on m ?_ ?_
  · simp
  · intro a m ih
    by_cases c : v ≤ a <;> simp [Multiset.countP_cons, c] <;> nlinarith

/-- If no note reaches v, each note is worth at most v - 1. -/
theorem ms_sum_small (v : ℕ) (m : Multiset ℕ) (h : m.countP (fun x => v ≤ x) = 0) :
    m.sum + Multiset.card m ≤ Multiset.card m * v := by
  revert h
  refine Multiset.induction_on m ?_ ?_
  · simp
  · intro a m ih h0
    have ha : ¬ v ≤ a := by
      intro c
      simp [Multiset.countP_cons, c] at h0
    have h1 : m.countP (fun x => v ≤ x) = 0 := by simpa [Multiset.countP_cons, ha] using h0
    have h2 := ih h1
    have ha' : a + 1 ≤ v := by omega
    rw [Multiset.sum_cons, Multiset.card_cons]
    nlinarith

/-- The count of notes worth at least v is at most the number of notes. -/
theorem ms_count_le_card (v : ℕ) (m : Multiset ℕ) :
    m.countP (fun x => v ≤ x) ≤ Multiset.card m := by
  refine Multiset.induction_on m ?_ ?_
  · simp
  · intro a m ih
    by_cases c : v ≤ a <;> simp [Multiset.countP_cons, c] <;> omega

/-- One tx with at most k inputs and k outputs: the count of notes worth at least v grows by at most
k - 1, or by at most k if the outputs sum to more than the inputs (issuance). -/
theorem cap_step (ins outs : Multiset ℕ) (k v : ℕ) (hv : 0 < v) (hk : 0 < k)
    (hi : Multiset.card ins ≤ k) (ho : Multiset.card outs ≤ k) :
    outs.countP (fun x => v ≤ x) + 1 ≤
      ins.countP (fun x => v ≤ x) + k + (if outs.sum ≤ ins.sum then 0 else 1) := by
  have hc : outs.countP (fun x => v ≤ x) ≤ k := (ms_count_le_card v outs).trans ho
  split_ifs with hb
  · by_contra c
    have z : ins.countP (fun x => v ≤ x) = 0 := by omega
    have e : outs.countP (fun x => v ≤ x) = k := by omega
    have a := ms_count_mul_le_sum v outs
    have b := ms_sum_small v ins z
    rw [e] at a
    have m1 := Nat.mul_le_mul_right v hi
    have m2 := Nat.mul_pos hk hv
    rcases Nat.eq_zero_or_pos (Multiset.card ins) with h0 | h0
    · rw [h0, zero_mul, add_zero] at b
      linarith
    · linarith
  · omega

/-- A transaction: its inputs, its outputs, and its size bound j. -/
structure Tx where
  ins : Multiset ℕ
  outs : Multiset ℕ
  j : ℕ

/-- Issuance indicator: 1 iff the outputs sum to more than the inputs. -/
def chi (tx : Tx) : ℕ := if tx.outs.sum ≤ tx.ins.sum then 0 else 1

/-- Live notes after the first t transactions of history h, starting empty. -/
def ledger (h : ℕ → Tx) : ℕ → Multiset ℕ
  | 0 => 0
  | t + 1 => ledger h t - (h t).ins + (h t).outs

/-- A transaction spends live notes, with at most j inputs and at most j outputs, where j ≥ 1. -/
def Valid (L : Multiset ℕ) (tx : Tx) : Prop :=
  tx.ins ≤ L ∧ 0 < tx.j ∧ Multiset.card tx.ins ≤ tx.j ∧ Multiset.card tx.outs ≤ tx.j

/-- The page's N*: N*_0 = 0, N*_t = min (N*_{t-1} + j_t - 1 + χ_t) ⌊V_t / v⌋. -/
def nstar (h : ℕ → Tx) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => min (nstar h v t + (h t).j - 1 + chi (h t)) ((ledger h (t + 1)).sum / v)

/-- Theorem 3(d): after t valid transactions, at most N*_t live notes are worth at least v. -/
theorem cap_chain (h : ℕ → Tx) (v t : ℕ) (hv : 0 < v)
    (hval : ∀ s < t, Valid (ledger h s) (h s)) :
    (ledger h t).countP (fun x => v ≤ x) ≤ nstar h v t := by
  induction t with
  | zero => simp [ledger, nstar]
  | succ t ih =>
    obtain ⟨hle, hj, hi, ho⟩ := hval t (by omega)
    have ih' := ih (fun s hs => hval s (by omega))
    have key := cap_step (h t).ins (h t).outs (h t).j v hv hj hi ho
    have hchi : chi (h t) = if (h t).outs.sum ≤ (h t).ins.sum then 0 else 1 := rfl
    rw [← hchi] at key
    have hL : ledger h t - (h t).ins + (h t).ins = ledger h t := by
      exact Multiset.sub_add_cancel hle
    have hsplit : (ledger h t).countP (fun x => v ≤ x) =
        (ledger h t - (h t).ins).countP (fun x => v ≤ x) + (h t).ins.countP (fun x => v ≤ x) := by
      rw [← Multiset.countP_add, hL]
    have hnew : (ledger h (t + 1)).countP (fun x => v ≤ x) =
        (ledger h t - (h t).ins).countP (fun x => v ≤ x) + (h t).outs.countP (fun x => v ≤ x) := by
      show (ledger h t - (h t).ins + (h t).outs).countP (fun x => v ≤ x) = _
      rw [Multiset.countP_add]
    have hcap := ms_count_mul_le_sum v (ledger h (t + 1))
    show (ledger h (t + 1)).countP (fun x => v ≤ x) ≤
      min (nstar h v t + (h t).j - 1 + chi (h t)) ((ledger h (t + 1)).sum / v)
    apply le_min
    · omega
    · exact (Nat.le_div_iff_mul_le hv).2 hcap

/-- The minting history: every transaction has no inputs, one output of value v, and j = 1. -/
def mintHist (v : ℕ) : ℕ → Tx := fun _ => ⟨0, {v}, 1⟩

/-- In the minting history the ledger after t steps is t copies of v. -/
theorem mint_ledger (v t : ℕ) : ledger (mintHist v) t = Multiset.replicate t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show ledger (mintHist v) t - 0 + {v} = _
    rw [ih, Multiset.replicate_succ]
    rw [tsub_zero, add_comm, Multiset.singleton_add]

/-- Each minting transaction issues value. -/
theorem mint_chi (v t : ℕ) (hv : 0 < v) : chi (mintHist v t) = 1 := by
  unfold chi mintHist
  simp only [Multiset.sum_singleton, Multiset.sum_zero]
  rw [if_neg (by omega)]

/-- In the minting history N*_t = t. -/
theorem mint_nstar (v t : ℕ) (hv : 0 < v) : nstar (mintHist v) v t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show min (nstar (mintHist v) v t + (mintHist v t).j - 1 + chi (mintHist v t))
      ((ledger (mintHist v) (t + 1)).sum / v) = t + 1
    have hj : (mintHist v t).j = 1 := rfl
    rw [ih, hj, mint_chi v t hv, mint_ledger, Multiset.sum_replicate, smul_eq_mul,
      Nat.mul_div_cancel _ hv]
    omega

/-- The cap is tight: in the minting history every transaction is valid and after t steps
exactly N*_t = t live notes are worth at least v. -/
theorem cap_chain_tight (v t : ℕ) (hv : 0 < v) :
    (∀ s, Valid (ledger (mintHist v) s) (mintHist v s)) ∧
      (ledger (mintHist v) t).countP (fun x => v ≤ x) = nstar (mintHist v) v t ∧
      nstar (mintHist v) v t = t := by
  refine ⟨fun s => ?_, ?_, mint_nstar v t hv⟩
  · refine ⟨Multiset.zero_le _, Nat.one_pos, ?_, ?_⟩
    · show Multiset.card (0 : Multiset ℕ) ≤ 1
      simp
    · show Multiset.card ({v} : Multiset ℕ) ≤ 1
      simp
  · rw [mint_nstar v t hv, mint_ledger]
    rw [Multiset.countP_eq_card.2 (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]),
      Multiset.card_replicate]

#print axioms mint_ledger
#print axioms mint_chi
#print axioms mint_nstar
#print axioms cap_chain_tight
#print axioms ms_count_mul_le_sum
#print axioms ms_sum_small
#print axioms ms_count_le_card
#print axioms cap_step
#print axioms cap_chain
/-- One note of value 3v is minted and then split, with j = 2 and no new value. -/
def splitHist (v : ℕ) : ℕ → Tx
  | 0 => ⟨0, {3 * v}, 1⟩
  | _ + 1 => ⟨{3 * v}, {v, 2 * v}, 2⟩

/-- The split reaches the bound where it is below the total value divided by v. -/
theorem cap_chain_tight_split (v : ℕ) (hv : 0 < v) :
    (∀ s < 2, Valid (ledger (splitHist v) s) (splitHist v s)) ∧ chi (splitHist v 1) = 0 ∧
      (ledger (splitHist v) 2).countP (fun x => v ≤ x) = 2 ∧ nstar (splitHist v) v 2 = 2 ∧
      (ledger (splitHist v) 2).sum / v = 3 := by
  have l1 : ledger (splitHist v) 1 = {3 * v} := by
    show (0 : Multiset ℕ) - 0 + {3 * v} = _
    simp
  have l2 : ledger (splitHist v) 2 = {v, 2 * v} := by
    show ledger (splitHist v) 1 - {3 * v} + {v, 2 * v} = _
    rw [l1]
    simp
  have hs : (ledger (splitHist v) 2).sum = 3 * v := by
    rw [l2]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    ring
  have hdiv : (ledger (splitHist v) 2).sum / v = 3 := by
    rw [hs, Nat.mul_div_cancel 3 hv]
  have chi1 : chi (splitHist v 1) = 0 := by
    show (if ({v, 2 * v} : Multiset ℕ).sum ≤ ({3 * v} : Multiset ℕ).sum then 0 else 1) = 0
    rw [if_pos (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)]
  have chi0 : chi (splitHist v 0) = 1 := by
    show (if ({3 * v} : Multiset ℕ).sum ≤ (0 : Multiset ℕ).sum then 0 else 1) = 1
    rw [if_neg (by simp only [Multiset.sum_singleton, Multiset.sum_zero]; omega)]
  have nstar1 : nstar (splitHist v) v 1 = 1 := by
    show min (nstar (splitHist v) v 0 + (splitHist v 0).j - 1 + chi (splitHist v 0))
      ((ledger (splitHist v) 1).sum / v) = 1
    rw [chi0, l1, Multiset.sum_singleton, Nat.mul_div_cancel 3 hv]
    show min (0 + 1 - 1 + 1) 3 = 1
    rfl
  have nstar2 : nstar (splitHist v) v 2 = 2 := by
    show min (nstar (splitHist v) v 1 + (splitHist v 1).j - 1 + chi (splitHist v 1))
      ((ledger (splitHist v) 2).sum / v) = 2
    rw [nstar1, chi1, hdiv]
    show min (1 + 2 - 1 + 0) 3 = 2
    rfl
  refine ⟨?_, chi1, ?_, nstar2, hdiv⟩
  · intro s hs
    interval_cases s
    · show (0 : Multiset ℕ) ≤ 0 ∧ 0 < 1 ∧ Multiset.card (0 : Multiset ℕ) ≤ 1 ∧
        Multiset.card ({3 * v} : Multiset ℕ) ≤ 1
      simp
    · show ({3 * v} : Multiset ℕ) ≤ ledger (splitHist v) 1 ∧ 0 < 2 ∧
        Multiset.card ({3 * v} : Multiset ℕ) ≤ 2 ∧ Multiset.card ({v, 2 * v} : Multiset ℕ) ≤ 2
      rw [l1]
      simp
  · rw [l2, Multiset.countP_eq_card.2 (fun x hx => by simp at hx; omega)]
    simp

end StorageCounting
#print axioms StorageCounting.cap_chain_tight_split
