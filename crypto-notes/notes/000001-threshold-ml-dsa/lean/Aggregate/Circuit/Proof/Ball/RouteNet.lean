import Aggregate.Circuit.Proof.Ball.Sem
import Aggregate.Circuit.Proof.BallBase.RouteNet

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (s : ℕ → ℕ)

def nOf8 (m : ℕ) : ℕ := (207 + nacc s m) % 256

def ctl8 (l sw : ℕ) : Bool :=
  (nOf8 s (sw / 2 ^ l * 2 ^ (l + 1) + 2 ^ l)).testBit l ^^
    decide (nOf8 s (sw / 2 ^ l * 2 ^ (l + 1) + 2 ^ l) % 2 ^ l ≤ sw % 2 ^ l)

def net8 : ℕ → ℕ → ℕ
  | 0, p => s p
  | l + 1, p => if ctl8 s l (swOf l p) then net8 l (partner l p) else net8 l p

theorem net8_succ (l p : ℕ) :
    net8 s (l + 1) p = if ctl8 s l (swOf l p) then net8 s l (partner l p) else net8 s l p := rfl

theorem step_arith8 (l : ℕ) (hl : l ≤ 7) (k Tk Tm : ℕ) (hk : k < 256) (hTk : Tk < 49) (hTm : Tm ≤ 49)
    (hlo : k < k / 2 ^ (l + 1) * 2 ^ (l + 1) + 2 ^ l → Tk + 1 ≤ Tm ∧ Tm ≤ Tk + (k / 2 ^ (l + 1) * 2 ^ (l + 1) + 2 ^ l - k))
    (hhi : k / 2 ^ (l + 1) * 2 ^ (l + 1) + 2 ^ l ≤ k → Tm ≤ Tk ∧ Tk ≤ Tm + (k - (k / 2 ^ (l + 1) * 2 ^ (l + 1) + 2 ^ l))) :
    (if (decide ((207 + Tm) % 256 / 2 ^ l % 2 = 1) ^^ decide ((207 + Tm) % 256 % 2 ^ l ≤ (207 + Tk) % 2 ^ l)) = true
      then (if (k / 2 ^ (l + 1) * 2 ^ (l + 1) + (207 + Tk) % 2 ^ (l + 1)) / 2 ^ l % 2 = 0
        then k / 2 ^ (l + 1) * 2 ^ (l + 1) + (207 + Tk) % 2 ^ (l + 1) + 2 ^ l
        else k / 2 ^ (l + 1) * 2 ^ (l + 1) + (207 + Tk) % 2 ^ (l + 1) - 2 ^ l)
      else k / 2 ^ (l + 1) * 2 ^ (l + 1) + (207 + Tk) % 2 ^ (l + 1)) = k / 2 ^ l * 2 ^ l + (207 + Tk) % 2 ^ l := by
  by_cases hp : (207 + Tm) % 256 / 2 ^ l % 2 = 1 <;> by_cases hq : (207 + Tm) % 256 % 2 ^ l ≤ (207 + Tk) % 2 ^ l <;>
    simp only [hp, hq, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true] <;>
    interval_cases l <;> simp only [Nat.reducePow, Nat.reduceAdd, zero_add] at * <;> (try split_ifs) <;> omega

theorem net_inv8 : ∀ l ≤ 8, ∀ k < 256, nacc s k < 49 ∧ s k ≤ 207 + nacc s k →
    net8 s l (k / 2 ^ l * 2 ^ l + (207 + nacc s k) % 2 ^ l) = s k
  | 0, _, k, _, _ => by simp [net8, Nat.mod_one]
  | l + 1, hl, k, hk, hacc => by
      have hl7 : l ≤ 7 := by omega
      have ih := net_inv8 l (by omega) k hk hacc
      set Tk := nacc s k with hTk
      set m := k / 2 ^ (l + 1) * 2 ^ (l + 1) + 2 ^ l with hm
      set P' := k / 2 ^ (l + 1) * 2 ^ (l + 1) + (207 + Tk) % 2 ^ (l + 1) with hP
      have h1 : swOf l P' / 2 ^ l * 2 ^ (l + 1) + 2 ^ l = m := by
        simp only [swOf, hP, hm]; interval_cases l <;> simp only [Nat.reducePow, Nat.reduceAdd, zero_add] <;> omega
      have h2 : swOf l P' % 2 ^ l = (207 + Tk) % 2 ^ l := by
        simp only [swOf, hP]; interval_cases l <;> simp only [Nat.reducePow, Nat.reduceAdd, zero_add] <;> omega
      have hlo : k < m → Tk + 1 ≤ nacc s m ∧ nacc s m ≤ Tk + (m - k) := fun h =>
        ⟨nacc_lt_of_acc s hacc h, nacc_le' s h.le⟩
      have hhi : m ≤ k → nacc s m ≤ Tk ∧ Tk ≤ nacc s m + (k - m) := fun h =>
        ⟨nacc_mono' s h, nacc_le' s h⟩
      have key := step_arith8 l hl7 k Tk (nacc s m) hk hacc.1 (nacc_le49 s m) hlo hhi
      have hc : ctl8 s l (swOf l P') = (decide ((207 + nacc s m) % 256 / 2 ^ l % 2 = 1) ^^
          decide ((207 + nacc s m) % 256 % 2 ^ l ≤ (207 + Tk) % 2 ^ l)) := by
        simp only [ctl8, h1, h2, nOf8, Nat.testBit_eq_decide_div_mod_eq]
      have hpart : partner l P' = if P' / 2 ^ l % 2 = 0 then P' + 2 ^ l else P' - 2 ^ l := rfl
      show (if ctl8 s l (swOf l P') = true then net8 s l (partner l P') else net8 s l P') = s k
      rw [← apply_ite (net8 s l), hc, hpart, key, ih]

theorem accList8_eq : accList8 s = ((List.range 256).filter (accB s)).map s := rfl

theorem getElem_filter8 {k : ℕ} (hk : k < 256) (ha : accB s k = true) :
    ∃ h, ((List.range 256).filter (accB s))[nacc s k]'h = k := by
  have e : List.range 256 = List.range k ++ (k :: (List.range (255 - k)).map (k + 1 + ·)) := by
    have : 256 = k + (1 + (255 - k)) := by omega
    rw [this, List.range_add, List.range_add]
    simp [List.range_one, Nat.add_assoc, Function.comp_def]
  have hl := filter_length s k
  rw [e, List.filter_append, List.filter_cons, if_pos ha]
  refine ⟨by simp [hl], ?_⟩
  rw [List.getElem_append_right (by simp [hl])]
  simp [hl]

theorem net_final8 (h49 : nacc s 256 = 49) (t : ℕ) (ht : t < 49) : net8 s 8 (207 + t) = (accList8 s).getD t 0 := by
  set A := (List.range 256).filter (accB s) with hA
  have hlen : A.length = 49 := by rw [hA, filter_length, h49]
  have htA : t < A.length := by omega
  set k := A[t] with hk
  have hmem : k ∈ A := List.getElem_mem htA
  rw [hA, List.mem_filter, List.mem_range] at hmem
  obtain ⟨hk256, hacc⟩ := hmem
  obtain ⟨hidx, hget⟩ := getElem_filter8 s hk256 hacc
  have hnd : A.Nodup := (List.nodup_range).filter _
  have htk : t = nacc s k := by
    have := (List.Nodup.getElem_inj_iff hnd (i := t) (j := nacc s k) (hi := htA) (hj := hidx)).1 (by rw [← hk, hget])
    exact this
  have hacc' : nacc s k < 49 ∧ s k ≤ 207 + nacc s k := by simpa [accB] using hacc
  have := net_inv8 s 8 le_rfl k hk256 hacc'
  have e1 : k / 2 ^ 8 * 2 ^ 8 + (207 + nacc s k) % 2 ^ 8 = 207 + t := by
    rw [← htk]; norm_num; omega
  rw [e1] at this
  rw [this, accList8_eq, List.getD_eq_getElem _ _ (by simp [← hA, hlen, ht])]
  simp [← hA, ← hk]

end Aggregate.Circuit.Rounds.Circ.Ball8
