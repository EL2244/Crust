import Graupel.Keygen.Joins.Proof.Sides.Plan
import Graupel.Proof.Resharing.KeySends
open Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the calls of the stores at each level -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Reshare.Keys
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
theorem vault_sends {l : ℕ} (d : Option (Seat L)) (ek x v) :
    Law.Calls (onBelow (KemCall.encTo d)) (vault F C l false (asking ek) x v) (sendTo C d x).toNat := by
  have one (k o y) : Law.Calls (onBelow (KemCall.encTo d)) (ev F (asking ek).use k o y) 0 := by
    cases k; exacts [calls_pure _, calls_call _ le_rfl]
  obtain ⟨s, x⟩ := x
  cases x
  case send r me fresh k tid dest =>
    rw [vault_send]
    refine Law.calls_map.2 ?_
    by_cases h : 3 ≤ l ∧ s ∉ C ∧ dest ∉ C
    · rw [if_pos h]
      refine calls_call _ ?_
      simp only [onBelow, Sum.elim_inl, KemCall.encTo, sendTo, h.2.1, h.2.2, not_false_eq_true, and_true]
      cases Option.all (fun x => decide (x = dest)) d <;> simp
    · rw [if_neg h]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _))
  case link r me k tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact calls_pure _
    refine Law.calls_map.2 ?_
    rw [linkKey]
    refine calls_ite (calls_pure _) (calls_le (n := 0) (m := 0) (calls_ite (calls_pure _) (Law.calls_map.2
      (calls_call _ (by simp [onBelow, KemCall.encTo])))) (fun _ => ?_) (Nat.zero_le _))
    rw [halves]
    exact calls_add (n := 0) (m := 0) (one ..) fun _ => calls_add (n := 0) (m := 0) (one ..) fun _ => calls_pure _
  case test => rw [vault_test]; exact calls_ite (calls_pure _) (Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
  case keep =>
    rw [vault_keep]
    refine Law.calls_map.2 (Law.calls_mono (calls_each (n := 0) fun j => calls_ite (calls_ite (calls_pure _)
      (Law.calls_map.2 (one ..))) ?_) (Nat.zero_le _))
    split; exacts [calls_pure _, Law.calls_map.2 (one ..)]
  all_goals first
    | (rw [vault_sign]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_draw]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_point]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_tag]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
/-- Each answer to a capsule empties the slot that the capsule filled. -/
theorem vault_decs {l : ℕ} (ek) (x) (v : Vault L kem.CT) (fin : (filled C v).Finite) :
    Law.Spends (onBelow KemCall.isDec) (vault F C l false (asking ek) x v) ((filled C v).ncard + (sendFrom C x).toNat)
      fun r m => (filled C r.2).Finite ∧ (filled C r.2).ncard ≤ m := by
  have zero {γ : Type} {p : Prog (KemCall L kem.CT ⊕ PrfAsk L kem.CT) (Two (KemCall.Ans (L := L) (CT := kem.CT)) PrfAsk.Ans) γ} (h : Law.Calls (onBelow KemCall.isDec) p 0) {f : γ → (x.2.Ans × Vault L kem.CT)}
      (same : ∀ y, filled C (f y).2 = filled C v) : Law.Spends (onBelow KemCall.isDec) (f <$> p)
        ((filled C v).ncard + (sendFrom C x).toNat) fun r m => (filled C r.2).Finite ∧ (filled C r.2).ncard ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls h (Nat.zero_le _) fun y m hm => ⟨same y ▸ fin, by rw [same]; omega⟩)
  have one (k o y) : Law.Calls (onBelow KemCall.isDec) (ev F (asking ek).use k o y) 0 := by
    cases k; exacts [calls_pure _, calls_call _ le_rfl]
  obtain ⟨s, x⟩ := x
  cases x
  case send r me fresh k tid dest =>
    rw [vault_send]
    refine Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_ite (calls_call _ le_rfl)
      (Law.calls_map.2 (one ..))) (Nat.zero_le _) fun y m hm => ?_)
    have sub := filled_afterSend C v s r k (y.1, if 4 ≤ l ∧ s ∉ C ∧ dest ∉ C then .inr (.capsule y.1) else .inl y.2, dest)
      (.capsule me fresh k tid)
    refine ⟨(fin.insert _).subset sub, le_trans ?_ hm⟩
    by_cases hs : s ∈ C
    · have : filled C (afterSend C v s r k _ (.capsule me fresh k tid)) ⊆ filled C v := fun z m =>
        (sub m).elim (fun e => (m.1 (e ▸ hs)).elim) id
      exact (Set.ncard_le_ncard this fin).trans (Nat.le_add_right ..)
    · refine ((Set.ncard_le_ncard sub (fin.insert _)).trans (Set.ncard_insert_le ..)).trans ?_
      simp [sendFrom, hs]
  case link r me k tid got =>
    rw [vault_link]
    cases e : ((v.ring s).sent r k).filter fun _ => s ∉ C with
    | none => exact ⟨fin, by simp [sendFrom]⟩
    | some y =>
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      have mem : (s, r, k) ∈ filled C v := ⟨by simpa using e2, by simp [e1]⟩
      have pos : 0 < (filled C v).ncard := (Set.ncard_pos fin).2 ⟨_, mem⟩
      refine Law.spends_map.2 ?_
      have after (key m) (hm : (filled C v).ncard - 1 ≤ m) : (filled C (afterLink v s r me k tid y.2.2 key)).Finite ∧
          (filled C (afterLink v s r me k tid y.2.2 key)).ncard ≤ m := by
        have gone := filled_afterLink C v s r me k tid y.2.2 key
        exact ⟨gone ▸ fin.sdiff, by rw [gone, Set.ncard_sdiff_singleton_of_mem mem]; exact hm⟩
      refine Law.spends_of_calls (k := 1) ?_ (by omega) fun key m hm => after key m (by omega)
      rw [linkKey]
      refine calls_ite (calls_pure _) (calls_le (n := 1) (m := 0) (calls_ite (calls_pure _) (Law.calls_map.2 (calls_one _))) (fun _ => ?_) le_rfl)
      unfold halves; exact calls_add (n := 0) (m := 0) (one ..) fun _ => calls_add (n := 0) (m := 0) (one ..) fun _ => calls_pure _
  case keep r rid handle share N =>
    rw [vault_keep]
    exact zero (calls_each (n := 0) fun j => by
      unfold keepKey; split_ifs
      · exact calls_pure _
      · exact Law.calls_map.2 (one ..)
      · split; exacts [calls_pure _, Law.calls_map.2 (one ..)]) fun y => Set.ext fun z => by
      simp only [filled, afterKeep, Set.mem_ofPred_eq]
      by_cases e : z.1 = s
      · rw [e, update_self]
      · rw [update_of_ne e]
  case test ref t u =>
    rw [vault_test]
    split_ifs
    all_goals first | exact ⟨fin, by simp [sendFrom]⟩ | exact zero (one ..) fun _ => rfl
  case sign => rw [vault_sign]; exact zero (one ..) fun _ => rfl
  case draw => rw [vault_draw]; exact zero (one ..) fun _ => rfl
  case point => rw [vault_point]; exact zero (one ..) fun _ => rfl
  case tag => rw [vault_tag]; exact zero (one ..) fun _ => filled_ring C rfl
end Graupel.Reshare.Joins.Sides
