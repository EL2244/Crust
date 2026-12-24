import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Check.Sized
import MoulinMajority.Proof.LinkKeepField
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Short
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : MoulinMajority.Task G}

theorem per_le (n m : ℕ) : ceilDiv n m ≤ n := by
  unfold ceilDiv
  rcases m with _ | m
  · simp
  · rcases n with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by simp; nlinarith)
theorem olds_le (hG : G.Ok) (ht : t.Ok) : t.partyList.length ≤ 128 :=
  (length_sort _).trans_le ((card_le_card ht.1).trans (Linking.Keep.card_on hG _))
theorem news_le (hG : G.Ok) : t.receiverList.length ≤ 128 := by
  rw [Task.receiverList, length_sort]
  cases t <;> first | exact Linking.Keep.card_on hG _ | simp [Task.receivers]
theorem dealers_le (hG : G.Ok) (ht : t.Ok) : t.dealers.length ≤ 128 := by
  have := olds_le hG ht
  cases t <;> first | exact this | exact (List.length_take_le' _ _).trans this
theorem parties_le (hG : G.Ok) (ht : t.Ok) (b : Bool) : (t.holders b).length ≤ 128 := by
  have := olds_le hG ht; have := news_le (t := t) hG; have := dealers_le hG ht
  unfold Task.holders; split_ifs <;> assumption
theorem partners_le (hG : G.Ok) (ht : t.Ok) (i : Party G) : (t.partners i).length ≤ 256 := by
  have := olds_le hG ht; have := news_le (t := t) hG; have := dealers_le hG ht
  refine List.length_erase_le.trans ?_
  split_ifs
  · rw [List.length_append]; omega
  · omega
theorem k_sum_le (P : Plan) : P.k1 + P.k2 ≤ 2048 + (P.products + 2048 - 1) / 2048 := by
  obtain ⟨j, -, e, hl⟩ := P.k1_least
  have h11 : 2 ^ j + ceilDiv P.products (2 ^ j) ≤ 2048 + (P.products + 2048 - 1) / 2048 := hl 11 (by omega)
  rw [Plan.k2, e]
  omega
def cap : MoulinMajority.Field G → ℕ | .deal false => 1550000000 | _ => 220000000
def Lean (t : MoulinMajority.Task G) : MoulinMajority.Field G → Prop
  | .sum _ x | .toCoordinator _ x | .list x => x.size ≤ 2 ^ 27 | .echo _ _ s x more => (x ++ more).size ≤ 2 ^ 27 ∧ s.length ≤ 256
  | .batched _ x => Form.size [x] ≤ 2 ^ 27 | .ciphertexts _ s => s.length ≤ 256
  | .deal b => (dealForm t b).size ≤ if b then 1700000 else 12100000 | .packed _ => t.slots ≠ 0 | _ => True
def Signed : MoulinMajority.Field G → Prop | .echo .. | .batched .. | .toCoordinator .. => True | _ => False
theorem deal_lean (ht : t.Ok) (b : Bool) : Lean t (.deal b) := by
  have p1 := per_le (t.plan.count t b).1 t.width
  have p2 := per_le (t.plan.count t b).2 t.width
  have ks := t.plan.sum_le (by cases t <;> simp [Task.plan, Task.Ok] at ht ⊢; omega)
  have : (t.plan.count t b).1 ≤ (if b then 200000 else 2190000) ∧ (t.plan.count t b).2 ≤ if b then 181000 else 64 := by
    revert ks; cases t <;> cases b <;> simp_all [Task.plan, Task.Ok, Plan.count] <;> omega
  cases b <;> simp [Lean, dealForm, Form.size, MoulinMajority.width] at this ⊢ <;> omega
theorem rounds_cap (t : MoulinMajority.Task G) : ∀ F ∈ t.rounds, (F.map cap).sum ≤ 2300000000 := by
  cases t with
  | batch S key K =>
    rcases K with ⟨K, _ | k, w⟩ <;> simp only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.forall_mem_cons, cap, List.sum_cons, List.sum_nil] <;> norm_num
  | _ => simp only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.forall_mem_cons, cap, List.sum_cons, List.sum_nil] <;> norm_num
theorem rounds_lean (hG : G.Ok) (ht : t.Ok) : ∀ F ∈ t.rounds, F.length ≤ 4 ∧ ∀ f ∈ F, Lean t f := by
  have o := olds_le hG ht; have n := news_le (t := t) hG
  have ks := t.plan.sum_le (by cases t <;> simp [Task.plan, Task.Ok] at ht ⊢; omega)
  have d0 := deal_lean ht false; have d1 := deal_lean ht true
  have g1 : t.groups 2816 ≤ 2816 := per_le _ _
  have g2 : t.groups 1536 ≤ 1536 := per_le _ _
  have hW : (holders t true).length ≤ 128 := by
    have hk : t.signers ⊆ t.parties := by
      intro x hx
      cases t with
      | batch S key K =>
        rcases K with ⟨K, _ | k, w⟩
        · exact hx
        · simp only [Task.signers, List.mem_toFinset] at hx
          exact (Finset.mem_sort _).1 (List.mem_of_mem_take hx)
      | _ => exact hx
    simp only [holders, if_true, Finset.length_sort]
    have := olds_le hG ht
    rw [Task.partyList, Finset.length_sort] at this
    exact (Finset.card_le_card hk).trans this
  cases t with
  | batch S key K =>
    rcases K with ⟨K, _ | k, w⟩
    · simp -implicitDefEqProofs only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.forall_mem_cons, d0, d1] <;> simp -implicitDefEqProofs [Lean, Form.size, MoulinMajority.width, Task.Ok] at ht ⊢ <;> omega
    ·
      have hK : K ≤ 32 := by simp -implicitDefEqProofs only [Task.Ok] at ht; omega
      have hc : polysPerUnit (Task.batch S key ⟨K, k + 1, w⟩) ≤ 256 := per_le _ _
      have hT : attemptGroups (Task.batch S key ⟨K, k + 1, w⟩) ≤ K := per_le _ _
      have hB : polysPerVector (Task.batch S key ⟨K, k + 1, w⟩) ≤ 11 * 256 * 32 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 11 hc) hK
      have hpr : (plan (Task.batch S key ⟨K, k + 1, w⟩)).products ≤ 8000000 := by
        show max (82 * polysPerVector _ + 3457 * attemptGroups _ + polysPerUnit _ + 1) (2816 * (Task.batch S key ⟨K, k + 1, w⟩).attempts) ≤ 8000000
        refine max_le (by omega) ?_
        show 2816 * K ≤ 8000000
        omega
      have hks := k_sum_le (plan (Task.batch S key ⟨K, k + 1, w⟩))
      have hC : (Task.batch S key ⟨K, k + 1, w⟩).candidates ≤ 40 := by
        have : max 4 (K / 4) ≤ 8 := max_le (by omega) (by omega)
        show K + (if k + 1 = 0 then K else max 4 (K / 4)) ≤ 40
        rw [if_neg (Nat.succ_ne_zero k)]
        omega
      have hk2 : (plan (Task.batch S key ⟨K, k + 1, w⟩)).k1 + (plan (Task.batch S key ⟨K, k + 1, w⟩)).k2 ≤ 6000 := by
        omega
      simp -implicitDefEqProofs only [Task.rounds, List.forall_mem_cons] <;>
        simp -implicitDefEqProofs [Lean, Form.size, MoulinMajority.width, Task.Ok] at ht hW ⊢ <;> omega
  | _ => simp -implicitDefEqProofs only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.forall_mem_cons, d0, d1] <;> simp -implicitDefEqProofs [Lean, Form.size, MoulinMajority.width, Task.Ok] at ht ⊢ <;> omega
theorem online_lean (hG : G.Ok) (ht : t.Ok) {n live taken : ℕ} (a : n ≤ 32) (b : live ≤ 32) (c : taken ≤ 32) :
    ∀ F ∈ onlineRounds t n live taken, ∃ f, F = [f] ∧ Lean t f ∧ Signed f := by
  have o := olds_le hG ht
  have g : t.groups (1536 * n) ≤ 1536 * n := per_le _ _
  simp [onlineRounds, Lean, Signed, Form.size, MoulinMajority.width]; omega
theorem fields_lean (hG : G.Ok) {l : Link G} (ht : l.task.Ok) (a : l.attempts ≤ 32) (b : l.live ≤ 32) (c : l.taken ≤ 32 ∨ l.n ≤ l.start ∨ l.attempts = 0) :
    l.fields.length ≤ 4 ∧ (l.fields.map cap).sum ≤ 2300000000 ∧ ∀ f ∈ l.fields, Lean l.task f ∧ (l.attempts ≠ 0 → Signed f) := by
  let P (F : List (MoulinMajority.Field G)) := F.length ≤ 4 ∧ (F.map cap).sum ≤ 2300000000 ∧ ∀ f ∈ F, Lean l.task f ∧ (l.attempts ≠ 0 → Signed f)
  have none : P [] := ⟨Nat.zero_le _, Nat.zero_le _, nofun⟩
  have wave {taken} (c : taken ≤ 32) (i) : P ((onlineRounds l.task l.attempts l.live taken).getD i []) :=
    Linking.Keep.mem_getD (P := P) (fun F m => by
      obtain ⟨f, rfl, u, v⟩ := online_lean hG ht a b c F m
      refine ⟨by simp, ?_, fun g m => List.mem_singleton.1 m ▸ ⟨u, fun _ => v⟩⟩
      rw [List.map_singleton, List.sum_singleton]; unfold cap; split <;> omega) none
  show P _
  unfold Link.fields
  split_ifs with z
  · exact Linking.Keep.mem_getD (P := P) (fun F m => ⟨(rounds_lean hG ht F m).1, rounds_cap _ F m,
      fun f u => ⟨(rounds_lean hG ht F m).2 f u, fun e => absurd z e⟩⟩) none
  · rcases c with c | c | c
    · exact wave c _
    · rw [Nat.sub_eq_zero_of_le c]; exact wave (Nat.zero_le _) 0
    · exact absurd c z
end Refine.MoulinMajorityFull.Short
