import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Blame.LoadLined
import MoulinHelped.Proof.Findings.RunCoin
import MoulinHelped.Proof.FlowStage
import MoulinHelped.Witness.Runs.Bridge
import MoulinHelped.Witness.Runs.Load3
import MoulinHelped.Witness.Runs.OwnAt
import MoulinHelped.Witness.Runs.PlanMore
import MoulinHelped.Witness.Runs.Shape
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def BatchBase (z : Play (trio 1)) (key : KeyInfo) : Prop :=
  key.committee = 0 ∧ Fits z univ 1 key ∧ Stored z 0 key ∧ ∀ y ∈ z.1.committed, y.2 = 0

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: l, a, b, h => by
    by_cases hk : a = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have hb : (a == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem passed_zero {G : Setup} {P : List (SessionId G × (Party G → OutputShares))} (h : ∀ y ∈ P, y.2 = 0) (I : SessionId G) :
    ((passedAfter P I).lookup I).getD 0 = 0 := by
  unfold passedAfter
  split
  · rename_i hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    rw [hv]; exact h _ (lookup_mem hv)
  · rename_i hs
    have hn : P.lookup I = none := Option.not_isSome_iff_eq_none.mp hs
    simp [List.lookup_append, hn]

theorem tb_f (key : KeyInfo) : (tb key).f = 1 := by simp [Task.f, trio]
theorem tb_side (key : KeyInfo) (j : Party (trio 1)) : (tb key).padSet j = (tb key).parties := by simp [Task.padSet, Task.receivers, tb_holders]; rfl
theorem keep_cut_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext i
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

theorem shape_done_inj {G : Setup} {O Q : Type} {R : Q → Type} {β : Type} {p q : PartySteps G O Q R β} {a b : β}
    (h : shape p = shape q) (hp : p = .done a) (hq : q = .done b) : a = b := by
  subst hp hq; simpa [shape] using h

theorem kappa_common {key : KeyInfo} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T δ r N κ) (i j : Party (trio 1)) : κ i = κ j := by
  have hs : shape (after (tb key) i (L (tb key) T δ r N)) = shape (after (tb key) j (L (tb key) T δ r N)) := by
    simp only [after, shape_after, same_member (tb key) i j (tb key).plan]
  exact shape_done_inj hs (hbe.done i) (hbe.done j)

theorem kappa_ended (planned : Planned) {key : KeyInfo} (hok : (tb key).Ok) {T : Table (trio 1)} {δ : Row → ℕ → Pair}
    {r : ℕ → Broadcast (trio 1)} {N : ℕ} {κ : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T δ r N κ) (j : Party (trio 1)) :
    ∃ out r₃, κ j = (tb key).plan.ended (tb key) out r₃ ∧ ∀ x k, Below (if · then (tb key).plan.kept else 0) (out.shared x k) :=
  done_ended (planned (trio 1) (trio_ok 1) (tb key) hok rfl) rfl ((member_done (t := tb key) rfl).1 (hbe.done j))

theorem keep_curve (planned : Planned) {key : KeyInfo} (hkey : key.committee = 0) {T : Table (trio 1)} {δ : Row → ℕ → Pair}
    {N : ℕ} {κ : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T δ batchReplies N κ)
    {P : List (SessionId (trio 1) × (Party (trio 1) → OutputShares))} {s : State (trio 1)} (hP0 : ∀ y ∈ P, y.2 = 0)
    (hsh : ∃ u : ℕ → Vals, ∀ j, (s.share (tb key) j).getD 0 = curve 1 u ((trio 1).point j)) :
    ∃ A : ℕ → Vals, ∀ j, keepB T δ batchReplies univ key 4 P (N - 1) κ s j .key -
      keepB T δ batchReplies univ key 4 P (N - 1) κ s j .keyMask = curve 1 A ((trio 1).point j) := by
  obtain ⟨u, hu⟩ := hsh
  have hok := tb_ok key hkey
  have hN : N - 1 + 1 = N := by have := hbe.long; omega
  obtain ⟨out, r₃, hκ, hout⟩ := kappa_ended planned hok hbe ⟨0, by decide⟩
  have hown : ∀ j, ownT T (runAt (tb key) T δ batchReplies (N - 1 + 1) j) = own' (tb key) T δ j :=
    fun j => own_ge_two (tb key) T δ batchReplies rfl (by have := hbe.long; omega) j
  obtain ⟨c, hc⟩ := Find.points_onCurve (trio_ok 1) hok rfl (agree_ownOf (tb key) T (dithOf (tb key) δ))
  have hpts : ∃ c : ℕ → Vals, ∀ j ∈ (tb key).parties \ (trio 1).corrupt,
      (tb key).plan.points (tb key) j (own' (tb key) T δ j) true = curve (tb key).f c ((trio 1).point j) :=
    ⟨c true, fun j _ => hc true j (by simp [Task.dealtTo, Task.receivers, Task.parties])⟩
  obtain ⟨cK, hcK⟩ := lined_entry hout r₃ hpts (fun j => padOver j (tb key).parties (own' (tb key) T δ j).streams .online)
    fun m => cut (2944, 1280) (u m)
  refine ⟨fun m => cK m .key - cK m .keyMask, fun j => ?_⟩
  have hj := hcK j (mem_sdiff.2 ⟨mem_univ _, notMem_empty j⟩)
  have e : keepB T δ batchReplies univ key 4 P (N - 1) κ s j = Function.update
      (((tb key).plan.ended (tb key) out r₃).out j (own' (tb key) T δ j) +
        Pi.single .pad (padOver j (tb key).parties (own' (tb key) T δ j).streams .online)) .key
        (curve (tb key).f (fun m => cut (2944, 1280) (u m)) ((trio 1).point j)) := by
    simp only [keepB, entryAt, hown, passed_zero hP0, Pi.zero_apply, add_zero, hu j, tb_f, tb_side, keep_cut_curve]
    rw [kappa_common hbe j ⟨0, by decide⟩, hκ]
  have hk := congrFun hj .key
  have hm := congrFun hj .keyMask
  rw [e]
  simp only [Function.update_of_ne (show Output.key ≠ Output.pad by intro h; cases h), Function.update_of_ne (show Output.keyMask ≠ Output.pad by intro h; cases h)] at hk hm
  rw [hk, hm, tb_f]
  simp only [curve, Finset.sum_apply, Pi.smul_apply, smul_sub, ← Finset.sum_sub_distrib]

theorem share_curve {key : KeyInfo} {w : World (trio 1)} {s : State (trio 1)} (h : BatchBase (w, (s, false)) key) :
    ∃ u : ℕ → Vals, ∀ j, (s.share (tb key) j).getD 0 = curve 1 u ((trio 1).point j) := by
  obtain ⟨-, ⟨c, hc⟩, hst, -⟩ := h
  refine ⟨c, fun j => ?_⟩
  obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty j⟩)
  have hsome : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome := List.find?_isSome.2 ⟨_, hv, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  simp only [decide_eq_true_eq] at hyp
  obtain ⟨hy1, hy2⟩ := hyp
  have hval := hc j (mem_univ _) y.2.2 (by rw [← hy1, ← hy2]; exact hym)
  simp only [State.share, Task.parties, mem_univ, if_true, hy, Option.map_some, Option.getD_some]
  exact hval
end MoulinHelped.Witness
