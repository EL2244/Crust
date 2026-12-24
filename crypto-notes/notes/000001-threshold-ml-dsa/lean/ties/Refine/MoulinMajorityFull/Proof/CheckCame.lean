import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.CheckFields
import Refine.MoulinMajorityFull.Proof.CheckLanded
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
variable {G : Setup} (t : MoulinMajority.Task G) (n : ℕ)

structure Checks : Prop where
  (ok : G.Ok) (task : t.Ok) (new : t.receivers = ∅) (small : Small t) (low : 3 ≤ n) (high : n ≤ 17)
  (fields : ∀ c < 6, t.rounds.getD (n - 1 + c) [] = (checkRounds t).getD c []) (zero : t.slots = 0)
def Came (f : MoulinMajority.Field G) (d : link.received.Received) (r : Broadcast G) (l : Party G → Vals) : Prop := ∃ m kept common private' own b k x k' w a e,
  LandedIs d t m kept [f] common private' ∧ Link.task k = t ∧ k.fields = [f] ∧ cutAt b k common own = some x ∧ Link.task k' = t ∧
    r = k'.common x w a e ∧ l = r.list
variable {t n}
theorem Came.lists {f d r l} (h : Came t f d r l) (ho : Ours t f) : Lists d t f l := by
  obtain ⟨m, kept, common, private', own, b, k, x, k', w, a, e, hL, rfl, hf, hx, ht, rfl, rfl⟩ := h
  refine ⟨m, kept, common, private', hL, by simpa [CommonFits, formsOf] using (cut_one hf hx).2, fun j hj => ?_⟩
  refine list_one hf hx ?_ ?_ ?_ ht w a e j hj <;> rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩ <;>
    first | exact dealers_nodup _ | exact olds_nodup _ | rfl | simp
theorem Came.summed {m d r l} (h : Came t (.sum t.dealers [(false, m)]) d r l) : Summed d m r := by
  obtain ⟨_, kept, common, private', own, b, k, x, k', w, a, e, hL, rfl, hf, hx, ht, rfl, rfl⟩ := h
  exact summed_of hL (by simpa [CommonFits, formsOf] using (cut_one hf hx).2) (sum_one hf hx k' w a e)
theorem Checks.thin (hC : Checks t n) {c f k kept x} (hc : c < 6) (hf : (checkRounds t).getD c [] = [f]) (hx : FieldIs t k kept x f) :
    x.entry.val.length ≤ 4 ∧ x.other_entry.val.length ≤ 4 ∧ (∀ j, (f.entry t j).size ≤ 400) ∧
      ∀ s φ, f = .sum s φ → φ.size ≤ 281600 := by
  have two := (fits_plan hC.task hC.new).two; have four := (fits_plan hC.task hC.new).four
  interval_cases c <;> obtain rfl := (List.cons.inj hf).1 <;> obtain ⟨-, -, hx⟩ := hx
  iterate 5
    refine ⟨hx.2.1.length_eq.trans_le (by simp), hx.2.2 ▸ hx.2.1.length_eq.trans_le (by simp),
      fun j => by simp [Field.entry, Form.size, width], fun s φ e => ?_⟩
    cases e <;> simp [Form.size, width] <;> omega
  exact ⟨hx.2.2.1.length_eq.le, hx.2.2.2.1.length_eq.trans_le (by decide),
    fun j => by rw [Field.entry, if_pos hC.zero]; split <;> simp [Form.size, width], nofun⟩
theorem checks_of (ok : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hs : Small t) (hk : t.slots = 0) : Checks t (if t.attempts = 0 then 17 else 11) := by
  refine ⟨ok, ht, hn, hs, by split_ifs <;> omega, by split_ifs <;> omega, fun c hc => ?_, hk⟩
  cases t with
  | keygen ρ => interval_cases c <;> rfl
  | batch S k K =>
    obtain ⟨K, a, w⟩ := K
    obtain rfl : a = 0 := hk
    have : 4 ≤ K := ht.2.2.2.1
    rw [if_neg (show ¬ (Task.batch S k ⟨K, 0, w⟩).attempts = 0 from (by omega : ¬ K = 0))]; interval_cases c <;> rfl
  | reshare S k ρ => exact absurd rfl ((new_eq_empty ht).1 hn S k ρ)
end Refine.MoulinMajorityFull.Check
