import Refine.SeedEngineFirm.Statement.Sketch
import Refine.SeedEngineFirm.Proof.Spot
/-! # Sets of signers that rise -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.firm.spot (Spot Signed)
namespace Signers

/-- The set of some holders. -/
def gather (l : List ℕ) : ℕ := l.foldl (fun U j => U ||| 2 ^ j) 0
theorem gather_append (l : List ℕ) (j : ℕ) : gather (l ++ [j]) = gather l ||| 2 ^ j := by simp [gather]
theorem signerSet_eq (l : List Entry) : signerSet l = gather (l.map (·.by')) := by simp [signerSet, gather, List.foldl_map]
theorem bit_gather (l : List ℕ) (j : ℕ) : (gather l).testBit j ↔ j ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [gather]
  | append_singleton l a ih => rw [gather_append, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]; simp [eq_comm]
theorem gather_lt (l : List ℕ) (b : ℕ) : gather l < 2 ^ b ↔ ∀ j ∈ l, j < b := by
  refine ⟨fun h j hj => by_contra fun c => ?_,
    fun h => Nat.lt_pow_two_of_testBit _ fun i hi => by_contra fun c => absurd (h i ((bit_gather l i).1 (by simpa using c))) (by omega)⟩
  have := (bit_gather l j).2 hj
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
  cases this
theorem in_listed {U j : ℕ} : j ∈ listed U ↔ j < 32 ∧ U.testBit j := by simp [listed]
theorem listed_gather {l : List ℕ} (h : l.Pairwise (· < ·)) (h32 : ∀ j ∈ l, j < 32) : listed (gather l) = l :=
  List.Pairwise.eq_of_mem_iff (listed_sorted _) h fun j => by rw [in_listed, bit_gather]; exact ⟨(·.2), fun k => ⟨h32 j k, k⟩⟩
theorem sum_eq {l : List ℕ} (h : l.Pairwise (· < ·)) : (l.map (2 ^ ·)).sum = gather l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.pairwise_append] at h
    rw [List.map_append, List.sum_append, ih h.1, gather_append, Nat.lor_comm]
    simpa [Nat.add_comm] using Nat.two_pow_add_eq_or_of_lt ((gather_lt l a).2 fun j hj => h.2.2 j hj a (by simp)) 1
theorem rising_snoc (t : keys.Terms) (l : List Entry) (e : Entry) : Rising t (l ++ [e]) ↔ Rising t l ∧ e.by' < t.n.val ∧ signerSet l < 2 ^ e.by' := by
  rw [signerSet_eq, gather_lt]
  simp only [Rising, List.map_append, List.pairwise_append, List.map_singleton, List.pairwise_singleton, List.mem_singleton, forall_eq, List.mem_append,
    or_imp, forall_and, true_and]
  tauto
theorem Rising.take {t l} (h : Rising t l) (k : ℕ) : Rising t (l.take k) :=
  ⟨h.1.sublist ((List.take_sublist ..).map _), fun e he => h.2 e (List.mem_of_mem_take he)⟩
/-- What a set of rising signers gives to the calls on points. -/
theorem Rising.set {t : keys.Terms} {l} (ht : Valid t) (h : Rising t l) : signerSet l < 2 ^ t.n.val ∧ listed (signerSet l) = l.map (·.by') ∧
    (members (signerSet l)).card = l.length ∧ l.length ≤ t.n.val := by
  have n := ht.2.2.1
  have lt : ∀ j ∈ l.map (·.by'), j < t.n.val := by simpa using h.2
  have e := listed_gather h.1 fun j hj => by have := lt j hj; omega
  rw [signerSet_eq]
  have c : (members (gather (l.map (·.by')))).card = l.length := by rw [← listed_length, e, List.length_map]
  exact ⟨(gather_lt ..).2 lt, e, c, c ▸ (Finset.card_le_card (members_subset ((gather_lt ..).2 lt))).trans (by simp)⟩
theorem card_le {n U : ℕ} (h : U < 2 ^ n) : (members U).card ≤ n := (Finset.card_le_card (members_subset h)).trans (by simp)
theorem take_snoc {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
/-- The entries of a list that a reader gives have these lengths. -/
theorem entries_length {len x l} (h : entriesOf len x = some l) : ∀ e ∈ l, e.values.length = len ∧ e.sig.length = 4627 := by
  simp only [entriesOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨c, hc⟩, rfl⟩ := h
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [hc, Nat.mul_div_cancel_left _ (by omega), List.mem_range] at hi
  have := Nat.mul_le_mul_left (1 + len + 4627) (show i + 1 ≤ c from hi)
  simp only [List.length_take, List.length_drop, hc, Nat.mul_add] at this ⊢
  omega
/-- One entry from bytes of its length. -/
theorem entries_one (len : ℕ) (x : Bytes) (a : ℕ) (h : a + (1 + len + 4627) ≤ x.length) : entriesOf len ((x.drop a).take (1 + len + 4627)) =
    some [⟨(x.getD a 0).val, (x.drop (a + 1)).take len, (x.drop (a + 1 + len)).take 4627⟩] := by
  unfold entriesOf
  dsimp only
  generalize (4627 : ℕ) = w at h ⊢
  have l : ((x.drop a).take (1 + len + w)).length = 1 + len + w := by simp; omega
  have g : ((x.drop a).take (1 + len + w)).getD 0 0 = x.getD a 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_zero]
  simp only [l, dvd_refl, if_true, Nat.div_self (show 0 < 1 + len + w by omega), List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
    Nat.zero_add, List.drop_take, List.drop_drop, List.take_take, g, show min len (1 + len + w - 1) = len by omega,
    show min w (1 + len + w - (1 + len)) = w by omega, Nat.add_assoc a]

end Signers
end Refine.SeedEngineFirm.Proof
