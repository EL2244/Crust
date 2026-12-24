import Rime.Counted.Proof.Library.BytesPack
import Rime.Counted.Proof.Steering.BestEq
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {α β : Type} {a b k m m' n N : ℕ}

theorem stack_succ (s : ℕ) (f : Fin (n + 1) → ℕ) : stack s f = f 0 + 2 ^ s * stack s fun i => f i.succ := by
  simp only [stack, Fin.sum_univ_succ, mul_sum, Fin.val_succ, Fin.val_zero, mul_zero, pow_zero, mul_one]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)
def lane (s x i : ℕ) : ℕ := x / 2 ^ (s * i) % 2 ^ s
theorem lane_stack {s : ℕ} : ∀ {n : ℕ} (f : Fin n → ℕ), (∀ i, f i < 2 ^ s) → ∀ i : Fin n, lane s (stack s f) i = f i
  | n + 1, f, h, i => by
    rw [stack_succ, lane]
    induction i using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [Fin.val_succ, mul_add, mul_one, pow_add, mul_comm (2 ^ (s * i.val)), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (h 0), zero_add]
      exact lane_stack (fun i => f i.succ) (fun i => h _) i
theorem sum_stack (s : ℕ) (f : α → Fin n → ℕ) : ∀ l : List α, (l.map fun a => stack s (f a)).sum = stack s fun i => (l.map (f · i)).sum
  | [] => by simp [stack]
  | a :: l => by rw [List.map_cons, List.sum_cons, sum_stack s f l]; simp only [List.map_cons, List.sum_cons, stack, add_mul, sum_add_distrib]

def starts (x : Challenge) : List ℕ := (List.finRange 256).filterMap fun e => if x e = 0 then none else some (if x e < 0 then 256 - e else 512 - e)
theorem sum_filterMap {S : Type} [AddCommMonoid S] (g : α → Option β) (f : β → S) :
    ∀ l : List α, ((l.filterMap g).map f).sum = (l.map fun a => (g a).elim 0 f).sum
  | [] => rfl
  | a :: l => by cases e : g a <;> simp [List.filterMap_cons, e, sum_filterMap g f l]
theorem starts_length (x : Challenge) : (starts x).length = #{k | x k ≠ 0} := by
  rw [show (starts x).length = ((starts x).map fun _ => 1).sum by simp, starts, sum_filterMap, ← Fin.sum_univ_def, card_filter]
  exact sum_congr rfl fun e _ => by by_cases g : x e = 0 <;> simp [g]
theorem starts_le (x : Challenge) : ∀ a ∈ starts x, a ≤ 512 := fun a h => by
  obtain ⟨e, -, h⟩ := List.mem_filterMap.1 h
  split_ifs at h <;> cases h <;> omega
def termSum (X : ℕ → ℕ) (L : List ℕ) (k : Fin 256) : ℕ := (L.map fun a => X (a + k)).sum
theorem termSum_le {X : ℕ → ℕ} {M : ℕ} (h : ∀ j, X j ≤ M) (L k) : termSum X L k ≤ L.length * M := by
  simpa [termSum] using List.sum_le_card_nsmul (L.map fun a => X (a + k)) M (by simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; exact h _)
theorem termSum_cast {S : Type} [CommRing S] {M : ℕ} {P : Fin 256 → ℕ} {B : S} {u : Fin 256 → S} (h : ∀ k, P k ≤ M ∧ (P k : S) = B + u k)
    (hM : (M : S) = 2 * B) {x : Challenge} (hx : ∀ e, |x e| ≤ 1) (k : Fin 256) :
    (termSum (ext M P) (starts x) k : S) = (starts x).length * B + ∑ e, (if e ≤ k then (x (k - e) : S) else -x (k - e)) * u e := by
  have len : ((starts x).length : S) * B = ((starts x).map fun _ => B).sum := by simp
  rw [termSum, Nat.cast_list_sum, List.map_map, len, starts, sum_filterMap, sum_filterMap, ← Fin.sum_univ_def, ← Fin.sum_univ_def,
    ← Equiv.sum_comp (Equiv.subLeft k) (g := fun e => (if e ≤ k then (x (k - e) : S) else -x (k - e)) * u e), ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have := e.isLt; have := k.isLt
  have e1 : k - e ≤ k ↔ ¬ k.val < e := by rw [Fin.le_def, Fin.val_sub]; omega
  have e2 : Fin.ofNat 256 e.val = e ∧ Fin.ofNat 256 (e.val + 256) = e := ⟨Fin.ext (by simp), Fin.ext (by simp)⟩
  simp only [Equiv.subLeft_apply, sub_sub_cancel, e1]
  obtain g | g | g : x e = 0 ∨ x e = 1 ∨ x e = -1 := by have := abs_le.1 (hx e); omega
  · simp [g]
  · have := ext_cast h hM (e := e) (by omega) k
    by_cases l : k.val < e <;> simp_all [Nat.mod_eq_of_lt, show ¬ 256 ≤ e.val by omega]
  · have := ext_cast h hM (e := e + 256) (by omega) k
    rw [show 512 - (e.val + 256) = 256 - e by omega] at this
    by_cases l : k.val < e <;> simp_all [Nat.mod_eq_of_lt]
def lanes (s M : ℕ) (G : Fin n → Fin 256 → ℕ) (j : ℕ) : ℕ := stack s fun i => ext M (G i) j
theorem lane_sum {s M : ℕ} {G : Fin n → Fin 256 → ℕ} (h : ∀ i k, G i k ≤ M) {L : List ℕ} (l : L.length * M < 2 ^ s) (i : Fin n) (k) :
    lane s (termSum (lanes s M G) L k) i = termSum (ext M (G i)) L k := by
  rw [termSum]; unfold lanes; rw [sum_stack s fun a i => ext M (G i) (a + k)]
  exact lane_stack _ (fun i => (termSum_le (ext_le (h i)) L k).trans_lt l) i
def packed (s : ℕ) (G : Fin n → Fin 256 → ℕ) (k : Fin 256) : ℕ := stack s fun i => G i k
theorem packed_le {s M : ℕ} {G : Fin n → Fin 256 → ℕ} (h : ∀ i k, G i k ≤ M) (k) : packed s G k ≤ stack s fun _ : Fin n => M := by
  unfold packed stack; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i k)
theorem lanes_eq {s M : ℕ} {G : Fin n → Fin 256 → ℕ} (h : ∀ i k, G i k ≤ M) :
    lanes s M G = ext (stack s fun _ : Fin n => M) (packed s G) := funext fun j => by
  unfold lanes ext packed; split_ifs
  · refine Nat.eq_sub_of_add_eq ?_
    simp only [stack, ← sum_add_distrib, ← add_mul, Nat.sub_add_cancel (h _ _)]
  · rfl
end Rime.Counted.Steering.In
