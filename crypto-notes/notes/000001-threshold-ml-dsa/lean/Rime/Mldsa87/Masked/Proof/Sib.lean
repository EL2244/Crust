import Common.Tools.ChallengeCountAll
import Rime.Mldsa87.Model.Verifier
open Common Common.Challenge
open Finset
namespace Rime.Mldsa87.MaskedForm.Sib
open Shared.Games
attribute [local irreducible] ball part
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 8000

def loop : List Byte → List (Fin 256) → List Bool → (Fin 256 → ℤ) → Option (Fin 256 → ℤ)
  | _, [], _, c => some c
  | [], _ :: _, _, _ => none
  | j :: r, i :: is, bs, c => if j ≤ i then loop r is bs.tail (swapIn i j (bs.headD false) c) else loop r (i :: is) bs c
theorem loop_done (s : List Byte) (bs c) : loop s [] bs c = some c := by cases s <;> rfl
theorem sum_loop (G : Option (Fin 256 → ℤ) → ℕ) (L : ℕ) : ∀ (is : List (Fin 256)) (bs : List Bool) (c : Fin 256 → ℤ),
    ∑ f : Fin L → Byte, G (loop (List.ofFn f) is bs c) =
      okCount L (is.map Fin.val) * sumPos' (fun c => G (some c)) is bs c + failCount L (is.map Fin.val) * G none := by
  induction L with
  | zero =>
    intro is bs c
    cases is with
    | nil => simp [loop, okCount, failCount, sumPos']
    | cons i is => simp [loop, okCount, failCount]
  | succ L ih =>
    intro is bs c
    cases is with
    | nil => simp [loop_done, okCount, failCount, sumPos']
    | cons i is =>
      rw [sum_ofFn_succ L fun s => G (loop s (i :: is) bs c)]
      have hsplit : ∀ b : Byte, ∑ g : Fin L → Byte, G (loop (b :: List.ofFn g) (i :: is) bs c) =
          if b ≤ i then okCount L (is.map Fin.val) *
              sumPos' (fun c => G (some c)) is bs.tail (swapIn i b (bs.headD false) c) + failCount L (is.map Fin.val) * G none
          else okCount L ((i :: is).map Fin.val) * sumPos' (fun c => G (some c)) (i :: is) bs c +
            failCount L ((i :: is).map Fin.val) * G none := by
        intro b
        simp only [loop]
        split_ifs
        · exact ih _ _ _
        · exact ih _ _ _
      rw [sum_congr rfl fun b _ => hsplit b, sum_ite]
      have e1 : univ.filter (fun b : Byte => b ≤ i) = Iic i := by ext b; simp
      have e2 : univ.filter (fun b : Byte => ¬ b ≤ i) = Ioi i := by ext b; simp
      rw [e1, e2, sum_add_distrib, ← mul_sum, sum_const, sum_const, Fin.card_Iic, Fin.card_Ioi]
      simp only [List.map_cons, okCount, failCount, smul_eq_mul]
      have e3 : ∑ j ∈ Iic i, sumPos' (fun c => G (some c)) is bs.tail (swapIn i j (bs.headD false) c) =
          sumPos' (fun c => G (some c)) (i :: is) bs c := rfl
      rw [e3, show 256 - 1 - i.val = 255 - i.val from rfl]
      ring
theorem loop_mem_part (s : List Byte) : ∀ (n a m : ℕ) (bs : List Bool) (c c' : Fin 256 → ℤ), a + n ≤ 256 → c ∈ part m a →
    loop s (steps a n) bs c = some c' → c' ∈ part (m + n) (a + n) := by
  induction s with
  | nil =>
    intro n a m bs c c' _ hc e
    cases n with
    | zero => simp [steps, loop] at e; subst e; simpa using hc
    | succ n => rw [steps_succ] at e; cases e
  | cons j r ih =>
    intro n a m bs c c' han hc e
    cases n with
    | zero => simp [steps, loop] at e; subst e; simpa using hc
    | succ n =>
      have ha : (idx a).val = a := idx_val (by omega)
      rw [steps_succ, loop] at e
      split_ifs at e with hj
      · have h2 := swapIn_mem_part (bs.headD false) (show c ∈ part m (idx a).val by rw [ha]; exact hc) hj
        rw [ha] at h2
        have := ih n (a + 1) (m + 1) _ _ c' (by omega) h2 e
        rwa [show m + 1 + n = m + (n + 1) by omega, show a + 1 + n = a + (n + 1) by omega] at this
      · rw [← steps_succ] at e
        exact ih (n + 1) a m bs c c' han hc e

def signs (z : List Byte) : List Bool := List.ofFn fun k : Fin 60 => bytesToBits z k
def run (s : List Byte) : Option (Fin 256 → ℤ) := loop (s.drop 8) (steps 196 60) (signs (s.take 8)) 0
theorem run_mem {s : List Byte} {c : Fin 256 → ℤ} (e : run s = some c) : c ∈ ball 60 := by
  have := loop_mem_part _ 60 196 0 _ 0 c le_rfl (by rw [part_zero]; simp) e
  rwa [show 196 + 60 = 256 from rfl, part_full] at this
theorem sum_signs (Φ : (Fin 60 → Bool) → ℕ) :
    ∑ z : Fin 8 → Byte, Φ (fun k => bytesToBits (List.ofFn z) k) = 2 ^ 4 * ∑ y, Φ y := by
  have h1 : ∑ z : Fin 8 → Byte, Φ (fun k => bytesToBits (List.ofFn z) k) =
      ∑ z : Fin 8 → Byte, (fun y : Fin (60 + 4) → Bool => Φ fun k => y (Fin.castAdd 4 k)) (bits64 z) := rfl
  rw [h1, bits64_bijective.sum_comp fun y : Fin (60 + 4) → Bool => Φ fun k => y (Fin.castAdd 4 k),
    ← (Fin.appendEquiv 60 4).sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp [Fin.appendEquiv]
theorem steps_val : (steps 196 60).map Fin.val = List.range' 196 60 := by decide +kernel
def hits (L : ℕ) : ℕ := okCount L (List.range' 196 60) * (2 ^ 4 * Nat.factorial 60)
theorem sum_run (G : Option (Fin 256 → ℤ) → ℕ) (L : ℕ) : ∑ f : Fin (8 + L) → Byte, G (run (List.ofFn f)) =
    hits L * ∑ c ∈ ball 60, G (some c) + 256 ^ 8 * failCount L (List.range' 196 60) * G none := by
  rw [sum_ofFn_add 8 L fun s => G (run s)]
  have h1 : ∀ (z : Fin 8 → Byte) (g : Fin L → Byte), run (List.ofFn z ++ List.ofFn g) =
      loop (List.ofFn g) (steps 196 60) (signs (List.ofFn z)) 0 := fun z g => by
    have hl : (List.ofFn z).length = 8 := List.length_ofFn
    rw [run, List.take_left' hl, List.drop_left' hl]
  simp only [h1, sum_loop, steps_val]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  have h3 := sum_sumAll (fun c => G (some c)) 60 196 0 le_rfl
  rw [part_zero, sum_singleton, Nat.zero_add, Nat.zero_add, Nat.one_ascFactorial, show 196 + 60 = 256 from rfl, part_full] at h3
  have h4 := sum_signs fun y => sumPos' (fun c => G (some c)) (steps 196 60) (List.ofFn y) 0
  rw [sum_sumPos', h3] at h4
  rw [show ∑ z : Fin 8 → Byte, sumPos' (fun c => G (some c)) (steps 196 60) (signs (List.ofFn z)) 0 = _ from h4, hits]
  ring
open Classical in
theorem count_law (Q : Option (Fin 256 → ℤ) → Prop) : #{o : Out | Q (run (List.ofFn o))} =
    hits 248 * (∑ c ∈ ball 60, if Q (some c) then 1 else 0) +
      256 ^ 8 * failCount 248 (List.range' 196 60) * if Q none then 1 else 0 := by
  rw [card_filter]
  exact sum_run (fun o => if Q o then 1 else 0) 248

def foldStep (h : ℕ → Bool) (st : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if st.2 < 256 ∧ j.val ≤ st.2 then
    (Function.update (Function.update st.1 st.2 (st.1 j)) j (if h (st.2 - 196) then -1 else 1), st.2 + 1)
  else st
theorem fold_end (h : ℕ → Bool) (l : List Byte) (e : ℕ → ℤ) : l.foldl (foldStep h) (e, 256) = (e, 256) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons]; simp only [foldStep, lt_irrefl, false_and, if_false]; exact ih
theorem foldl_tie (h : ℕ → Bool) (r : List Byte) : ∀ (n a : ℕ) (bs : List Bool) (c c' : Fin 256 → ℤ) (e : ℕ → ℤ),
    a + n = 256 → 196 ≤ a → (∀ k : Fin 256, e k = c k) → (∀ k < n, bs.getD k false = h (a - 196 + k)) →
    loop r (steps a n) bs c = some c' → ∀ k : Fin 256, (r.foldl (foldStep h) (e, a)).1 k = c' k := by
  induction r with
  | nil =>
    intro n a bs c c' e han ha he hb hs k
    cases n with
    | zero => simp [steps, loop] at hs; subst hs; exact he k
    | succ n => rw [steps_succ] at hs; cases hs
  | cons j r ih =>
    intro n a bs c c' e han ha he hb hs k
    cases n with
    | zero =>
      simp only [steps, List.range'_zero, List.map_nil, loop] at hs
      cases hs
      obtain rfl : a = 256 := by omega
      rw [fold_end]; exact he k
    | succ n =>
      have hal : a < 256 := by omega
      have hia : (idx a).val = a := idx_val hal
      rw [steps_succ, loop] at hs
      rw [List.foldl_cons]
      by_cases hj : j ≤ idx a
      · rw [if_pos hj] at hs
        have hj' : j.val ≤ a := by rw [← hia]; exact hj
        have hstep : foldStep h (e, a) j = (Function.update (Function.update e a (e j)) j
            (if h (a - 196) then -1 else 1), a + 1) := by simp [foldStep, hal, hj']
        have h0 : bs.headD false = h (a - 196) := by
          have := hb 0 (by omega); cases bs <;> exact this
        rw [hstep]
        refine ih n (a + 1) _ _ c' _ (by omega) (by omega) (fun k' => ?_) (fun m hm => ?_) hs k
        · simp only [swapIn_apply, h0, sgn]
          by_cases h1 : k' = j
          · subst h1; simp
          · have h1' : (k' : ℕ) ≠ j := fun e' => h1 (Fin.ext e')
            rw [Function.update_of_ne h1', if_neg h1]
            by_cases h2 : k' = idx a
            · subst h2; rw [hia, Function.update_self, if_pos rfl, he]
            · have h2' : (k' : ℕ) ≠ a := fun e' => h2 (Fin.ext (by rw [hia]; exact e'))
              rw [Function.update_of_ne h2', if_neg h2, he]
        · have := hb (m + 1) (by omega)
          rw [show a + 1 - 196 + m = a - 196 + (m + 1) by omega, ← this]
          cases bs <;> rfl
      · rw [if_neg hj, ← steps_succ] at hs
        have hj' : ¬ j.val ≤ a := by rw [← hia]; exact hj
        rw [show foldStep h (e, a) j = (e, a) by simp [foldStep, hj']]
        exact ih (n + 1) a bs c c' e han ha he hb hs k
theorem sib_eq_fold (o : Out) (k : Fin 256) : sampleInBall o k =
    (((List.ofFn o).drop 8).foldl (foldStep fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8)) (fun _ => 0, 196)).1 k := by
  unfold sampleInBall
  rw [List.foldl_ext _ (foldStep fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8)) _
    (fun st j _ => by rcases st with ⟨c, i⟩; rfl)]
theorem tie {o : Out} {c : Fin 256 → ℤ} (hs : run (List.ofFn o) = some c) : sampleInBall o = c := by
  funext k
  have hb : ∀ k < 60, (signs ((List.ofFn o).take 8)).getD k false = (o (.ofNat _ ((196 - 196 + k) / 8))).val.testBit ((196 - 196 + k) % 8) := by
    intro k hk
    rw [signs, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn, Nat.sub_self, Nat.zero_add]
    simp only [bytesToBits]
    have h8 : k / 8 < 8 := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_ofFn]; omega)]
    simp only [List.getElem_take, List.getElem_ofFn]
    congr 3
    ext
    simp only [Fin.val_ofNat]
    omega
  rw [sib_eq_fold]
  unfold run at hs
  generalize List.drop 8 (List.ofFn o) = l at hs ⊢
  exact foldl_tie _ _ 60 196 _ 0 c (fun _ => 0) rfl le_rfl (fun _ => rfl) hb hs k
theorem trit (o : Out) (k : Fin 256) : sampleInBall o k = -1 ∨ sampleInBall o k = 0 ∨ sampleInBall o k = 1 := by
  rw [sib_eq_fold]
  generalize (List.ofFn o).drop 8 = l
  generalize (fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8)) = h
  have : ∀ st : (ℕ → ℤ) × ℕ, (∀ k, st.1 k ∈ ({-1, 0, 1} : Set ℤ)) → ∀ k, (l.foldl (foldStep h) st).1 k ∈ ({-1, 0, 1} : Set ℤ) := by
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih =>
      refine fun st H => ih _ fun k => ?_
      unfold foldStep
      split_ifs <;> (try simp only [Function.update_apply]) <;> (try split_ifs) <;> first | exact H _ | simp
  exact this _ (fun _ => by simp) k
end Rime.Mldsa87.MaskedForm.Sib
