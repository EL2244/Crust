import Refine.MoulinCore.Proof.Shamir.Math
import MoulinMajority.Model.Online
open Common Moulin MoulinMajority MoulinMajority.Check
/-! # Mixing of rows, and code symbols -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Finset
variable {K : Type} [Field K]

theorem colL_length (rows : List K) (length g : ℕ) : (colL rows length g).length = rows.length / length := by
  simp [colL]

theorem colL_getD (rows : List K) (length g i : ℕ) (hi : i < rows.length / length) :
    (colL rows length g).getD i 0 = rows.getD (length * i + g) 0 := by
  simp [colL, List.getD_eq_getElem?_getD, hi]

section fold
variable {α : Type}
omit [Field K] in
theorem foldl_set_length (l : List α) (pos : α → ℕ) (val : α → K) (o : List K) :
    (l.foldl (fun o a => o.set (pos a) (val a)) o).length = o.length := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => simp [List.foldl_cons, ih]

theorem foldl_set_getD_other (l : List α) (pos : α → ℕ) (val : α → K) (o : List K) (p : ℕ)
    (h : ∀ a ∈ l, pos a ≠ p) : (l.foldl (fun o a => o.set (pos a) (val a)) o).getD p 0 = o.getD p 0 := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (h a List.mem_cons_self)]

theorem foldl_set_getD_mem (l : List α) (pos : α → ℕ) (val : α → K) (o : List K) {a : α} (ha : a ∈ l)
    (hp : pos a < o.length) (hu : ∀ b ∈ l, pos b = pos a → b = a) :
    (l.foldl (fun o a => o.set (pos a) (val a)) o).getD (pos a) 0 = val a := by
  induction l generalizing o with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.foldl_cons]
    by_cases hal : a ∈ l
    · exact ih _ hal (by simpa using hp) (fun c hc => hu c (List.mem_cons_of_mem _ hc))
    · have hb : b = a := by
        rcases List.mem_cons.1 ha with h | h
        · exact h.symm
        · exact absurd h hal
      subst hb
      rw [foldl_set_getD_other _ _ _ _ _ (fun c hc e => hal (hu c (List.mem_cons_of_mem _ hc) e ▸ hc))]
      simp [List.getD_eq_getElem?_getD, hp]
end fold

theorem mixL_eq (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down : ℕ) :
    mixL rows length ws out across down =
      ((List.range length).flatMap fun g => (List.range ws.length).map fun r => (g, r)).foldl
        (fun o a => o.set (across * a.1 + down * a.2) (weighL (ws.getD a.2 []) (colL rows length a.1))) out := by
  unfold mixL
  rw [List.foldl_flatMap]
  congr 1
  funext o g
  rw [List.foldl_map]

theorem mixL_length (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down : ℕ) :
    (mixL rows length ws out across down).length = out.length := by
  rw [mixL_eq, foldl_set_length]

def MixApart (length count across down : ℕ) : Prop :=
  ∀ g r g' r', g < length → r < count → g' < length → r' < count → across * g + down * r = across * g' + down * r' →
    g = g' ∧ r = r'

/-- mix writes the weighted sum of each column at its place. -/
theorem mixL_getD_at (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down : ℕ)
    (h : MixApart length ws.length across down) {g r : ℕ} (hg : g < length) (hr : r < ws.length)
    (hp : across * g + down * r < out.length) :
    (mixL rows length ws out across down).getD (across * g + down * r) 0 = weighL (ws.getD r []) (colL rows length g) := by
  rw [mixL_eq]
  refine foldl_set_getD_mem _ (fun a : ℕ × ℕ => across * a.1 + down * a.2) _ out (a := (g, r)) ?_ hp ?_
  · simp [hg, hr]
  · intro b hb e
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hb
    obtain ⟨g', hg', r', hr', rfl⟩ := hb
    obtain ⟨h1, h2⟩ := h g' r' g r hg' hr' hg hr e
    simp [h1, h2]

theorem mixL_getD_other (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down p : ℕ)
    (hp : ∀ g < length, ∀ r < ws.length, across * g + down * r ≠ p) :
    (mixL rows length ws out across down).getD p 0 = out.getD p 0 := by
  rw [mixL_eq]
  refine foldl_set_getD_other _ _ _ out p fun a ha => ?_
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at ha
  obtain ⟨g, hg, r, hr, rfl⟩ := ha
  exact hp g hg r hr

theorem groupsN_eq_per (count f : ℕ) : groupsN count f = ceilDiv count (f + 1) := by
  unfold groupsN ceilDiv
  have hc : 0 < f + 1 := by omega
  have hr := Nat.mod_lt count hc
  have hd := Nat.mod_add_div count (f + 1)
  rw [show count + (f + 1) - 1 = (count % (f + 1) + f) + (f + 1) * (count / (f + 1)) by omega,
    Nat.add_mul_div_left _ _ hc]
  split_ifs with h
  · rw [h, zero_add, Nat.div_eq_of_lt (show f < f + 1 by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (show 1 * (f + 1) ≤ count % (f + 1) + f by omega)
      (show count % (f + 1) + f < (1 + 1) * (f + 1) by omega)]; omega

theorem symbolsL_length (vs ps : List K) (f : ℕ) : (symbolsL vs ps f).length = ps.length * groupsN vs.length f := by
  induction ps with
  | nil => simp [symbolsL]
  | cons p ps ih =>
    simp only [symbolsL, List.flatMap_cons, List.length_append, List.length_map, List.length_range] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem take_drop_getD (vs : List K) (m t i : ℕ) :
    ((vs.drop m).take t).getD i 0 = if i < t then vs.getD (m + i) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> simp

theorem weighL_take_drop_pow (vs : List K) (p : K) (m f : ℕ) :
    weighL ((vs.drop m).take (f + 1)) (powL p (f + 1)) = ∑ k ∈ range (f + 1), p ^ k * vs.getD (m + k) 0 := by
  rw [weighL_eq, powL_length]
  have hle : min ((vs.drop m).take (f + 1)).length (f + 1) ≤ f + 1 := min_le_right _ _
  rw [Finset.sum_subset (Finset.range_mono hle)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < f + 1 := Finset.mem_range.1 hk
    rw [take_drop_getD, if_pos hk']
    simp [powL, List.getD_eq_getElem?_getD, hk', mul_comm]
  · intro k hk hn
    simp only [Finset.mem_range, not_lt] at hk hn
    have : ((vs.drop m).take (f + 1)).getD k 0 = 0 :=
      List.getD_eq_default _ _ (by simp only [List.length_take, List.length_drop] at hn ⊢; omega)
    rw [this, zero_mul]

/-- A symbol is a group of f + 1 values read as a polynomial at the party's point. -/
theorem symbolsL_getD (vs ps : List K) (f : ℕ) {j g : ℕ} (hj : j < ps.length) (hg : g < groupsN vs.length f) :
    (symbolsL vs ps f).getD (j * groupsN vs.length f + g) 0 =
      ∑ k ∈ range (f + 1), ps.getD j 0 ^ k * vs.getD ((f + 1) * g + k) 0 := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    have hlen : ((List.range (groupsN vs.length f)).map fun g =>
        weighL ((vs.drop ((f + 1) * g)).take (f + 1)) (powL p (f + 1))).length = groupsN vs.length f := by simp
    simp only [symbolsL, List.flatMap_cons] at ih ⊢
    cases j with
    | zero =>
      rw [zero_mul, zero_add, List.getD_append _ _ _ _ (by rw [hlen]; exact hg)]
      simp [List.getD_eq_getElem?_getD, hg, weighL_take_drop_pow]
    | succ j =>
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen,
        show (j + 1) * groupsN vs.length f + g - groupsN vs.length f = j * groupsN vs.length f + g by
          rw [Nat.succ_mul]; omega]
      rw [ih (by simpa using hj)]
      simp

theorem symbolsL_fst (x : Vals) (n : ℕ × ℕ) (f : ℕ) (es : List ℕ) {j g : ℕ} (hj : j < es.length)
    (hg : g < groupsN n.1 f) :
    (symbolsL ((List.range n.1).map fun i => (x i).1) (es.map fun e : ℕ => ((e : ℕ) : Fp)) f).getD (j * groupsN n.1 f + g) 0 =
      (codeword f (cut n x) (es.getD j 0) g).1 := by
  have hv : ((List.range n.1).map fun i => (x i).1).length = n.1 := by simp
  have key := symbolsL_getD ((List.range n.1).map fun i => (x i).1) (es.map fun e : ℕ => ((e : ℕ) : Fp)) f
    (j := j) (g := g) (by simpa using hj) (by rw [hv]; exact hg)
  rw [hv] at key
  rw [key]
  simp [codeword, curve, Finset.sum_apply, Prod.fst_sum, cut, List.getD_eq_getElem?_getD, hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [List.getElem?_range hk]; rfl
  · rw [List.getElem?_eq_none (by simpa using hk)]; simp

theorem symbolsL_snd (x : Vals) (n : ℕ × ℕ) (f : ℕ) (es : List ℕ) {j g : ℕ} (hj : j < es.length)
    (hg : g < groupsN n.2 f) :
    (symbolsL ((List.range n.2).map fun i => (x i).2) (es.map fun e : ℕ => ((e : ℕ) : Fq)) f).getD (j * groupsN n.2 f + g) 0 =
      (codeword f (cut n x) (es.getD j 0) g).2 := by
  have hv : ((List.range n.2).map fun i => (x i).2).length = n.2 := by simp
  have key := symbolsL_getD ((List.range n.2).map fun i => (x i).2) (es.map fun e : ℕ => ((e : ℕ) : Fq)) f
    (j := j) (g := g) (by simpa using hj) (by rw [hv]; exact hg)
  rw [hv] at key
  rw [key]
  simp [codeword, curve, Finset.sum_apply, Prod.snd_sum, cut, List.getD_eq_getElem?_getD, hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [List.getElem?_range hk]; rfl
  · rw [List.getElem?_eq_none (by simpa using hk)]; simp

end Refine.Moulin
