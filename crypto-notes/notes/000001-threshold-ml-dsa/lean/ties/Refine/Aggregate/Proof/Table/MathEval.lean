import Refine.Aggregate.Proof.Field.MathEq
import Refine.Aggregate.Proof.Table.MathTerms
open Refine.Aggregate.Math

open Finset

namespace Refine.Aggregate.Terms

open Aggregate.Iop

variable {E : Type} [Field E]

theorem sum_map_range (f : ℕ → E) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_map_getD {α : Type} (d : α) (f : α → E) (l : List α) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  rw [← sum_map_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < l.length := by simpa using h1
    simp [this]

def strided (t : ℕ → E) (x0 sx n : ℕ) : E := ∑ i ∈ range n, t (x0 + sx * i)

def pairs (h c : ℕ → E) (x0 sx y0 sy n : ℕ) : E := ∑ i ∈ range n, h (x0 + sx * i) * c (y0 + sy * i)

theorem strided_succ (t : ℕ → E) (x0 sx n : ℕ) :
    strided t x0 sx (n + 1) = strided t x0 sx n + t (x0 + sx * n) := sum_range_succ _ _
theorem pairs_zero (h c : ℕ → E) (x0 sx y0 sy : ℕ) : pairs h c x0 sx y0 sy 0 = 0 := rfl
theorem pairs_succ (h c : ℕ → E) (x0 sx y0 sy n : ℕ) : pairs h c x0 sx y0 sy (n + 1) =
    pairs h c x0 sx y0 sy n + h (x0 + sx * n) * c (y0 + sy * n) := sum_range_succ _ _

theorem pairs_one (h c : ℕ → E) (x0 sx y0 sy : ℕ) : pairs h c x0 sx y0 sy 1 = h x0 * c y0 := by
  simp [pairs]

theorem pairs_broadcast (h c : ℕ → E) (x0 sx y0 n : ℕ) :
    pairs h c x0 sx y0 0 n = strided h x0 sx n * c y0 := by
  simp [pairs, strided, sum_mul]

theorem pairs_gather (h c : ℕ → E) (x0 y0 sy n : ℕ) :
    pairs h c x0 0 y0 sy n = h x0 * strided c y0 sy n := by
  simp [pairs, strided, mul_sum]

theorem pairs_diagonal (h c : ℕ → E) (x0 y0 n : ℕ) :
    pairs h c x0 1 y0 1 n = Field.dotN n (drop x0 h) (drop y0 c) := by
  simp [pairs, Field.dotN, drop]

theorem pairs_congr {h c h' c' : ℕ → E} {x0 sx y0 sy n : ℕ}
    (hh : ∀ i < n, h (x0 + sx * i) = h' (x0 + sx * i))
    (hc : ∀ i < n, c (y0 + sy * i) = c' (y0 + sy * i)) :
    pairs h c x0 sx y0 sy n = pairs h' c' x0 sx y0 sy n :=
  sum_congr rfl fun i hi => by rw [hh i (mem_range.1 hi), hc i (mem_range.1 hi)]

theorem place_le {o s n i : ℕ} (h : i < n) : o + s * i ≤ o + s * (n - 1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

def TermList.rowHi (L : TermList E) (P : ℕ → E) (rb : ℕ) : ℕ → E := eqv (L.M - rb) (drop (L.MU + rb) P)
def TermList.colHi (L : TermList E) (P : ℕ → E) : ℕ → E := eqv (L.MU - 6) (drop 6 P)
def TermList.tyEq (L : TermList E) (P : ℕ → E) : ℕ → E := eqv L.lty (drop (L.MU + L.M + 2) P)

def TermList.low (L : TermList E) (P : ℕ → E) (rb s r c : ℕ) : E :=
  eqv 2 (drop (L.MU + L.M) P) s * eqv rb (drop L.MU P) r * eqv 6 P c

theorem TermList.runValue_eq (L : TermList E) (rb : ℕ) (r : Run) (P : ℕ → E) :
    L.runValue rb r P = pairs (L.rowHi P rb) (L.colHi P) r.r0 r.sr r.c0 r.sc r.len :=
  sum_map_range _ _

def outerRows (x : E) (lo col : List E) (r : ℕ) : List E :=
  (lo.take r).flatMap fun y => col.map fun z => x * y * z

def outerBlocks (sel lo col : List E) (s : ℕ) : List E :=
  (sel.take s).flatMap fun x => outerRows x lo col lo.length

theorem outerRows_zero (x : E) (lo col : List E) : outerRows x lo col 0 = [] := by simp [outerRows]

theorem outerRows_succ (x : E) (lo col : List E) {r : ℕ} (h : r < lo.length) :
    outerRows x lo col (r + 1) = outerRows x lo col r ++ col.map fun z => x * lo[r] * z := by
  rw [outerRows, List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h]
  simp [outerRows]

theorem outerRows_length (x : E) (lo col : List E) :
    ∀ {r : ℕ}, r ≤ lo.length → (outerRows x lo col r).length = r * col.length
  | 0, _ => by simp [outerRows]
  | r + 1, h => by
    rw [outerRows_succ x lo col (by omega), List.length_append, outerRows_length x lo col (by omega),
      List.length_map, Nat.succ_mul]

theorem outerBlocks_zero (sel lo col : List E) : outerBlocks sel lo col 0 = [] := by
  simp [outerBlocks]

theorem outerBlocks_succ (sel lo col : List E) {s : ℕ} (h : s < sel.length) :
    outerBlocks sel lo col (s + 1) = outerBlocks sel lo col s ++ outerRows sel[s] lo col lo.length := by
  rw [outerBlocks, List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h]
  simp [outerBlocks]

theorem outerBlocks_length (sel lo col : List E) :
    ∀ {s : ℕ}, s ≤ sel.length → (outerBlocks sel lo col s).length = s * (lo.length * col.length)
  | 0, _ => by simp [outerBlocks]
  | s + 1, h => by
    rw [outerBlocks_succ sel lo col (by omega), List.length_append,
      outerBlocks_length sel lo col (by omega), outerRows_length _ lo col le_rfl, Nat.succ_mul]

theorem pt_append_left {a b : List E} {i : ℕ} (h : i < a.length) : pt (a ++ b) i = pt a i := by
  simp [pt, List.getElem?_append_left h]

theorem pt_append_right {a b : List E} (i : ℕ) : pt (a ++ b) (a.length + i) = pt b i := by
  simp [pt, List.getElem?_append_right]

theorem pt_outerRows (x : E) (lo col : List E) {r c : ℕ} (hc : c < col.length) :
    ∀ {n : ℕ}, n ≤ lo.length → r < n →
      pt (outerRows x lo col n) (r * col.length + c) = x * pt lo r * pt col c
  | 0, _, h => absurd h (by omega)
  | n + 1, hn, h => by
    rw [outerRows_succ x lo col (by omega)]
    have hl := outerRows_length x lo col (r := n) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [pt_append_left, pt_outerRows x lo col hc (by omega) h]
      have := Nat.mul_le_mul_right col.length (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · rw [← hl, pt_append_right]
      have : r < lo.length := by omega
      simp [pt, hc, this]

theorem pt_outerBlocks (sel lo col : List E) {s r c : ℕ} (hr : r < lo.length) (hc : c < col.length) :
    ∀ {n : ℕ}, n ≤ sel.length → s < n →
      pt (outerBlocks sel lo col n) ((s * lo.length + r) * col.length + c) =
        pt sel s * pt lo r * pt col c
  | 0, _, h => absurd h (by omega)
  | n + 1, hn, h => by
    rw [outerBlocks_succ sel lo col (by omega)]
    have hl := outerBlocks_length sel lo col (s := n) (by omega)
    have h1 := Nat.mul_le_mul_right col.length (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h1
    have e : (s * lo.length + r) * col.length + c =
        s * (lo.length * col.length) + (r * col.length + c) := by ring
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [pt_append_left, pt_outerBlocks sel lo col hr hc (by omega) h]
      have := Nat.mul_le_mul_right (lo.length * col.length) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · rw [e, ← hl, pt_append_right, pt_outerRows _ lo col hc le_rfl hr]
      have : s < sel.length := by omega
      simp [pt, this]

def TermList.tplPart (L : TermList E) (p : Template E) (P : ℕ → E) (j : ℕ) : E :=
  ((p.entries.take j).map fun x => L.low P p.rb x.1 x.2.1 x.2.2.1 * x.2.2.2).sum

theorem TermList.tplPart_zero (L : TermList E) (p : Template E) (P : ℕ → E) : L.tplPart p P 0 = 0 := by
  simp [tplPart]

theorem TermList.tplPart_succ (L : TermList E) (p : Template E) (P : ℕ → E) {j : ℕ} (h : j < p.entries.length) :
    L.tplPart p P (j + 1) = L.tplPart p P j +
      L.low P p.rb p.entries[j].1 p.entries[j].2.1 p.entries[j].2.2.1 * p.entries[j].2.2.2 := by
  rw [tplPart, List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [tplPart]

theorem TermList.tplPart_all (L : TermList E) (p : Template E) (P : ℕ → E) :
    L.tplPart p P p.entries.length = L.tplValue p P := by
  rw [tplPart, List.take_length]; rfl

def TermList.term (L : TermList E) (x : ℕ) : Term E := L.terms.getD x ⟨0, 0, ⟨0, 0, 0, 0, 0⟩, 0⟩

def TermList.body (L : TermList E) (P : ℕ → E) (t : Term E) : E := L.runValue (L.tplOf t).rb t.run P * t.coef

def TermList.stretch (L : TermList E) (P : ℕ → E) (i j : ℕ) : E := ∑ x ∈ Ico i j, L.body P (L.term x)

def TermList.kappa (L : TermList E) (P : ℕ → E) (i u : ℕ) : E :=
  ∑ x ∈ range i, if (L.term x).tpl = u then L.body P (L.term x) * L.tyEq P (L.term x).ty else 0

def TermList.total (L : TermList E) (P : ℕ → E) (u : ℕ) : E :=
  ∑ v ∈ range u, L.kappa P L.terms.length v * L.tplValue (L.tpls.getD v ⟨0, []⟩) P

theorem TermList.stretch_self (L : TermList E) (P : ℕ → E) (i : ℕ) : L.stretch P i i = 0 := by
  simp [stretch]

theorem TermList.stretch_succ (L : TermList E) (P : ℕ → E) {i j : ℕ} (h : i ≤ j) :
    L.stretch P i (j + 1) = L.stretch P i j + L.body P (L.term j) := sum_Ico_succ_top h _

theorem TermList.kappa_stretch (L : TermList E) (P : ℕ → E) {i j ty tpl : ℕ} (h : i ≤ j)
    (same : ∀ x, i ≤ x → x < j → (L.term x).ty = ty ∧ (L.term x).tpl = tpl) (u : ℕ) :
    L.kappa P j u = L.kappa P i u + if tpl = u then L.stretch P i j * L.tyEq P ty else 0 := by
  rw [kappa, kappa, ← sum_range_add_sum_Ico _ h]
  congr 1
  rw [stretch, sum_mul]
  split_ifs with hu
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := same x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2
    rw [if_pos (h2.trans hu), h1]
  · refine sum_eq_zero fun x hx => ?_
    rw [if_neg]
    rw [(same x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2).2]
    exact hu

theorem TermList.total_succ (L : TermList E) (P : ℕ → E) (u : ℕ) : L.total P (u + 1) = L.total P u +
    L.kappa P L.terms.length u * L.tplValue (L.tpls.getD u ⟨0, []⟩) P := sum_range_succ _ _

theorem TermList.term_mem (L : TermList E) {x : ℕ} (h : x < L.terms.length) : L.term x ∈ L.terms := by
  simp [term, h]

theorem TermList.total_eq_value (L : TermList E) (P : ℕ → E) (h : ∀ t ∈ L.terms, t.tpl < L.tpls.length) :
    L.total P L.tpls.length = L.value P := by
  rw [value, sum_map_getD ⟨0, 0, ⟨0, 0, 0, 0, 0⟩, 0⟩, total]
  simp only [kappa, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hx' := h _ (L.term_mem (mem_range.1 hx))
  rw [sum_eq_single (L.term x).tpl]
  · rw [if_pos rfl]
    show _ = L.termValue (L.term x) P
    simp only [termValue, body, tyEq, tplOf]
    ring
  · intro v _ hv
    rw [if_neg (Ne.symm hv), zero_mul]
  · intro hn
    exact absurd (mem_range.2 hx') hn

end Refine.Aggregate.Terms
