import Refine.GyreHelpedBatch.Proof.Circuit.Defs
/-! # Numbers of bits, trits, candidates and tests -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

variable {τ : ℕ → Fq}
theorem map_flat {X Y : Type} (l : List X) (g : X → List Y) (f : Y → ℕ) (num : X → ℕ) (a n w : ℕ) (hl : l.map num = List.range n)
    (hg : ∀ x, (g x).map f = List.range' (a + w * num x) w) : (l.flatMap g).map f = List.range' a (w * n) := by
  have : (l.flatMap g).map f = (l.map num).flatMap fun i => List.range' (a + w * i) w := by
    rw [List.map_flatMap, List.flatMap_map]; exact List.flatMap_congr fun x _ => hg x
  rw [this, hl]
  clear this hl
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, ← List.range'_append_1]; simp
theorem map_fin (n a : ℕ) (f : Fin n → ℕ) (h : ∀ i, f i = a + i) : (List.finRange n).map f = List.range' a n := by
  apply List.ext_getElem <;> simp [h]
theorem val_fin (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  rw [map_fin n 0 _ (by simp), List.range_eq_range']
theorem map_ci : cands.map ci = List.range 2842 := by
  rw [cands, List.map_append, List.map_map, List.map_map, map_fin _ 0 _ (fun i => by simp [ci]),
    map_fin _ 1292 (ci ∘ Sum.inr) (fun i => rfl), List.range_eq_range']
  exact List.range'_append_1 (s := 0) (m := 1292) (n := 1550)
theorem bi_cand (c : Cand) (b : Fin 23) : bi (c.bit b) = 23 * ci c + b := by cases c <;> rfl
theorem map_bi : bitList.map bi = List.range 85334 := by
  simp only [bitList, List.map_append]
  rw [map_flat cands _ bi ci 0 2842 23 map_ci fun c => by rw [List.map_map]; exact map_fin _ _ _ fun b => by simp [bi_cand],
    map_flat _ _ bi Fin.val 65366 _ 6 (val_fin _) fun c => by rw [List.map_map]; exact map_fin _ _ _ fun b => rfl,
    map_flat _ _ bi Fin.val 73046 _ 4 (val_fin _) fun c => by rw [List.map_map]; exact map_fin _ _ _ fun b => rfl,
    List.map_map, map_fin _ 79190 (bi ∘ BitPlace.m') (fun i => rfl),
    map_flat _ _ bi Fin.val 80726 _ 3 (val_fin _) fun c => by rw [List.map_map]; exact map_fin _ _ _ fun b => rfl,
    List.range_eq_range']
  have e (s m n k) (h : s + m = k) : List.range' s m ++ List.range' k n = List.range' s (m + n) := h ▸ List.range'_append_1
  rw [e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num)]
theorem map_ti : tritList.map ti = List.range 5632 := by
  simp only [tritList, List.map_append]
  rw [map_flat _ _ ti Fin.val 0 _ 2 (val_fin _) fun c => by simp [ti, List.range'],
    map_flat _ _ ti Fin.val 2560 _ 2 (val_fin _) fun c => by simp [ti, List.range'], List.range_eq_range']
  exact List.range'_append_1 (s := 0) (m := 2560) (n := 3072)
theorem map_gi : testList.map gi = List.range 4608 := by
  rw [testList, map_flat _ _ gi Fin.val 0 _ 3 (val_fin _) fun c => by
    rw [List.map_map]; exact map_fin _ _ _ fun b => by simp [gi], List.range_eq_range']

section
variable {X : Type} {l : List X} {f : X → ℕ} {n : ℕ} (h : l.map f = List.range n) (hm : ∀ x, x ∈ l)
include h
theorem num_nodup : l.Nodup := (h ▸ List.nodup_range : (l.map f).Nodup).of_map f
theorem num_get {i : ℕ} (hi : i < l.length) : f l[i] = i := by
  have := List.getElem_map f (l := l) (i := i) (h := by simpa using hi)
  simp only [h, List.getElem_range] at this; exact this.symm
include hm
theorem num_lt (x : X) : f x < n := List.mem_range.1 (h ▸ List.mem_map_of_mem (hm x))
theorem num_inj : Function.Injective f := fun a b e =>
  List.inj_on_of_nodup_map (h ▸ List.nodup_range : (l.map f).Nodup) (hm a) (hm b) e
theorem num_idx [DecidableEq X] (x : X) : l.idxOf x = f x := by
  have := num_get h (List.idxOf_lt_length_of_mem (hm x)); rw [List.getElem_idxOf] at this; exact this.symm
end
theorem bi_lt (p : BitPlace) : bi p < 85334 := num_lt map_bi mem_bitList p
theorem ti_lt (p : TritPlace) : ti p < 5632 := num_lt map_ti mem_tritList p
theorem ci_lt (c : Cand) : ci c < 2842 := num_lt map_ci mem_cands c
theorem gi_lt (g : TestPlace) : gi g < 4608 := num_lt map_gi mem_testList g
theorem bi_inj : Function.Injective bi := num_inj map_bi mem_bitList
theorem ti_inj : Function.Injective ti := num_inj map_ti mem_tritList
theorem ci_inj : Function.Injective ci := num_inj map_ci mem_cands
theorem gi_inj : Function.Injective gi := num_inj map_gi mem_testList
/-- The place of a fresh value. -/
def fi : Fresh → ℕ | .bit p => bi p | .trit p => 85334 + ti p | .cand c => 90966 + ci c | .test g => 93808 + gi g
theorem map_fi : freshList.map fi = List.range 98416 := by
  have s {X : Type} (l : List X) (f g : X → ℕ) (a n) (h : l.map f = List.range n) (e : ∀ x, g x = a + f x) :
      l.map g = List.range' a n := by
    rw [show g = (a + ·) ∘ f from funext e, ← List.map_map, h, List.range'_eq_map_range]
  simp only [freshList, List.map_append, List.map_map]
  rw [s _ bi _ 0 _ map_bi fun _ => by simp [fi], s _ ti (fi ∘ .trit) 85334 _ map_ti fun _ => rfl,
    s _ ci (fi ∘ .cand) 90966 _ map_ci fun _ => rfl, s _ gi (fi ∘ .test) 93808 _ map_gi fun _ => rfl, List.range_eq_range']
  have e (s m n k) (h : s + m = k) : List.range' s m ++ List.range' k n = List.range' s (m + n) := h ▸ List.range'_append_1
  rw [e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num)]
theorem fresh_eq (p : Fresh) : fresh τ p = τ (fi p) := by rw [fresh, num_idx map_fi mem_freshList]
theorem fresh_bit (p : BitPlace) : fresh τ (.bit p) = τ (bi p) := fresh_eq _
theorem fresh_trit (p : TritPlace) : fresh τ (.trit p) = τ (85334 + ti p) := fresh_eq _
theorem fresh_cand (c : Cand) : fresh τ (.cand c) = τ (90966 + ci c) := fresh_eq _
theorem fresh_test (g : TestPlace) : fresh τ (.test g) = τ (93808 + gi g) := fresh_eq _
end Refine.GyreHelpedBatch.Attempt
