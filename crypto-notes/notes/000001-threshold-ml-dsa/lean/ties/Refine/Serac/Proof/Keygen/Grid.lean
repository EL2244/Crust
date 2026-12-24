import Refine.Serac.Proof.Keygen.Base
/-! # The nodes of a tree, end to end -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
variable {α : Type} [Inhabited α]

theorem div_lt_of {a w i : ℕ} (h : i < a * w) : i / w < a ∧ i % w < w ∧ 0 < w := by
  have w0 : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at h
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ w0, w0⟩
theorem place_lt {a w c j : ℕ} (hc : c < a) (hj : j < w) : c * w + j < a * w := by nlinarith
theorem place_div {w c j : ℕ} (hj : j < w) : (c * w + j) / w = c ∧ (c * w + j) % w = j := by
  constructor
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
theorem flat_get {x : List (List α)} {w : ℕ} (h : ∀ l ∈ x, l.length = w) : x.flatten.length = x.length * w ∧
    ∀ c < x.length, ∀ j < w, x.flatten[c * w + j]! = (x[c]!)[j]! := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨i1, i2⟩ := ih fun l m => h l (List.mem_cons_of_mem _ m)
    have ha : a.length = w := h a (by simp)
    refine ⟨by simp only [List.flatten_cons, List.length_append, List.length_cons, i1, ha]; ring, fun c hc j hj => ?_⟩
    cases c with
    | zero => simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (ha ▸ hj)]
    | succ c =>
      have := i2 c (by simpa using hc) j hj
      simp only [List.getElem!_eq_getElem?_getD, List.flatten_cons, List.getElem?_cons_succ] at this ⊢
      rw [List.getElem?_append_right (by rw [ha]; nlinarith), show (c + 1) * w + j - a.length = c * w + j by rw [ha]; ring_nf; omega, this]
theorem flat_at {x : List (List α)} {w i : ℕ} (h : ∀ l ∈ x, l.length = w) (hi : i < x.length * w) : x.flatten[i]! = (x[i / w]!)[i % w]! := by
  obtain ⟨a, b, -⟩ := div_lt_of hi
  rw [← (flat_get h).2 _ a _ b, mul_comm, Nat.div_add_mod]
theorem map_get {β : Type} [Inhabited β] {l : List α} (g : α → β) {i : ℕ} (h : i < l.length) : (l.map g)[i]! = g l[i]! := by
  rw [getElem!_pos l i h, getElem!_pos (l.map g) i (by simpa using h), List.getElem_map]
theorem mapIdx_get {β : Type} [Inhabited β] {l : List α} (g : ℕ → α → β) {i : ℕ} (h : i < l.length) : (l.mapIdx g)[i]! = g i l[i]! := by
  rw [getElem!_pos l i h, getElem!_pos (l.mapIdx g) i (by simpa using h), List.getElem_mapIdx]
theorem mem_get {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- The leaf for the bit x and the bit b of the bound. -/
def leaf (x : Fp) (b : Bool) : Fp × Fp := if b then (1 - x, x) else (0, 1 - x)
theorem leaves_facts {bits : List Fp} {bounds : List ℕ} {n : ℕ} (h0 : 0 < bounds.length) (h : bits.length = bounds.length * n) :
    Wide (leaves bits bounds) bounds.length n ∧
      ∀ i < bits.length, (leaves bits bounds).flatten[i]! = leaf bits[i]! (bounds[i / n]!.testBit (i % n)) := by
  have e : bits.length / bounds.length = n := by rw [h, Nat.mul_div_cancel_left _ h0]
  have w : Wide (leaves bits bounds) bounds.length n := by
    refine ⟨by simp [leaves], fun l hl => ?_⟩
    simp only [leaves, e, List.mem_mapIdx] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    have : n * c + n ≤ bits.length := by rw [h]; nlinarith
    simp; omega
  refine ⟨w, fun i hi => ?_⟩
  obtain ⟨a, b, -⟩ := div_lt_of (h ▸ hi)
  have := Nat.div_add_mod i n
  have t : n * (i / n) + n ≤ bits.length := by rw [h]; nlinarith
  rw [flat_at w.2 (by rw [w.1, ← h]; exact hi), leaves]
  simp only [e]
  rw [mapIdx_get _ a, mapIdx_get _ (by simp; omega), leaf]
  congr 2 <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, b, this]
theorem couples_facts {x : Nodes} {a w : ℕ} (h : Wide x a w) : (couples x).length = a * (w / 2) ∧ ∀ i < a * (w / 2),
    (couples x)[i]! = (x.flatten[i / (w / 2) * w + 2 * (i % (w / 2))]!, x.flatten[i / (w / 2) * w + 2 * (i % (w / 2)) + 1]!) := by
  have u : ∀ l ∈ x.map fun l => (List.range (l.length / 2)).map fun i => (l[2 * i]!, l[2 * i + 1]!), l.length = w / 2 := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    simp [h.2 y hy]
  have e : couples x = (x.map fun l => (List.range (l.length / 2)).map fun i => (l[2 * i]!, l[2 * i + 1]!)).flatten := List.flatMap_def
  refine ⟨by rw [e, (flat_get u).1, List.length_map, h.1], fun i hi => ?_⟩
  obtain ⟨b, c, -⟩ := div_lt_of hi
  rw [e, flat_at u (by simpa [h.1] using hi), map_get _ (h.1 ▸ b), h.2 _ (mem_get (h.1 ▸ b)), get_map_range _ c, add_assoc,
    (flat_get h.2).2 _ (h.1 ▸ b) _ (by omega), (flat_get h.2).2 _ (h.1 ▸ b) _ (by omega)]
theorem joinUp_facts {x : Nodes} {a w : ℕ} (kept : List Fp) (h : Wide x a w) : Wide (joinUp x kept) a ((w + 1) / 2) ∧
    ∀ c < a, ∀ j < (w + 1) / 2, (joinUp x kept).flatten[c * ((w + 1) / 2) + j]! =
      if j < w / 2 then (kept[c * (w / 2) + j]!, kept[kept.length / 2 + c * (w / 2) + j]!) else x.flatten[(c + 1) * w - 1]! := by
  have u : Wide (joinUp x kept) a ((w + 1) / 2) := by
    refine ⟨by simp [joinUp, h.1], fun l hl => ?_⟩
    simp only [joinUp, List.mem_mapIdx] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    simp [h.2 _ (List.getElem_mem hc)]; omega
  refine ⟨u, fun c hc j hj => ?_⟩
  have hl := h.2 _ (mem_get (h.1 ▸ hc))
  rw [(flat_get u.2).2 c (u.1 ▸ hc) j hj, joinUp, mapIdx_get _ (h.1 ▸ hc)]
  simp only [hl]
  split
  · rename_i t
    rw [← get_map_range (fun i => (kept[c * (w / 2) + i]!, kept[kept.length / 2 + c * (w / 2) + i]!)) t]
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using t)]
  · rw [show (c + 1) * w - 1 = c * w + (w - 1) by rw [add_mul]; omega, (flat_get h.2).2 c (h.1 ▸ hc) _ (by omega)]
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 2
    simp; omega

end Refine.Serac.Proof.Keygen
