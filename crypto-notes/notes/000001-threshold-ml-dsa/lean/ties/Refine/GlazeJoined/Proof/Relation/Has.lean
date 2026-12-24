import Refine.GlazeJoined.Proof.Defs
import Refine.GlazeProof.Proof.Poly
/-! # Lists of words read as functions -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

/-- The n words of v hold the first n values of f. -/
def Has (v : List Fp) (n : ℕ) (f : ℕ → F) : Prop := Holds v ((List.range n).map f)
section
variable {v : List Fp} {n : ℕ} {f g : ℕ → F}
theorem Has.length (h : Has v n f) : v.length = n := by simpa using Holds.length h
theorem Has.congr (h : Has v n f) (e : ∀ i < n, f i = g i) : Has v n g := by
  unfold Has at *
  rwa [List.map_congr_left fun i m => (e i (List.mem_range.1 m)).symm]
theorem Has.of_eq (h : Has v n f) (e : f = g) : Has v n g := e ▸ h
theorem Has.at (h : Has v n f) {i : ℕ} (hi : i < v.length) : Canon v[i] ∧ fp v[i] = f i :=
  ⟨Holds.canon h hi, by rw [Holds.get h hi, getD_map_range _ (h.length ▸ hi)]⟩
theorem Has.of_holds {x : List F} (h : Holds v x) : Has v x.length (x.getD · 0) := by
  unfold Has
  rwa [show (List.range x.length).map (x.getD · 0) = x by simpa using map_range_getD x id]
theorem Has.of_holds' {x : List F} (h : Holds v x) (e : x.length = n) : Has v n (x.getD · 0) := e ▸ Has.of_holds h
theorem Has.of_at (hl : v.length = n) (h : ∀ i (hi : i < v.length), Canon v[i] ∧ fp v[i] = f i) : Has v n f := by
  refine ⟨fun w m => ?_, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (h i hi).1
  · simp [(h i (by simpa using h1)).2]
theorem Has.put (h : Has v n f) (i : ℕ) {w : Fp} (c : Canon w) : Has (v.set i w) n (Function.update f i (fp w)) := by
  refine Has.of_at (by simp [h.length]) fun j hj => ?_
  have hj' : j < v.length := by simpa using hj
  rw [List.getElem_set]
  by_cases e : i = j
  · subst e; simp [c]
  · simp only [e, if_false, Function.update_of_ne (Ne.symm e)]
    exact h.at hj'
theorem Has.bump (h : Has v n f) (i : ℕ) {w : Fp} (c : Canon w) (a : F) (e : fp w = f i + a) :
    Has (v.set i w) n (f + a • Pi.single i 1) := by
  refine (h.put i c).of_eq (funext fun j => ?_)
  by_cases e' : j = i
  · subst e'; simp [e]
  · simp [e']
theorem Has.zeros (n : ℕ) : Has (List.replicate n glaze_proof.field.Fp.ZERO) n 0 :=
  Has.of_at (by simp) fun i _ => by simp [Glaze.zero_canon, Glaze.zero_fp]
theorem Has.drop (h : Has v n f) (k : ℕ) : Has (v.drop k) (n - k) fun i => f (k + i) :=
  Has.of_at (by simp [h.length]) fun i hi => by
    rw [List.getElem_drop]; exact h.at (by simp at hi; omega)
end

/-- What a mutable read at the place i gives: the word, and the two ways to put a word back. -/
structure Opens (n : ℕ) (f : ℕ → F) (i : ℕ) (x : Fp) (back : Fp → List Fp) : Prop where
  (canon : Canon x) (val : fp x = f i) (bump : ∀ y a, Canon y → fp y = fp x + a → Has (back y) n (f + a • Pi.single i 1))
  (put : ∀ y, Canon y → Has (back y) n (Function.update f i (fp y)))
theorem opens_of {v : List Fp} {n f} (h : Has v n f) {i : ℕ} (hi : i < v.length) : Opens n f i v[i] (v.set i) :=
  ⟨(h.at hi).1, (h.at hi).2, fun _ a c e => h.bump i c a (by rw [e, (h.at hi).2]), fun _ c => h.put i c⟩
theorem vec_at {n f} (v : Fps) (i : Usize) (h : Has v.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back => Opens n f i.val x fun y => (back y).val ⦄ := by
  have hl := h.length
  step as ⟨x, back, hx, hb⟩
  simp only [hx, hb, alloc.vec.Vec.set_val_eq]
  exact opens_of h (by omega)
theorem slice_at {n f} (v : Slice Fp) (i : Usize) (h : Has v.val n f) (hi : i.val < n) :
    Slice.index_mut_usize v i ⦃ x back => Opens n f i.val x fun y => (back y).val ⦄ := by
  have hl := h.length
  step as ⟨x, back, hx, hb⟩
  simp only [hx, hb, Slice.set_val_eq]
  exact opens_of h (by omega)
theorem slice_get {n f} (v : Slice Fp) (i : Usize) (h : Has v.val n f) (hi : i.val < n) :
    Slice.index_usize v i ⦃ x => Canon x ∧ fp x = f i.val ⦄ := by
  have hl := h.length
  step as ⟨x, hx⟩
  rw [hx]; exact h.at (by omega)
theorem vec_get {n f} (v : Fps) (i : Usize) (h : Has v.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index_usize v i ⦃ x => Canon x ∧ fp x = f i.val ⦄ := by
  have hl := h.length
  step as ⟨x, hx⟩
  rw [hx]; exact h.at (by omega)
theorem array_get {N : Usize} {f} (v : Std.Array Fp N) (i : Usize) (h : Has v.val N.val f) (hi : i.val < N.val) :
    Array.index_usize v i ⦃ x => Canon x ∧ fp x = f i.val ⦄ := by
  have hl := h.length
  step as ⟨x, hx⟩
  rw [hx]; exact h.at (by omega)
theorem zeros_spec (n : Usize) : alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone glaze_proof.field.Fp.ZERO n ⦃ v => Has v.val n.val 0 ⦄ := by
  step as ⟨v, hv⟩
  · rfl
  · rw [hv]; exact Has.zeros _

/-! ## Products by pair and column -/

/-- The two places whose product has the weight number k. -/
def spot (pairs : List (ℕ × ℕ)) (k : ℕ) : ℕ × ℕ := (17 * pairs[k / 17]!.1 + k % 17, 17 * pairs[k / 17]!.2 + k % 17)
theorem quad_eq (pairs : List (ℕ × ℕ)) (h : ℕ × ℕ → F) :
    (pairs.flatMap fun r => (List.range 17).map fun c => h (17 * r.1 + c, 17 * r.2 + c)) = (List.range (17 * pairs.length)).map (h ∘ spot pairs) := by
  induction pairs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_add, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun k m => ?_
      have : k / 17 < l.length := by have := List.mem_range.1 m; omega
      simp [spot, List.getElem?_append_left this]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_one]
      refine List.map_congr_left fun c m => ?_
      have hc := List.mem_range.1 m
      have e1 : (17 * l.length + c) / 17 = l.length := by omega
      have e2 : (17 * l.length + c) % 17 = c := by omega
      simp [spot, e1, e2]
theorem spot_inj {pairs : List (ℕ × ℕ)} (d : pairs.Nodup) {j k : ℕ} (hj : j < 17 * pairs.length) (hk : k < 17 * pairs.length)
    (e : spot pairs j = spot pairs k) : j = k := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have a : j / 17 < pairs.length := by omega
  have b : k / 17 < pairs.length := by omega
  have : pairs[j / 17] = pairs[k / 17] := by
    rw [getElem!_pos pairs _ a, getElem!_pos pairs _ b] at e1 e2
    exact Prod.ext (by omega) (by omega)
  have := (d.getElem_inj_iff).1 this
  omega
/-- A mutable read of the weight of the product at the places p. -/
theorem quad_at {pairs : List (ℕ × ℕ)} (d : pairs.Nodup) {H : ℕ × ℕ → F} (v : Fps) (k : Usize) (h : Has v.val (17 * pairs.length) (H ∘ spot pairs))
    (hk : k.val < 17 * pairs.length) (p : ℕ × ℕ) (hp : spot pairs k.val = p) :
    alloc.vec.Vec.index_mut_usize v k ⦃ x back => Canon x ∧ ∀ y a, Canon y → fp y = fp x + a →
      Has (back y).val (17 * pairs.length) ((H + a • Pi.single p 1) ∘ spot pairs) ⦄ := by
  refine spec_mono (vec_at v k h hk) ?_
  rintro ⟨x, back⟩ ⟨c, -, b, -⟩
  refine ⟨c, fun y a cy e => (b y a cy e).congr fun j hj => ?_⟩
  by_cases e' : j = k.val
  · subst e'; simp [hp]
  · have : spot pairs j ≠ p := fun q => e' (spot_inj d hj hk (q.trans hp.symm))
    simp [e', this]
/-- The weights of a sum, part by part. -/
structure Parts (lin quad : List Fp) (t : Fp) (rows : ℕ) (pairs : List (ℕ × ℕ)) (g : Law) : Prop where
  (lin : Has lin (17 * rows) g.1) (quad : Has quad (17 * pairs.length) (g.2.1 ∘ spot pairs)) (canon : Canon t) (target : fp t = -g.2.2)
theorem sumIs_iff {x : argument.Sum} {g rows pairs} : SumIs x g rows pairs ↔ Parts x.lin.val x.quad.val x.target rows pairs g :=
  ⟨fun h => ⟨h.lin, by have := h.quad; rwa [quad_eq] at this, h.target.1, h.target.2⟩,
    fun h => ⟨h.lin, by rw [quad_eq]; exact h.quad, h.canon, h.target⟩⟩

end Refine.GlazeJoined.Rel
