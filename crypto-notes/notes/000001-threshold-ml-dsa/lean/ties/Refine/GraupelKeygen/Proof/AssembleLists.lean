import Refine.GraupelKeygen.Proof.Rounds
/-! # Lists of forms and vectors, by place -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Assemble
omit X

def formAt (fs : List Form) (j : ℕ) : Form := fs.getD j ⟨0, 0, 0⟩
theorem formAt_eq {fs : List Form} {j} (h : j < fs.length) : formAt fs j = fs[j] := List.getD_eq_getElem _ _ h
theorem formAt_mem {fs : List Form} {j} (h : j < fs.length) : formAt fs j ∈ fs := formAt_eq h ▸ List.getElem_mem h
theorem len_take_succ (fs : List Form) (j : ℕ) : len (fs.take (j + 1)) = len (fs.take j) + (formAt fs j).len := by
  by_cases h : j < fs.length
  · rw [List.take_succ_eq_append_getElem h, len_append, formAt_eq h]; simp
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), formAt, List.getD_eq_default _ _ (by omega)]
    simp [Form.len]
theorem len_take_le (fs : List Form) (j : ℕ) : len (fs.take j) ≤ len fs := by
  conv_rhs => rw [← List.take_append_drop j fs, len_append]
  omega
theorem read_length (fs : List Form) (y) : (read fs y).length = fs.length := by simp [read]
theorem read_getD {fs : List Form} (y) {j} (h : j < fs.length) :
    (read fs y).getD j [] = (formAt fs j).read ((y.drop (len (fs.take j))).take (formAt fs j).len) := by
  have := cut_getD (fs.map Form.len) y j
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h), ← List.map_take] at this
  rw [List.getD_eq_getElem _ _ (by rwa [read_length]), formAt_eq h]
  simp only [read, List.getElem_zipWith, this, List.getElem_map, len]
theorem read_take (fs : List Form) (y) {c} (h : len fs ≤ c) : read fs (y.take c) = read fs y := by
  rw [read, cut_take _ _ h, read]
theorem write_range : ∀ (fs : List Form) (vs : List (List ℕ)), vs.length = fs.length →
    write fs vs = (List.range fs.length).flatMap fun j => Wire.pack (formAt fs j).bits (vs.getD j [])
  | [], _, _ => by simp [write]
  | f :: fs, v :: vs, h => by
    have := write_range fs vs (by simpa using h)
    rw [write] at this
    simp [write, List.range_succ_eq_map, List.flatMap_map, formAt, this]
theorem unpack_lt {b c y x} (h : x ∈ Wire.unpack b c y) : x < 2 ^ b := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
  exact Nat.mod_lt _ (by positivity)
theorem read_count (f : Form) (y) : (f.read y).length = f.count := by simp [Form.read, Wire.unpack]
theorem zip3_length {α β γ δ : Type} (g : α → β → γ → δ) : ∀ (a : List α) (b : List β) (c : List γ), b.length = a.length →
    c.length = a.length → (List.zipWith3 g a b c).length = a.length
  | [], _, _, _, _ => by simp [List.zipWith3]
  | _ :: a, _ :: b, _ :: c, h, h' => by simp [List.zipWith3, zip3_length g a b c (by simpa using h) (by simpa using h')]
theorem zip3_getD {α β γ δ : Type} (g : α → β → γ → δ) (x y z w) : ∀ (a : List α) (b : List β) (c : List γ) (j : ℕ),
    j < a.length → j < b.length → j < c.length → (List.zipWith3 g a b c).getD j w = g (a.getD j x) (b.getD j y) (c.getD j z)
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => by simp [List.zipWith3]
  | _ :: a, _ :: b, _ :: c, j + 1, h, h', h'' => by
    simpa [List.zipWith3] using zip3_getD g x y z w a b c j (by simpa using h) (by simpa using h') (by simpa using h'')
theorem forall₂_getD {α β : Type} {R : α → β → Prop} {a b} (h : List.Forall₂ R a b) (x y) {j} (hj : j < a.length) :
    R (a.getD j x) (b.getD j y) := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hl ▸ hj)]
  exact List.Forall₂.get h hj (hl ▸ hj)
theorem forall₂_of_getD {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (x y) (hl : a.length = b.length)
    (h : ∀ j < a.length, R (a.getD j x) (b.getD j y)) : List.Forall₂ R a b :=
  List.forall₂_of_length_eq_of_get hl fun j h1 h2 => by
    have := h j h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
/-- Piece i of lists of one length. -/
theorem flatten_piece {c : ℕ} : ∀ (l : List (List ℕ)) (i : ℕ), (∀ v ∈ l, v.length = c) → i < l.length →
    (l.flatten.drop (i * c)).take c = l.getD i [] ∧ i * c + c ≤ l.flatten.length
  | v :: l, 0, h, _ => by simp [← h v (by simp)]
  | v :: l, i + 1, h, hi => by
    have hv := h v (by simp)
    have := flatten_piece l i (fun v hv => h v (by simp [hv])) (by simpa using hi)
    rw [List.flatten_cons, show (i + 1) * c = v.length + i * c by rw [hv]; ring, ← List.drop_drop, List.drop_left, this.1]
    simp only [List.length_append]
    exact ⟨by simp, by omega⟩
theorem shape_mem {s} (h : s ∈ shapes) : ∃ r < 72, shape r = s := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h
  exact ⟨r, shapes_length ▸ hr, List.getD_eq_getElem _ _ hr⟩
theorem upload_form : ∀ f ∈ ofUploaders 24, 2 ^ 22 < f.modulus ∧ f.modulus < 2 ^ 30 ∧ f.bits = bitsOf f.modulus ∧ f.count ≤ 61440 := by
  intro f hf
  rcases List.mem_append.1 (show f ∈ limbForms ++ [.mod q 1536] from hf) with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨r, hr, rfl⟩ := shape_mem hs
    obtain ⟨-, -, -, h1, h2, -⟩ := shape_fine r hr
    have := chain_fine p (List.mem_cons_of_mem _ (h1 p hp))
    exact ⟨this.2.1, this.2.2, rfl, by simp only [Form.mod, h2]; split <;> omega⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨by decide, by decide, rfl, by decide⟩
theorem uploads_summed (T : ℕ) : (ofUploaders 24).map (·.summed T) = ofUploaders 24 := by
  conv_rhs => rw [← List.map_id (ofUploaders 24)]
  refine List.map_congr_left fun f hf => ?_
  have := (upload_form f hf).1
  simp only [Form.summed, id]
  rw [if_neg (by omega)]; rfl
theorem uploads_length : (ofUploaders 24).length = 1397 := by
  show (limbForms ++ [_]).length = _
  simp [limbForms_size.1]
theorem zipIdx_shapes {α : Type} (F : Shape → ℕ → List α) :
    (shapes.zipIdx.flatMap fun (s, r) => F s r) = (List.range 72).flatMap fun r => F (shape r) r := by
  have : shapes.zipIdx = (List.range 72).map fun r => (shape r, r) :=
    List.ext_getElem (by simp [shapes_length]) fun i h1 h2 => by
      have : i < shapes.length := by simpa using h1
      simp [shape, List.getElem?_eq_getElem this]
  rw [this, List.flatMap_map]

/-! ## Points -/
def readPoint (x : Bytes) (k : ℕ) : ZQ := ofLimbs fun l => ((read (formsQ 15420) x).getD l []).getD k 0
theorem formsQ_at (n : ℕ) (l : Fin 6) : formAt (formsQ n) l = .mod (primeQ l) n := by
  rw [formAt_eq (by simp [formsQ])]; simp only [formsQ, List.getElem_ofFn]
theorem primeQ_size (l : Fin 6) : 1 < primeQ l ∧ primeQ l ≤ 2 ^ bitsOf (primeQ l) :=
  ⟨by revert l; decide, Nat.le_pow_clog (by norm_num) _⟩
theorem fits_limbBytes (x : ℕ → ZQ) : Fits (formsQ 15420) (Refine.GraupelReshare.limbBytes 15420 x) := by
  rw [limbBytes_write _ (by norm_num)]
  refine (fits_write (List.forall₂_of_length_eq_of_get (by simp [formsQ, limbsQ]) fun j h1 h2 => ?_)).1
  simp only [formsQ, limbsQ, List.get_eq_getElem, List.getElem_ofFn, Form.mod, upTo_length, true_and]
  intro y hy
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
  have h := primeQ_size ⟨j, by simpa [formsQ] using h1⟩
  have := Nat.mod_lt (x k).val (show 0 < primeQ ⟨j, by simpa [formsQ] using h1⟩ by omega)
  exact ⟨this.trans_le h.2, .inr this⟩
theorem limbBytes_readPoint {x} (h : Fits (formsQ 15420) x) : Refine.GraupelReshare.limbBytes 15420 (readPoint x) = x := by
  obtain ⟨e, hf⟩ := read_fits h
  rw [limbBytes_write _ (by norm_num)]
  refine Eq.trans (congrArg _ ?_) e
  have at' (l : Fin 6) := forall₂_getD hf ⟨0, 0, 0⟩ [] (j := l) (by simp [formsQ])
  have lt (l : Fin 6) (k : ℕ) : ((read (formsQ 15420) x).getD l []).getD k 0 < primeQ l := by
    have := at' l; have p := (primeQ_size l).1
    rw [show (formsQ 15420).getD l ⟨0, 0, 0⟩ = _ from formsQ_at _ l] at this
    by_cases c : k < ((read (formsQ 15420) x).getD l []).length
    · rw [List.getD_eq_getElem _ _ c]
      exact ((this.2 _ (List.getElem_mem c)).2.resolve_left (by simp only [Form.mod]; omega))
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  refine List.ext_getElem (by simp [limbsQ, read_length, formsQ]) fun j h1 h2 => ?_
  have hj : j < 6 := by simpa [limbsQ] using h1
  have := at' ⟨j, hj⟩
  rw [show (formsQ 15420).getD (⟨j, hj⟩ : Fin 6) ⟨0, 0, 0⟩ = _ from formsQ_at _ ⟨j, hj⟩, List.getD_eq_getElem _ _ h2] at this
  simp only [limbsQ, List.getElem_ofFn]
  refine List.ext_getElem (by rw [upTo_length, this.1]; rfl) fun k k1 k2 => ?_
  rw [upTo_getElem, readPoint, ofLimbs_val (fun l => lt l k), List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ k2]
theorem limbs_congr {n v} {x y : ℕ → ZQ} (h : Limbs n v x) (e : ∀ k < n, x k = y k) : Limbs n v y :=
  ⟨h.1, fun i hi k hk => e k hk ▸ h.2 i hi k hk⟩
end Assemble
end Refine.GraupelKeygen
