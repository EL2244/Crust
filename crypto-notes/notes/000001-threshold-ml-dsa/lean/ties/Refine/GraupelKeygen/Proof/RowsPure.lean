import Refine.GraupelKeygen.Proof.Rounds
/-! # Rows as lists of limbs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

omit X
theorem grid_length {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) : (upTo m fun i => upTo n (f i)).flatten.length = m * n := by
  induction m with
  | zero => simp [upTo]
  | succ m ih => rw [upTo_succ, List.flatten_concat, List.length_append, ih, upTo_length]; ring
theorem grid_get {α : Type} (d : α) {m n : ℕ} (f : ℕ → ℕ → α) {i k : ℕ} (hi : i < m) (hk : k < n) :
    (upTo m fun i => upTo n (f i)).flatten.getD (n * i + k) d = f i k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [upTo_succ, List.flatten_concat]
    by_cases c : i < m
    · rw [List.getD_append _ _ _ _ (by rw [grid_length]; nlinarith), ih c]
    · obtain rfl : i = m := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [grid_length]; nlinarith), grid_length,
        show n * i + k - i * n = k by rw [Nat.mul_comm]; omega, List.getD_eq_getElem _ _ (by simpa), upTo_getElem]
theorem grid_ext {α : Type} (d : α) {m n : ℕ} (f : ℕ → ℕ → α) {v : List α} (hl : v.length = m * n)
    (h : ∀ i < m, ∀ k < n, v.getD (n * i + k) d = f i k) : v = (upTo m fun i => upTo n (f i)).flatten := by
  refine List.ext_getElem (by rw [hl, grid_length]) fun t h1 h2 => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [hl, e] at h1
  have ht : t / n < m := by rw [Nat.div_lt_iff_lt_mul hn]; omega
  have := h _ ht _ (Nat.mod_lt t hn)
  rw [← grid_get d f ht (Nat.mod_lt t hn), Nat.div_add_mod, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this
theorem zipIdx_upTo {α β : Type} (d : α) (l : List α) (F : α × ℕ → β) : l.zipIdx.map F = upTo l.length fun i => F (l.getD i d, i) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < l.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem map_upTo' {α β : Type} (d : α) (l : List α) (F : α → β) : l.map F = upTo l.length fun i => F (l.getD i d) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < l.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem forall₂_upTo {α β : Type} (d : α) {R : α → β → Prop} (l : List α) (f : ℕ → β) (h : ∀ i < l.length, R (l.getD i d) (f i)) :
    List.Forall₂ R l (upTo l.length f) := by
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  have := h i h1
  rw [List.getD_eq_getElem _ _ h1] at this
  simpa using this

/-- 0 for the rows modulo Q, 1 for the lock rows, 2 for the others. -/
def sort : Kind → ℕ | .SigningKey | .Zero => 0 | .Lock => 1 | _ => 2
theorem shape_sort : ∀ r < 72, sort (shape r).kind = (if r < 4 then 0 else if r < 24 then 1 else 2) ∧
    (r < 4 → (shape r).primes = List.ofFn primeQ) ∧ (4 ≤ r → r < 24 → (shape r).primes.length = 8) := by decide +kernel
theorem shape_mem {r : ℕ} (hr : r < 72) : shape r ∈ shapes ∧ (24 ≤ r → shape r ∈ shapes.drop 24) := by
  have hl := shapes_length
  have h0 : r < shapes.length := by omega
  have e : shape r = shapes[r]'h0 := List.getD_eq_getElem _ _ h0
  refine ⟨e ▸ List.getElem_mem _, fun h => ?_⟩
  rw [e, List.mem_iff_getElem]
  refine ⟨r - 24, by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop]
  exact getElem_congr_idx (by omega)
theorem prime_pos {r i : ℕ} (hr : r < 72) (hi : i < (shape r).primes.length) :
    2 ^ 22 < (shape r).primes.getD i 0 ∧ (shape r).primes.getD i 0 < 2 ^ 30 := by
  have := (shape_fine r hr).2.2.2.1 _ (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ hi]
  exact (chain_fine _ (List.mem_cons_of_mem _ this)).2
theorem uniform_eq (seed : Bytes) (s : Shape) : uniform U seed s = (upTo s.primes.length fun i => upTo s.count fun k =>
    (U.half seed (Wire.ascii (label s.kind)) s.number (s.primes.getD i 0) k).val).flatten := by
  rw [uniform, List.flatMap_def, map_upTo' 0]; rfl
theorem uniform_formed (seed : Bytes) {r : ℕ} (hr : r < 72) : Formed (shape r) (uniform U seed (shape r)) := by
  rw [uniform_eq]
  refine ⟨grid_length .., fun i hi k hk => ?_⟩
  rw [grid_get 0 _ hi hk]
  have : NeZero ((shape r).primes.getD i 0) := ⟨by have := (prime_pos hr hi).1; omega⟩
  exact ZMod.val_lt _
theorem limbsQ_eq (n : ℕ) (x : ℕ → ZQ) : limbsQ n x = upTo 6 fun l => upTo n fun k => (x k).val % GraupelFhe.prime l := by
  refine List.ext_getElem (by simp [limbsQ]) fun i h1 h2 => ?_
  simp only [limbsQ, primeQ_eq, List.getElem_ofFn, upTo_getElem]
theorem limbs_flat {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : Limbs n v x) : nats v = (limbsQ n x).flatten := by
  rw [limbsQ_eq]
  refine grid_ext 0 _ (by simp [h.1]) fun i hi k hk => ?_
  have hl : n * i + k < v.length := by rw [h.1]; nlinarith
  rw [← h.2 i hi k hk, List.getD_eq_getElem _ _ (by simpa), getElem!_pos v _ hl]
  simp [nats]
/-- The limbs of a row from its flat values v, plus more. -/
def cutRow (s : Shape) (v : List ℕ) (more : ℕ → ℤ) : List (List ℕ) := upTo s.primes.length fun i => upTo s.count fun k =>
  ((v.getD (s.count * i + k) 0 + more k : ℤ) : ZMod (s.primes.getD i 0)).val
theorem formRow_small (seed ξ γ e) {s : Shape} (h : sort s.kind = 0) :
    formRow U seed ξ γ s e = limbsQ 15360 (GraupelFhe.coefficient (smallRow U seed ξ s e)) := by
  unfold formRow; cases hk : s.kind <;> simp_all [sort]
theorem formRow_lock (seed ξ γ e) {s : Shape} (h : sort s.kind = 1) :
    formRow U seed ξ γ s e = cutRow s (U.lockRow s (part ξ At.ok 15360) (part ξ (At.g + 960 * (s.number / 4)) 960)
      (part ξ (At.gok + 15360 * (s.number / 4)) 15360) (uniform U seed s)) e := by
  unfold formRow; cases hk : s.kind <;> simp_all [sort, cutRow, zipIdx_upTo 0]
theorem formRow_main (seed ξ γ e) {s : Shape} (h : sort s.kind = 2) :
    formRow U seed ξ γ s e = cutRow s (U.mainRow (part ξ 0 61440) (part ξ At.sk2 61440) (part ξ At.ok 15360) (part ξ At.s 2816)
      (upTo 128 γ) s (uniform U seed s) (upTo s.count e)) 0 := by
  unfold formRow; cases hk : s.kind <;> simp_all [sort, cutRow, zipIdx_upTo 0]
theorem cutRow_formed {s : Shape} {v : List ℕ} (h : Formed s v) : (cutRow s v 0).flatten = v := by
  refine (grid_ext 0 _ h.1 fun i hi k hk => ?_).symm
  have := h.2 i hi k hk
  simp only [Pi.zero_apply, add_zero, Int.cast_natCast]
  rw [ZMod.val_cast_of_lt this]
theorem cutRow_fine {r : ℕ} (hr : r < 72) (v more) : List.Forall₂ (fun p (w : List ℕ) => w.length = (shape r).count ∧ ∀ x ∈ w, x < p)
    (shape r).primes (cutRow (shape r) v more) := by
  refine forall₂_upTo 0 _ _ fun i hi => ⟨by simp, fun x hx => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  have : NeZero ((shape r).primes.getD i 0) := ⟨by have := (prime_pos hr hi).1; omega⟩
  exact ZMod.val_lt _
theorem formRow_fine' (seed ξ γ e) {r} (hr : r < 72) : List.Forall₂ (fun p (v : List ℕ) => v.length = (shape r).count ∧ ∀ x ∈ v, x < p)
    (shape r).primes (formRow U seed ξ γ (shape r) e) := by
  obtain ⟨h1, h2, -⟩ := shape_sort r hr
  by_cases c : r < 4
  · rw [formRow_small _ _ _ _ (by simpa [c] using h1), h2 c, limbsQ, (shape_fine r hr).2.2.2.2.1, if_pos (by omega)]
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, upTo_length, true_and]
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))
  · by_cases c' : r < 24
    · rw [formRow_lock _ _ _ _ (by simpa [c, c'] using h1)]; exact cutRow_fine hr _ _
    · rw [formRow_main _ _ _ _ (by simpa [c, c'] using h1)]; exact cutRow_fine hr _ _
theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} (F : α → List β) (G : α → List γ) :
    ∀ l : List α, (∀ a ∈ l, List.Forall₂ R (F a) (G a)) → List.Forall₂ R (l.flatMap F) (l.flatMap G)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (forall₂_flatMap F G l fun b hb => h b (by simp [hb]))
theorem formAll_eq (seed ξ γ ρ e) : formAll U seed ξ γ ρ e =
    (List.range 72).flatMap (fun r => formRow U seed ξ γ (shape r) (e r)) ++ [List.ofFn fun i => (tPart U ξ ρ i).val] := by
  rw [formAll, List.flatMap_def, zipIdx_upTo ⟨.Zero, 0, [], 0⟩, shapes_length, List.flatMap_def]; rfl
theorem limbForms_eq : limbForms = (List.range 72).flatMap fun r => (shape r).primes.map (.mod · (shape r).count) := by
  rw [limbForms, shapes_eq, upTo, List.flatMap_map]
theorem formAll_fine' (seed ξ γ ρ e) : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus)
    (ofUploaders 24) (formAll U seed ξ γ ρ e) := by
  rw [formAll_eq, ofUploaders, limbForms_eq]
  refine List.rel_append (forall₂_flatMap _ _ _ fun r hr => ?_) (.cons ⟨List.length_ofFn, fun x hx => ?_⟩ .nil)
  · rw [List.forall₂_map_left_iff]
    exact formRow_fine' _ _ _ _ (List.mem_range.1 hr)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ZMod.val_lt _
end Refine.GraupelKeygen
