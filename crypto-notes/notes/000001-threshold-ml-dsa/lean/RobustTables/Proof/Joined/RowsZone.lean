import RobustTables.Proof.Joined.RowsPlan

/-! # The check on a hand: the right vector by places of the key, and slots outside the batch -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint

section Lists
variable {K : Type} [CommRing K]
theorem getD_zero {l : List K} (h : ∀ x ∈ l, x = 0) (k : ℕ) : l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[k]?
  exacts [rfl, h _ (List.mem_of_getElem? e)]
theorem two_out {m n : ℕ} (x : Fin m → K) (y : Fin n → K) {k : ℕ} (h : m + n ≤ k) : (List.ofFn x ++ List.ofFn y).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; exact h)
theorem three_zero (m n k : ℕ) : (List.ofFn (fun _ : Fin m => (0 : K)) ++ List.ofFn (fun _ : Fin n => (0 : K)) ++ [0]).getD k 0 = 0 := by
  refine getD_zero (fun x hx => ?_) k
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
  rcases hx with (⟨_, e⟩ | ⟨_, e⟩) | e
  exacts [e.symm, e.symm, e]
/-- A vector that ends before the place n is the sum of its entries times unit vectors. -/
theorem eq_sum_unit {n : ℕ} {y : ℕ → K} (h : ∀ i, n ≤ i → y i = 0) (i : ℕ) : y i = ∑ k ∈ range n, y k * if i = k then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with c
  exacts [rfl, h i (not_lt.1 c)]
/-- A fold is linear. -/
theorem fold_sum {ι : Type} (T : Finset ι) (a : ι → K) (r : ι → ℕ → K) (ν : ℕ → K) (b B : ℕ) (z : K) (i : ℕ) :
    SeedEngine.fold ν b B (fun k => ∑ t ∈ T, a t * r t k) z i = ∑ t ∈ T, a t * SeedEngine.fold ν b B (r t) z i := by
  simp only [SeedEngine.fold, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem fold_zero {x : ℕ → K} (h : ∀ k, x k = 0) (ν : ℕ → K) (b B : ℕ) (z : K) (i : ℕ) : SeedEngine.fold ν b B x z i = 0 :=
  sum_eq_zero fun _ _ => by rw [h, mul_zero]
end Lists

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] {b : Name} (u : J.R.Sight) (v : J.Held)
omit [Fintype X.R.Slot] in
/-- The right vector of the first claim ends at the place 2,816. -/
theorem start_Y_out (s : X.R.Slot) {k : ℕ} (h : 2816 ≤ k) : (startOn b u v).Y s k = 0 := by
  simp only [startOn]
  exact two_out _ _ (by omega)
omit [Fintype X.R.Slot] in
/-- **The right vector after each level is the sum of the points of the key times their public factors.** -/
theorem folded_Y_eq (l : List ℕ) (n : ℕ) (s : X.R.Slot) (i : ℕ) :
    (foldedOn b u v l n).Y s i = ∑ k ∈ range 2816, (startOn b u v).Y s k * reach u l k n i := by
  induction n generalizing i with
  | zero => exact eq_sum_unit (fun _ h => start_Y_out u v s h) i
  | succ n ih =>
    rw [show (foldedOn b u v l (n + 1)).Y s = SeedEngine.fold (J.ι ∘ J.R.node) (l.getD n 0) (l.drop (n + 1)).prod ((foldedOn b u v l n).Y s) (J.ι (u.coin n)) from rfl,
      funext ih, fold_sum]
    rfl
omit [Fintype X.R.Slot] in
/-- No attempt of the batch lies in a slot outside its zone. -/
theorem none_outside (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) : {a ∈ (X.attempts b).toFinset | J.R.slotOf a = s} = ∅ :=
  filter_eq_empty_iff.2 fun a ha e => hs (e ▸ ((ok.layout b).2 a (List.mem_toFinset.1 ha)).1)
omit [Fintype X.R.Slot] in
theorem start_X_out (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) (k : ℕ) : (startOn b u v).X s k = 0 := by
  simp only [startOn, none_outside ok hs, sum_empty, if_neg hs]
  exact three_zero _ _ k
omit [Fintype X.R.Slot] in
theorem start_Z_out (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) : (startOn b u v).Z s = 0 := by
  simp only [startOn, none_outside ok hs, sum_empty]
omit [Fintype X.R.Slot] in
/-- **The left vector is zero in a slot outside the zone.** -/
theorem folded_X_out (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) (l : List ℕ) (n k : ℕ) : (foldedOn b u v l n).X s k = 0 := by
  induction n generalizing k with
  | zero => exact start_X_out u v ok hs k
  | succ n ih => exact fold_zero ih ..
omit [Fintype X.R.Slot] in
/-- **So is the sum, but in the slot of kept values.** -/
theorem folded_Z_out (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) (ne : s ≠ default) (l : List ℕ) (n : ℕ) : (foldedOn b u v l n).Z s = 0 := by
  induction n with
  | zero => exact start_Z_out u v ok hs
  | succ n ih => simp only [foldedOn, Triple.next, ih, if_neg ne, mul_zero, add_zero]

end RobustTables.Knots
