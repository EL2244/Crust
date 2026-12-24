import Refine.Yedoma.Proof.Clear
/-! # Runs of lanes, one after another -/
namespace Refine.Yedoma.Proof.Sorting
variable {W R γ : Type} [CommRing R] (v : W → ℕ → R)

/-- The lanes of some runs. -/
abbrev total (l : List (Run W)) : ℕ := (l.map (·.2.2)).sum

theorem joined_append (l m : List (Run W)) (x : ℕ) :
    joined v (l ++ m) x = if x < total l then joined v l x else joined v m (x - total l) := by
  induction l generalizing x with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.cons_append, joined, ih, total, List.map_cons, List.sum_cons]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem joined_one (a : Run W) {x : ℕ} (h : x < a.2.2) : joined v [a] x = v a.1 (a.2.1 + x) := by simp [joined, h]
theorem total_flatMap {l : List γ} {g : γ → List (Run W)} {T : ℕ} (h : ∀ c ∈ l, total (g c) = T) : total (l.flatMap g) = l.length * T := by
  induction l with
  | nil => simp [total]
  | cons c l ih =>
    have := h c (by simp)
    have := ih fun c hc => h c (by simp [hc])
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons] at *
    rw [Nat.succ_mul]; omega
/-- Groups of runs with T lanes each. -/
theorem joined_flatMap {l : List γ} {g : γ → List (Run W)} {T : ℕ} (h : ∀ c ∈ l, total (g c) = T) {i x : ℕ} (hi : i < l.length)
    (hx : x < T) : joined v (l.flatMap g) (i * T + x) = joined v (g l[i]) x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons c l ih =>
    rw [List.flatMap_cons, joined_append, h c (by simp)]
    cases i with
    | zero => simp [hx]
    | succ i =>
      rw [if_neg (by rw [Nat.succ_mul]; omega), show (i + 1) * T + x - T = i * T + x by rw [Nat.succ_mul]; omega]
      exact ih (fun c hc => h c (by simp [hc])) (by simpa using hi)
theorem total_map {l : List γ} {g : γ → Run W} {T : ℕ} (h : ∀ c ∈ l, (g c).2.2 = T) : total (l.map g) = l.length * T := by
  rw [List.map_eq_flatMap]; exact total_flatMap fun c hc => by simp [total, h c hc]
theorem joined_map {l : List γ} {g : γ → Run W} {T : ℕ} (h : ∀ c ∈ l, (g c).2.2 = T) {i x : ℕ} (hi : i < l.length) (hx : x < T) :
    joined v (l.map g) (i * T + x) = v (g l[i]).1 ((g l[i]).2.1 + x) := by
  rw [List.map_eq_flatMap, joined_flatMap v (fun c hc => by simp [total, h c hc]) hi hx, joined_one v _ (by rwa [h _ (by simp)])]

theorem lane_lt {i k x T : ℕ} (hi : i < k) (hx : x < T) : i * T + x < k * T := by
  have := Nat.mul_le_mul_right T (show i + 1 ≤ k from hi); rw [Nat.succ_mul] at this; omega
theorem lane_div {i x T : ℕ} (hx : x < T) : (i * T + x) / T = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
theorem lane_mod {i x T : ℕ} (hx : x < T) : (i * T + x) % T = x := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
/-- Lane o of entry (r, c) of a dot. -/
theorem dotAt_lane (a b : Side W) (z : Sizes) (m n : ℕ) {r c o : ℕ} (hc : c < z.cols) (ho : o < z.outer) :
    dotAt v a b z m n ((r * z.cols + c) * z.outer + o) =
      ∑ i ∈ Finset.range z.inner, a.at v m z.outer r i o * b.at v n z.outer c i o := by
  simp only [dotAt, lane_div ho, lane_mod ho, lane_div hc, lane_mod hc]
/-- An entry that the vector has. -/
theorem at_of (x : Side W) {n outer i b o k : ℕ} (hk : x.start + i * x.row + b * x.step = k) (h : k < n / outer) :
    x.at v n outer i b o = v x.wire (k * outer + o) := by
  simp only [Side.at, hk]
  rw [if_pos ⟨by omega, by exact_mod_cast h⟩, Int.toNat_natCast]
end Refine.Yedoma.Proof.Sorting
