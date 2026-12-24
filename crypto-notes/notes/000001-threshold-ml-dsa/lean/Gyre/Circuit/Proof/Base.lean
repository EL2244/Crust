import Gyre.Circuit.Statement
/-! # Rules for runs of circuits in the clear -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {S α β γ : Type}

instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

theorem Circ.bind_assoc (p : Circ S α) (f : α → Circ S β) (g : β → Circ S γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | ask r k ih => exact congrArg _ (funext ih)
instance : LawfulMonad (Circ S) := by
  refine LawfulMonad.mk' (Circ S) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | ask r k ih => exact congrArg (Circ.ask r) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g; exact Circ.bind_assoc x f g
theorem run_pure (a : α) : (pure a : Circ Fq α).run = ([], a) := rfl
theorem run_bind (p : Circ Fq α) (f : α → Circ Fq β) :
    (p >>= f).run = (p.run.1 ++ (f p.run.2).run.1, (f p.run.2).run.2) := by
  show (p.bind f).run = _
  induction p with
  | ret a => rfl
  | ask r k ih => simp only [Circ.bind, Circ.run, ih, List.cons_append]

theorem nth_lt [Zero α] {n : ℕ} (v : Fin n → α) {i : ℕ} (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h
theorem nth_val [Zero α] {n : ℕ} (v : Fin n → α) (i : Fin n) : nth v i = v i := dif_pos i.2
theorem nth_fun [Zero α] {n : ℕ} (f : ℕ → α) {i : ℕ} (h : i < n) : nth (fun c : Fin n => f c) i = f i := dif_pos h

/-- The true value of a gate. -/
def gate (g : Fq × Fq × Fq) : Fq := g.1 * g.2.1 - g.2.2
/-- The list that a round opens. -/
def shown (n : ℕ) (g : ℕ → Fq × Fq × Fq) (k : ℕ) (v : ℕ → Fq) : List Fq :=
  (List.range n).map (fun i => gate (g i)) ++ (List.range k).map v
/-- The same, read by position. -/
def seen (n : ℕ) (g : ℕ → Fq × Fq × Fq) (k : ℕ) (v : ℕ → Fq) (i : ℕ) : Fq := (shown n g k v).getD i 0
theorem opens_run (n : ℕ) (g : ℕ → Fq × Fq × Fq) (k : ℕ) (v : ℕ → Fq) :
    (opens n g k v).run = ([shown n g k v], seen n g k v) := by
  have h : Round.value ⟨(List.range n).map g, (List.range k).map v⟩ = shown n g k v := by
    simp only [Round.value, shown, List.map_map]; rfl
  simp only [opens, Circ.run, h]; rfl
theorem run_opens (n : ℕ) (g : ℕ → Fq × Fq × Fq) (k : ℕ) (v : ℕ → Fq) (f : (ℕ → Fq) → Circ Fq α) :
    (opens n g k v >>= f).run = (shown n g k v :: (f (seen n g k v)).run.1, (f (seen n g k v)).run.2) := by
  rw [run_bind, opens_run]; rfl
theorem seen_gate {n k i : ℕ} {g v} (h : i < n) : seen n g k v i = gate (g i) := by
  simp [seen, shown, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
theorem seen_plain {n k i : ℕ} {g v} (h : i < k) : seen n g k v (n + i) = v i := by
  simp [seen, shown, List.getD_eq_getElem?_getD, h]
theorem shown_congr {n k : ℕ} {g g' v v'} (hg : ∀ i < n, gate (g i) = gate (g' i)) (hv : ∀ i < k, v i = v' i) :
    shown n g k v = shown n g' k v' := by
  unfold shown
  congr 1
  · exact List.map_congr_left fun i hi => hg i (List.mem_range.1 hi)
  · exact List.map_congr_left fun i hi => hv i (List.mem_range.1 hi)
/-- A held product is the product. -/
theorem held_gate (x y l : Fq) : held (gate (x, y, l)) l = x * y := by simp [held, gate]
theorem const_eq (m : ℤ) : (const m : Fq) = m := by simp [const]
theorem matAct_eq (A : Mat) (v : Vec 5 Fq) : matAct A v = A.app v := rfl
theorem scaleAct_eq {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) : scaleAct c v = scale c v := rfl

theorem places_spec {n m : ℕ} {p : ℕ → Prop} {f : ℕ → ℕ} (h : places n m p = some f) :
    (∀ i < m, f i < n ∧ p (f i)) ∧ ∀ i j, i < j → j < m → f i < f j := by
  unfold places at h
  simp only at h
  split_ifs at h with hm
  obtain rfl := Option.some.inj h
  set l := (List.range n).filter fun i => decide (p i) with hl
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have : l.getD i 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    rw [hl, List.mem_filter, List.mem_range, decide_eq_true_iff] at this
    exact this
  · have hs : l.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    show l.getD i 0 < l.getD j 0
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.1 hs i j (by omega) (by omega) hij
theorem places_inj {n m : ℕ} {p : ℕ → Prop} {f : ℕ → ℕ} (h : places n m p = some f) {i j : ℕ} (hi : i < m) (hj : j < m)
    (e : f i = f j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e ((places_spec h).2 i j l hj).ne
  · exact l
  · exact absurd e ((places_spec h).2 j i l hi).ne'
theorem places_congr {n m : ℕ} {p p' : ℕ → Prop} (h : ∀ i < n, p i ↔ p' i) : places n m p = places n m p' := by
  unfold places
  rw [List.filter_congr fun i hi => decide_eq_decide.2 (h i (List.mem_range.1 hi))]
end Gyre.Circuit
