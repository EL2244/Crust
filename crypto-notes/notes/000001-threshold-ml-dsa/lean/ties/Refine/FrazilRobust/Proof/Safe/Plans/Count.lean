import Refine.Frazil.Proof.Joined.Depth.Bounded
import Refine.Frazil.Proof.Tables.Sim
/-! # The circuits keep few places -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables Refine.Frazil.Tables.Proof
open frazil.tables (Value Table)
variable {C B α β ι : Type}

/-- The same gates, with a count of the kept places. -/
def counted (o : Ops (StateT C Result) B) : Ops (StateT (C × ℕ) Result) B :=
  ⟨fun l one s => (fun r => (r.1, r.2, s.2)) <$> o.sum l one s.1, fun p x s => (fun r => (r.1, r.2, s.2 + 1)) <$> o.keep p x s.1⟩
/-- x runs as y does, which counts k places at most and gives a value with P. -/
def Tally (k : ℕ) (P : α → Prop) (y : StateT (C × ℕ) Result α) (x : StateT C Result α) : Prop :=
  ∀ s r, y s = ok r → x s.1 = ok (r.1, r.2.1) ∧ r.2.2 ≤ s.2 + k ∧ P r.1
abbrev Counts (k : ℕ) (y : StateT (C × ℕ) Result α) (x : StateT C Result α) := Tally k (fun _ => True) y x
namespace Tally
variable {k k' : ℕ} {P : α → Prop} {Q : β → Prop} {y x}
theorem pure {a} (h : P a) : Tally (C := C) 0 P (pure a) (pure a) := fun s r e => by
  obtain rfl : (a, s) = r := by simpa [run_pure] using e
  exact ⟨rfl, le_rfl, h⟩
theorem mono {P' : α → Prop} (h : Tally (C := C) k P y x) (e : k ≤ k') (h' : ∀ a, P a → P' a) : Tally k' P' y x :=
  fun s r q => let ⟨a, b, d⟩ := h s r q; ⟨a, by omega, h' _ d⟩
theorem le (h : Tally (C := C) k P y x) (e : k ≤ k') : Tally k' P y x := h.mono e fun _ => id
theorem bind {g f} (h : Tally (C := C) k P y x) (h' : ∀ a, P a → Tally k' Q (g a) (f a)) : Tally (k + k') Q (y >>= g) (x >>= f) := fun s r e => by
  obtain ⟨t, e1, e2⟩ := bind_inv (x := y s) e
  obtain ⟨a, b, d⟩ := h s t e1
  obtain ⟨u, v, w⟩ := h' _ d _ _ e2
  exact ⟨by rw [run_bind, a, bind_tc_ok]; exact u, by omega, w⟩
theorem free {g f} (h : Counts (C := C) (α := α) 0 y x) (h' : ∀ a, Tally k Q (g a) (f a)) : Tally k Q (y >>= g) (x >>= f) :=
  (h.bind fun a _ => h' a).le (by omega)
theorem map (f : α → β) (h : Tally (C := C) k (fun a => Q (f a)) y x) : Tally k Q (f <$> y) (f <$> x) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ p => pure p
theorem ite {c : Prop} [Decidable c] {y' x'} (h : Tally (C := C) k P y x) (h' : Tally k P y' x') :
    Tally k P (if c then y else y') (if c then x else x') := by split <;> assumption
theorem foldlM (l : List ι) (φ : ι → ℕ) {g f} (h : ∀ i ∈ l, ∀ a : α, Counts (C := C) (φ i) (g a i) (f a i)) (a) :
    Counts (l.map φ).sum (l.foldlM g a) (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact pure trivial
  | cons i l ih => exact (h i (by simp) a).bind fun b _ => ih (fun j m => h j (by simp [m])) b
theorem each (l : List ι) {g f} (h : ∀ i, ∀ a : α, Counts (C := C) k (g a i) (f a i)) (a) : Counts (l.length * k) (l.foldlM g a) (l.foldlM f a) := by
  simpa using foldlM l (fun _ => k) (fun i _ => h i) a
theorem mapM (l : List ι) {g f} (h : ∀ i, Counts (C := C) (α := α) k (g i) (f i)) :
    Tally (l.length * k) (·.length = l.length) (l.mapM g) (l.mapM f) := by
  induction l with
  | nil => exact (pure (P := fun x : List α => x.length = 0) (a := []) rfl).le (Nat.zero_le _)
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact ((h i).bind fun _ _ => ih.bind fun _ e => pure (by simp [e])).le (by simp [Nat.succ_mul]; omega)
end Tally
variable [Inhabited B] (o : Ops (StateT C Result) B)
omit [Inhabited B] in
theorem sum_count (l one) : Counts 0 ((counted o).sum l one) (o.sum l one) := fun s r e => by
  obtain ⟨t, e1, e2⟩ := bind_inv (x := o.sum l one s.1) e
  obtain rfl : (t.1, t.2, s.2) = r := by simpa using e2
  exact ⟨e1, le_rfl, trivial⟩
omit [Inhabited B] in
theorem keep_count (p x) : Counts 1 ((counted o).keep p x) (o.keep p x) := fun s r e => by
  obtain ⟨t, e1, e2⟩ := bind_inv (x := o.keep p x s.1) e
  obtain rfl : (t.1, t.2, s.2 + 1) = r := by simpa using e2
  exact ⟨e1, le_rfl, trivial⟩
omit [Inhabited B] in
theorem total_count (l one) : Counts 0 (total (counted o) l one) (total o l one) := .ite (.pure trivial) (.map _ (sum_count o _ _))
theorem close_count (t x) : Counts 0 (close (counted o) t x) (close o t x) := .ite (.pure trivial) (.map _ (sum_count o _ _))
theorem kept_count (t) : Counts 1 (kept (counted o) t) (kept o t) := (close_count o _ _).bind fun _ _ => keep_count o _ _
theorem settle_count (t) : Counts 1 (settle (counted o) t) (settle o t) := .ite ((total_count o _ _).le (Nat.zero_le _)) (.map _ (kept_count o _))
theorem products_count (l) : Counts (2 ^ l.length) (products (counted o) l) (products o l) :=
  (Tally.each (k := 1) _ (fun _ _ => .map _ (.ite ((Tally.pure trivial).le (Nat.zero_le _)) (keep_count o _ _))) _).le (by simp)
theorem function_count (l f) : Counts 0 (function (counted o) l f) (function o l f) := total_count o _ _
theorem prefixes_count (l) : Counts (l.length - 1) (prefixes (counted o) l) (prefixes o l) :=
  ((sum_count o _ _).bind fun _ _ => Tally.each (k := 1) _ (fun _ _ => (sum_count o _ _).free fun _ => .map _ (keep_count o _ _)) _).le (by simp)
theorem rows_count (t i f) : Counts (2 ^ i.length + f.length) (rows (counted o) t i f) (rows o t i f) :=
  ((products_count o _).bind fun _ _ => (prefixes_count o _).bind fun _ _ => (Tally.mapM (k := 0) _ fun _ =>
    (Tally.each (k := 0) _ (fun _ _ => .map _ (total_count o _ _)) _).le (by simp)).mono le_rfl fun _ _ => trivial).le (by simp)
theorem group_count (T t a f b) : Counts (f.length - 1 + 1) (group (counted o) T t a f b) (group o T t a f b) := by
  refine ((prefixes_count o _).bind fun _ _ => (Tally.each (k := 0) _ (fun _ _ => ?_) _).bind fun _ _ => settle_count o _).le (by simp)
  dsimp only
  split
  · exact Tally.free (.pure trivial) fun _ => .map _ (function_count o _ _)
  · exact (sum_count o _ _).free fun _ => .map _ (function_count o _ _)
theorem keeps_count (T : Table) (w a f) : Counts T.bits.val (keeps (counted o) T w a f) (keeps o T w a f) := by
  have z := sizes_facts T.bits.val T.bits.val (Nat.clog 2 w + 1) le_rfl (by omega)
  refine .map _ ((Tally.foldlM _ id (fun i m x => .map _ ((group_count o _ _ _ _ _).le ?_)) _).le (by simp [z.2]))
  have := z.1 i m
  simp only [List.length_drop, List.length_take, id]; omega
theorem alias_count (T : Table) (φ i f) : Tally (2 ^ i.length + T.bits.val) (·.length = φ.length) («alias» (counted o) T φ i f) («alias» o T φ i f) :=
  ((products_count o _).bind fun _ _ => (keeps_count o _ _ _ _).bind fun _ _ => Tally.mapM (k := 0) _ fun _ =>
    (function_count o _ _).free fun _ => .map _ (function_count o _ _)).le (by simp)
theorem verdicts_count (T : Table) (k c i f) : Counts (2 ^ i.length + T.bits.val + 3 * 2 ^ c.length) (verdicts (counted o) T k c i f) (verdicts o T k c i f) :=
  ((alias_count o _ _ _ _).bind (k' := 3 * 2 ^ c.length) fun _ e => ((Tally.mapM (k := 1) _ (settle_count o)).bind fun _ _ => (products_count o _).bind fun _ _ =>
    (Tally.mapM (k := 0) _ fun _ => function_count o _ _).bind fun _ _ => (Tally.mapM (k := 1) _ fun _ => kept_count o _).mono le_rfl
      fun _ _ => trivial).le (by simp [e]; omega))
/-- What holds of the run with a count holds of the run with none. -/
theorem Tally.spec {k P} {y : StateT (C × ℕ) Result α} {x : StateT C Result α} (h : Tally k P y x) {c} {Q : α × C × ℕ → Prop} {R : α × C → Prop}
    (q : y (c, 0) ⦃ Q ⦄) (e : ∀ a d n, n ≤ k → Q (a, d, n) → R (a, d)) : x c ⦃ R ⦄ := by
  obtain ⟨r, u, v⟩ := spec_imp_exists q
  obtain ⟨a, b, -⟩ := h _ r u
  rw [a]
  exact .ret (e _ _ _ (by simpa using b) v)

end Refine.RobustPlans
