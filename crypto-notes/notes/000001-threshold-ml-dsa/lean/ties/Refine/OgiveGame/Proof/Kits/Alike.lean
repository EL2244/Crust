import Refine.OgiveGame.Proof.Kits.Fast
/-! # The copy follows the program -/
namespace Refine.Ogive.Play.Kit
open Program Circ
open Circ.Fast (force_eq)

/-- One step of Program.bits, where G lists the gates. -/
def stepBit (G : List ℕ) (e : ℕ) (rand gate : ℕ → Bool) (v : List Bool) : Op → Bool
  | .rand f => rand f | .one => e = 0 | .only x h => h = e && v[x]! | .sum x => x.foldl (fun s y => s ^^ v[y]!) false
  | .dot _ => gate (G.idxOf v.length)
def bitsOn (G : List ℕ) (e : ℕ) (rand gate : ℕ → Bool) (ops : List Op) : List Bool := ops.foldl (fun v op => v ++ [stepBit G e rand gate v op]) []
theorem bits_eq (c : Program) (e rand gate) : c.bits e rand gate = bitsOn c.gates e rand gate c.ops := by
  unfold Program.bits bitsOn; congr 1
theorem bitsOn_length (G e rand gate) (ops : List Op) : (bitsOn G e rand gate ops).length = ops.length := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simp only [bitsOn, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append] at ih ⊢; rw [ih]; rfl
theorem snoc_at {α : Type} [Inhabited α] (l : List α) (x : α) (i : ℕ) : (l ++ [x])[i]! = if i = l.length then x else l[i]! := by
  split <;> rename_i e
  · rw [e, snoc_last]
  · rcases Nat.lt_or_gt_of_ne e with k | k
    · exact snoc_left _ _ k
    · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg l i (by omega)]
def factors : Op → List (ℕ × ℕ) | .dot x => x | _ => []
structure Tallies (c : Program) (t : Tally) : Prop where
  sizes : c.ops.length = t.size ∧ c.layer.length = t.size ∧ c.rands = t.rands ∧ c.gates.length = t.gates
  layer : (fun i : ℕ => c.layer[i]!) = t.layer
  outputs : c.masks = t.masks ∧ c.verdicts = t.verdicts
  gates : ∀ w ∈ c.gates, w < t.size
  dots : (c.gates.map fun w => (factors c.ops[w]!, c.layer[w]!)) = t.dots.reverse
  form : t.rands ≤ 255 → t.gates ≤ 768 → ∀ more, ∀ e < 3, ∀ (rand gate : ℕ → Bool) (i : ℕ),
    bit (bitsOn (c.gates ++ more) e rand gate c.ops)[i]! = val (atom rand gate) e (t.form i)
def Alike {α : Type} (m : Make α) (f : Fast α) : Prop := ∀ c t, Tallies c t → (m c).1 = (f t).1 ∧ Tallies (m c).2 (f t).2
namespace Alike
variable {α β : Type}
theorem pure' (a : α) : Alike (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩
theorem bind' {m : Make α} {f : Fast α} {k : α → Make β} {j : α → Fast β} (h : Alike m f) (h' : ∀ a, Alike (k a) (j a)) :
    Alike (m >>= k) (f >>= j) := fun c t e => by
  obtain ⟨e1, e2⟩ := h c t e
  have := h' (m c).1 _ _ e2
  rw [show (m >>= k) c = k (m c).1 (m c).2 from rfl, show (f >>= j) t = j (f t).1 (f t).2 from rfl, ← e1]
  exact this
theorem fold {k : α → ℕ → Make α} {j : α → ℕ → Fast α} (h : ∀ a i, Alike (k a i) (j a i)) (l : List ℕ) (a : α) :
    Alike (l.foldlM k a) (l.foldlM j a) := by
  induction l generalizing a with
  | nil => exact pure' a
  | cons x l ih => exact bind' (h a x) ih
theorem ite' (p : Prop) [Decidable p] {a b : Make α} {c d : Fast α} (h : Alike a c) (k : Alike b d) :
    Alike (if p then a else b) (if p then c else d) := by split <;> assumption
theorem step {c : Program} {t : Tally} (h : Tallies c t) (op : Op) (l u r : ℕ) (g : List ℕ) (d) (hg : g = [] ∨ g = [t.size])
    (hd : g.map (fun _ => (factors op, l)) = (d l).reverse)
    (hu : t.rands + r ≤ 255 → t.gates + g.length ≤ 768 → ∀ more, ∀ e < 3, ∀ rand gate : ℕ → Bool,
      bit (stepBit (c.gates ++ g ++ more) e rand gate (bitsOn (c.gates ++ g ++ more) e rand gate c.ops) op) = val (atom rand gate) e u) :
    c.ops.length = (Fast.put l u r g.length d t).1 ∧
      Tallies ⟨c.ops ++ [op], c.layer ++ [l], c.rands + r, c.gates ++ g, c.masks, c.verdicts⟩ (Fast.put l u r g.length d t).2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  simp only [Fast.put, force_eq]
  refine ⟨h1, ⟨by simp [h1], by simp [h2], by rw [h3], by simp [h4]⟩, funext fun i => ?_, h6, fun w hw => ?_, ?_, fun a b more e he rand gate i => ?_⟩
  · rw [snoc_at, h2, ← h5]
  · rcases List.mem_append.1 hw with k | k
    · exact (h7 w k).trans (Nat.lt_succ_self _)
    · rcases hg with rfl | rfl <;> simp at k ⊢; omega
  · rw [List.map_append, List.reverse_append, ← h8, ← hd]
    congr 1
    · exact List.map_congr_left fun w k => by rw [snoc_left _ _ (h1 ▸ h7 w k), snoc_left _ _ (h2 ▸ h7 w k)]
    · rcases hg with rfl | rfl
      · rfl
      · simp only [List.map_cons, List.map_nil]; rw [snoc_at, snoc_at, if_pos h1.symm, if_pos h2.symm]
  · have old := h9 (le_of_add_le_left a) (le_of_add_le_left b) (g ++ more) e he rand gate i
    rw [← List.append_assoc] at old
    show bit (bitsOn _ e rand gate (c.ops ++ [op]))[i]! = val _ e (if i = t.size then u else t.form i)
    rw [bitsOn, List.foldl_append, List.foldl_cons, List.foldl_nil, ← bitsOn, snoc_at, bitsOn_length, h1]
    split
    · exact hu a b more e he rand gate
    · exact old
theorem plain {c : Program} {t : Tally} (h : Tallies c t) (op : Op) (l u r : ℕ)
    (hu : t.rands + r ≤ 255 → t.gates ≤ 768 → ∀ G e rand gate, e < 3 → (∀ i : ℕ, bit (bitsOn G e rand gate c.ops)[i]! = val (atom rand gate) e (t.form i)) →
      bit (stepBit G e rand gate (bitsOn G e rand gate c.ops) op) = val (atom rand gate) e u) :
    c.ops.length = (Fast.put l u r 0 (fun _ => []) t).1 ∧
      Tallies ⟨c.ops ++ [op], c.layer ++ [l], c.rands + r, c.gates, c.masks, c.verdicts⟩ (Fast.put l u r 0 (fun _ => []) t).2 := by
  have := step h op l u r [] (fun _ => []) (.inl rfl) rfl fun a b more e he rand gate =>
    hu a b _ e rand gate he (by rw [List.append_nil]; exact h.form (by omega) b more e he rand gate)
  rwa [List.append_nil] at this
theorem one : Alike (Make.wire .one 0) Fast.one := fun _ _ h => plain h .one 0 1 0 fun _ _ _ _ _ _ _ _ => by
  rw [val_one, atom, if_pos rfl, Bool.and_true]; rfl
theorem sole (x k : ℕ) : Alike (Make.wire (.only x k) 0) (Fast.sole x k) := fun _ _ h => plain h _ 0 _ 0 fun _ _ _ e _ _ _ old => by
  rw [val_part, ← old, stepBit]
  by_cases q : k = e <;> simp [q, bit]
theorem rand : Alike Make.rand Fast.rand := fun c t h => plain h (.rand c.rands) 0 _ 1 fun a _ _ _ _ _ he _ => by
  rw [val_rand _ _ he (by omega), ← h.sizes.2.2.1]; rfl
theorem sum (x : List ℕ) : Alike (Make.sum x) (Fast.sum x) := fun c t h => by
  have := plain h (.sum x) ((x.map t.layer).foldl max 0) ((x.map t.form).foldl (· ^^^ ·) 0) 0 fun _ _ G e rand gate _ old => by
    have (s : Bool) (u : ℕ) (k : bit s = val (atom rand gate) e u) : bit (x.foldl (fun s y => s ^^ (bitsOn G e rand gate c.ops)[y]!) s) =
        val (atom rand gate) e ((x.map t.form).foldl (· ^^^ ·) u) := by
      induction x generalizing s u with
      | nil => exact k
      | cons y x ih => exact ih _ _ (by rw [bit_xor, val_xor, k, old])
    exact this false 0 (val_zero _).symm
  unfold Fast.sum
  rw [← h.layer] at this ⊢
  exact this
theorem dot (x : List (ℕ × ℕ)) : Alike (Make.dot x) (Fast.dot x) := fun c t h => by
  have := step h (.dot x) (((x.flatMap fun y => [y.1, y.2]).map t.layer).foldl max 0 + 1) (spread (256 + t.gates)) 0 [t.size] (fun l => [(x, l)])
    (.inr rfl) rfl fun _ b more e he rand gate => by
      have no : t.size ∉ c.gates := fun k => Nat.lt_irrefl _ (h.gates _ k)
      rw [val_gate _ _ he (by simpa using b), stepBit, bitsOn_length, h.sizes.1, List.append_assoc, List.idxOf_append_of_notMem no, h.sizes.2.2.2]
      simp
  unfold Fast.dot
  rw [← h.layer, ← h.sizes.1] at this
  rw [← h.layer]
  exact this
theorem masks (r : List ℕ) : Alike (modify fun c => { c with masks := r }) (Fast.masks r) := fun _ _ h =>
  ⟨rfl, h.sizes, h.layer, ⟨rfl, h.outputs.2⟩, h.gates, h.dots, h.form⟩
theorem verdicts (b : ℕ) : Alike (modify fun c => { c with verdicts := c.verdicts ++ [b] }) (Fast.verdict b) := fun _ _ h =>
  ⟨rfl, h.sizes, h.layer, ⟨h.outputs.1, congrArg (· ++ [b]) h.outputs.2⟩, h.gates, h.dots, h.form⟩
theorem each (a b : ℕ) {k : ℕ → Make α} {j : ℕ → Fast α} (h : ∀ i, Alike (k i) (j i)) : Alike (Make.each a b k) (Fast.each a b j) :=
  fold (fun _ i => bind' (h i) fun _ => pure' _) _ _
theorem prefixes (n : ℕ) : Alike (Make.prefixes n) (Fast.prefixes n) :=
  bind' rand fun _ => fold (fun _ _ => bind' rand fun _ => bind' (dot _) fun _ => pure' _) _ _
theorem mono (x : List ℕ) : Alike (Make.mono x) (Fast.mono x) :=
  fold (fun _ _ => ite' _ (bind' (pure' _) fun _ => pure' _) (bind' (dot _) fun _ => pure' _)) _ _
theorem table (m : List ℕ) (f : ℕ → Bool) : Alike (Make.table m f) (Fast.table m f) := sum _
theorem add (x y : List ℕ) (out : Bool) : Alike (Make.add x y out) (Fast.add x y out) :=
  bind' (sum _) fun _ => bind' (dot _) fun _ => fold (fun ⟨_, _⟩ _ => bind' (sum _) fun _ => ite' _
    (bind' (sum _) fun _ => bind' (sum _) fun _ => bind' (dot _) fun _ => bind' (sum _) fun _ => pure' _) (pure' _)) _ _
theorem block (m thr : List ℕ) (k : ℕ) : Alike (Make.block m thr k) (Fast.block m thr k) :=
  bind' (prefixes _) fun _ => bind' (each _ _ fun _ => bind' (sum _) fun _ => bind' (table _ _) fun _ => pure' _) fun _ =>
    bind' (dot _) fun _ => pure' _
theorem keep (m thr : List ℕ) : Alike (Make.keep m thr) (Fast.keep m thr) :=
  bind' (each _ _ (block m thr)) fun _ => bind' (fold (fun _ _ => bind' (dot _) fun _ => pure' _) _ _) fun _ => bind' (dot _) fun _ => sum _
theorem low (g : ℕ) : Alike (Make.low g) (Fast.low g) :=
  bind' (each _ _ fun _ => rand) fun _ => bind' (mono _) fun _ => bind' (keep _ _) fun _ => each _ _ fun _ =>
    bind' (table _ _) fun _ => bind' (sum _) fun _ => bind' (dot _) fun _ => sum _
theorem number (g nb a : ℕ) : Alike (Make.number g nb a) (Fast.number g nb a) :=
  bind' (low _) fun _ => bind' (prefixes _) fun _ => bind' (each _ _ fun _ => bind' (dot _) fun _ => sum _) fun _ =>
    bind' (each _ _ fun _ => sum _) fun _ => bind' (each _ _ fun _ => sum _) fun _ => pure' _
theorem masked (nb : ℕ) : Alike (Make.masked nb) (Fast.masked nb) :=
  bind' (each _ _ fun _ => rand) fun _ => bind' (masks _) fun _ => bind' (each _ _ fun _ => bind' (sole _ _) fun _ => bind' (sole _ _) fun _ =>
    bind' (sole _ _) fun _ => bind' (sum _) fun _ => bind' (sum _) fun _ => bind' (dot _) fun _ => sum _) fun _ =>
    bind' (add _ _ _) fun _ => pure' _
theorem tables (m : List ℕ) (f : ℕ → ℕ → Bool) : Alike (Make.tables m f) (Fast.tables m f) := each _ _ fun _ => table _ _
theorem kit (g nb a : ℕ) : Alike (Make.kit g nb a) (Fast.kit g nb a) :=
  bind' one fun _ => bind' (number _ _ _) fun _ => bind' (masked _) fun _ => bind' (add _ _ _) fun ⟨_, _⟩ =>
    bind' (mono _) fun _ => bind' (mono _) fun _ => bind' (mono _) fun _ => bind' (mono _) fun _ =>
    bind' (tables _ _) fun _ => bind' (tables _ _) fun _ => bind' (tables _ _) fun _ => bind' (tables _ _) fun _ =>
    bind' (tables _ _) fun _ => bind' (tables _ _) fun _ =>
    bind' (each _ _ fun _ => bind' (dot _) fun _ => bind' (sum _) fun _ => verdicts _) fun _ => pure' _
end Alike
def start : Tally := ⟨0, fun _ => 0, fun _ => 0, 0, 0, [], [], []⟩
theorem tallies (g nb a : ℕ) : Tallies (Make.kit g nb a ⟨[], [], 0, [], [], []⟩).2 (Fast.kit g nb a start).2 :=
  (Alike.kit g nb a _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, by simp, rfl, fun _ _ _ _ _ _ _ _ => by rw [show start.form _ = 0 from rfl, val_zero]; rfl⟩).2
end Refine.Ogive.Play.Kit
