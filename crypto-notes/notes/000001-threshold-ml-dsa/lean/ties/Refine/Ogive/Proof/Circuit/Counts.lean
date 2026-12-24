import Refine.Ogive.Proof.Circuit.Steps
/-! # The gates and layers of the two programs

The kernel counts on a copy of the program that keeps numbers alone. -/
namespace Refine.Ogive.Circ
open Program

structure Tally where (size : ℕ) (layer : ℕ → ℕ) (gates top : ℕ)
abbrev Fast := StateM Tally
namespace Fast
/-- k n, with n computed first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with | 0 => k 0 | n + 1 => k (n + 1)
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl
def put (l g : ℕ) : Fast ℕ := fun t => force t.size fun n => force l fun l => force (t.gates + g) fun g => force (max t.top l) fun m =>
  (n, ⟨n + 1, fun i => if i = n then l else t.layer i, g, m⟩)
def wire (_ : Op) (l : ℕ) : Fast ℕ := put l 0
def rand : Fast ℕ := put 0 0
def sum (x : List ℕ) : Fast ℕ := fun t => put ((x.map t.layer).foldl max 0) 0 t
def dot (x : List (ℕ × ℕ)) : Fast ℕ := fun t => put (((x.flatMap fun y => [y.1, y.2]).map t.layer).foldl max 0 + 1) 1 t
def skip : Fast PUnit := pure ⟨⟩
def each {α : Type} (a b : ℕ) (f : ℕ → Fast α) : Fast (List α) :=
  (List.range' a (b - a)).foldlM (fun l j => do pure (l ++ [← f j])) []
def prefixes (n : ℕ) : Fast (List ℕ) := do
  (List.range' 1 (n - 1)).foldlM (fun p j => do let r ← rand; pure (p ++ [← dot [(p[j]!, r)]])) [0, ← rand]
def mono (x : List ℕ) : Fast (List ℕ) := (List.range' 1 (2 ^ x.length - 1)).foldlM (fun m s => do
  let u := (((Make.setBits s).take ((Make.setBits s).length / 2)).map (2 ^ ·)).sum
  pure (m ++ [← if u = 0 then pure x[(Make.setBits s).head!]! else dot [(m[u]!, m[s - u]!)]])) [0]
def table (m : List ℕ) (f : ℕ → Bool) : Fast ℕ := sum (((List.range m.length).filter (Make.anf f m.length.log2)).map (m[·]!))
def add (x y : List ℕ) (out : Bool) : Fast (List ℕ × ℕ) := do
  let s ← sum [x[0]!, y[0]!]
  (List.range' 1 (x.length - 1)).foldlM (fun (s, c) j => do
    let s := s ++ [← sum [x[j]!, y[j]!, c]]
    if j < x.length - 1 ∨ out then pure (s, ← sum [← dot [(← sum [x[j]!, c], ← sum [y[j]!, c])], c]) else pure (s, c))
    ([s], ← dot [(x[0]!, y[0]!)])
def block (m thr : List ℕ) (k : ℕ) : Fast (ℕ × ℕ) := do
  let p ← prefixes 8
  let terms ← each 0 8 fun j => do pure (← sum [p[j]!, p[j + 1]!], ← table m fun i => thr[i]!.testBit (79 - 8 * k - j))
  pure (← dot terms, p[8]!)
def keep (m thr : List ℕ) : Fast ℕ := do
  let blocks ← each 0 10 (block m thr)
  let t ← (List.range' 1 8).foldlM (fun t k => do
    pure (t ++ [(← dot [(t[k - 1]!.1, blocks[k]!.2)], blocks[k + 1]!.1)])) [(blocks[0]!.2, blocks[1]!.1)]
  sum [blocks[0]!.1, ← dot t]
def low (g : ℕ) : Fast (List ℕ) := do
  let idx ← each 0 g fun _ => rand
  let m ← mono idx
  let keep ← keep m (aliasTable g).1
  each 0 g fun b => do
    let al ← table m fun i => (aliasTable g).2[i]!.testBit b
    sum [al, ← dot [(keep, ← sum [idx[b]!, al])]]
def number (g nb a : ℕ) : Fast (List ℕ) := do
  let low ← low g
  let nc := 2 ^ (nb - g) - a
  let p ← prefixes nc
  let e ← each 0 g fun b => do sum [low[b]!, p[nc]!, ← dot [(low[b]!, p[nc]!)]]
  let hot := (← each 0 (nc - 1) fun j => sum [p[j]!, p[j + 1]!]) ++ [p[nc - 1]!]
  pure (e ++ (← each 0 (nb - g) fun b => sum (((List.range nc).filter fun j => (j + a).testBit b).map (hot[·]!))))
def masked (nb : ℕ) : Fast (List ℕ) := do
  let r ← each 0 nb fun _ => rand
  skip
  let cy ← each 0 (nb - 1) fun j => do
    let x ← wire (.only r[j]! 0) 0; let y ← wire (.only r[j]! 1) 0; let z ← wire (.only r[j]! 2) 0
    sum [← dot [(← sum [x, z], ← sum [y, z])], z]
  pure (r[0]! :: (← add (r.drop 1) cy false).1)
def tables (m : List ℕ) (f : ℕ → ℕ → Bool) : Fast (List ℕ) := each 0 m.length fun t => table m (f t)
def kit (g nb a : ℕ) : Fast Unit := do
  let _ ← wire .one 0
  let e ← number g nb a
  let src ← masked nb
  let (dst, wrap) ← add src e true
  let h := nb - nb / 2
  let fh ← mono (src.drop h); let fl ← mono (src.take h); let th ← mono (dst.drop h); let tl ← mono (dst.take h)
  let fb ← tables fh fun u x => x < u; let tb ← tables th fun u x => x < u
  let fe ← tables fh fun u x => x = u; let te ← tables th fun u x => x = u
  let fw ← tables fl fun w x => x ≤ w; let tw ← tables tl fun w x => x < w
  let _ ← each 0 (2 ^ nb) fun v => do
    let u := v / 2 ^ h; let w := v % 2 ^ h
    let _ ← sum [fb[u]!, tb[u]!, wrap, ← dot [(fe[u]!, fw[w]!), (te[u]!, tw[w]!)]]
    skip
end Fast

def Tallies (c : Program) (t : Tally) : Prop := c.ops.length = t.size ∧ c.layer.length = t.size ∧ (fun i : ℕ => c.layer[i]!) = t.layer ∧
  c.gates.length = t.gates ∧ c.layers = t.top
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
theorem step {c : Program} {t : Tally} (h : Tallies c t) (op : Op) (l r : ℕ) (g : List ℕ) :
    Tallies { c with ops := c.ops ++ [op], layer := c.layer ++ [l], rands := r, gates := c.gates ++ g } (Fast.put l g.length t).2 ∧
      (Fast.put l g.length t).1 = c.ops.length := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [Fast.put, Fast.force_eq]
  refine ⟨⟨by simp [h1], by simp [h2], funext fun i => ?_, by simp [h4], by rw [layers_snoc, h5]⟩, h1.symm⟩
  show (c.layer ++ [l])[i]! = if i = t.size then l else t.layer i
  rw [← h3, ← h2]
  split
  · rename_i e; rw [e, snoc_last]
  · rename_i e
    rcases Nat.lt_or_gt_of_ne e with k | k
    · exact snoc_left _ _ k
    · rw [getElem!_neg _ _ (by simp; omega)]
      exact (getElem!_neg c.layer i (by omega)).symm
theorem wire (op : Op) (l : ℕ) : Alike (Make.wire op l) (Fast.wire op l) := fun c t h => by
  have := step h op l c.rands []
  rw [List.append_nil] at this
  exact ⟨this.2.symm, this.1⟩
theorem rand : Alike Make.rand Fast.rand := fun c t h => by
  have := step h (.rand c.rands) 0 (c.rands + 1) []
  rw [List.append_nil] at this
  exact ⟨this.2.symm, this.1⟩
theorem sum (x : List ℕ) : Alike (Make.sum x) (Fast.sum x) := fun c t h => by
  have := step h (.sum x) ((x.map t.layer).foldl max 0) c.rands []
  rw [List.append_nil] at this
  unfold Fast.sum
  rw [← h.2.2.1] at this ⊢
  exact ⟨this.2.symm, this.1⟩
theorem dot (x : List (ℕ × ℕ)) : Alike (Make.dot x) (Fast.dot x) := fun c t h => by
  have := step h (.dot x) (((x.flatMap fun y => [y.1, y.2]).map t.layer).foldl max 0 + 1) c.rands [c.ops.length]
  unfold Fast.dot
  rw [← h.2.2.1] at this ⊢
  exact ⟨this.2.symm, this.1⟩
theorem masks (r : List ℕ) : Alike (modify fun c => { c with masks := r }) Fast.skip := fun _ _ h => ⟨rfl, h⟩
theorem verdicts (b : ℕ) : Alike (modify fun c => { c with verdicts := c.verdicts ++ [b] }) Fast.skip := fun _ _ h => ⟨rfl, h⟩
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
  bind' (each _ _ fun _ => rand) fun _ => bind' (masks _) fun _ => bind' (each _ _ fun _ => bind' (wire _ _) fun _ => bind' (wire _ _) fun _ =>
    bind' (wire _ _) fun _ => bind' (sum _) fun _ => bind' (sum _) fun _ => bind' (dot _) fun _ => sum _) fun _ =>
    bind' (add _ _ _) fun _ => pure' _
theorem tables (m : List ℕ) (f : ℕ → ℕ → Bool) : Alike (Make.tables m f) (Fast.tables m f) := each _ _ fun _ => table _ _
theorem kit (g nb a : ℕ) : Alike (Make.kit g nb a) (Fast.kit g nb a) :=
  bind' (wire _ _) fun _ => bind' (number _ _ _) fun _ => bind' (masked _) fun _ => bind' (add _ _ _) fun ⟨_, _⟩ =>
    bind' (mono _) fun _ => bind' (mono _) fun _ => bind' (mono _) fun _ => bind' (mono _) fun _ =>
    bind' (tables _ _) fun _ => bind' (tables _ _) fun _ => bind' (tables _ _) fun _ => bind' (tables _ _) fun _ =>
    bind' (tables _ _) fun _ => bind' (tables _ _) fun _ =>
    bind' (each _ _ fun _ => bind' (dot _) fun _ => bind' (sum _) fun _ => verdicts _) fun _ => pure' _
end Alike
theorem tally_three : ((Fast.kit 3 6 2 ⟨0, fun _ => 0, 0, 0⟩).2.gates, (Fast.kit 3 6 2 ⟨0, fun _ => 0, 0, 0⟩).2.top) = (199, 26) := by
  decide +kernel
theorem tally_four : ((Fast.kit 4 7 2 ⟨0, fun _ => 0, 0, 0⟩).2.gates, (Fast.kit 4 7 2 ⟨0, fun _ => 0, 0, 0⟩).2.top) = (289, 27) := by
  decide +kernel
theorem tallies (g nb a : ℕ) : ((Make.kit g nb a ⟨[], [], 0, [], [], []⟩).2.gates.length, (Make.kit g nb a ⟨[], [], 0, [], [], []⟩).2.layers) =
    ((Fast.kit g nb a ⟨0, fun _ => 0, 0, 0⟩).2.gates, (Fast.kit g nb a ⟨0, fun _ => 0, 0, 0⟩).2.top) := by
  obtain ⟨-, -, -, -, h, k⟩ := Alike.kit g nb a ⟨[], [], 0, [], [], []⟩ ⟨0, fun _ => 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [h, k]
theorem counted : Counted := fun ρ h h3 => by
  have : ∀ ρ ∈ rows, ρ.n ≠ 0 → ρ.a = 2 ∧ (ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 4 ∧ ρ.bits = 7) := by decide +kernel
  obtain ⟨a, ⟨b, c⟩ | ⟨b, c⟩⟩ := this ρ h h3 <;> rw [Row.program, a, b, c, tallies]
  · exact tally_three
  · exact tally_four
end Refine.Ogive.Circ
