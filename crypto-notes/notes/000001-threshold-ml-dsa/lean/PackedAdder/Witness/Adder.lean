import PackedAdder.Proof.Adder

/-!
# Witnesses and controls for trees of adders

*The premises can be met.* For each number of signers, `design` is a program with three balanced
trees over all signers, at the widths of proofs/nunatak-ot.md for 17 signers in the stock form, and one output with one owner. All
signers own each output of a tree, so condition (O) asks for a gate at each of them, and each choice
of inputs has a run.

*Controls.* Condition (O) fails with an output at place 0 (`placeZero`), with
outputs from the top down (`downward`), with one number at two leaves (`sharedInput`), with two trees on
the same gates (`sharedGates`) and with a group that holds a signer from outside its node
(`widerGroup`). A gate that joins two signers only through a third does not serve these two
(`throughCheater`). The second form of the carry is false above an output that holds a pad
(`shortWithPad`).
-/

namespace PackedAdder.Witness

open PackedAdder Finset

/-! ## Programs with no cycle have runs -/

section Runs

variable {S I G : Type} [DecidableEq S] [DecidableEq I] [DecidableEq G] {m : ℕ}

/-- The wire reads gates and outputs of rank below `r` alone. -/
def Below (rg : G → ℕ) (ro : Fin m → ℕ) (w : Wire I G m) (r : ℕ) : Prop :=
  (∀ l ∈ w.gates, rg l < r) ∧ ∀ o o', (∀ k, ro k < r → o k = o' k) → w.pub o = w.pub o'

variable {rg : G → ℕ} {ro : Fin m → ℕ}

omit [DecidableEq I] [DecidableEq G] in
theorem Below.mono {w : Wire I G m} {r r' : ℕ} (h : Below rg ro w r) (hr : r ≤ r') :
    Below rg ro w r' :=
  ⟨fun l hl => (h.1 l hl).trans_le hr, fun o o' e => h.2 o o' fun k hk => e k (hk.trans_le hr)⟩

theorem Below.add {w w' : Wire I G m} {r : ℕ} (h : Below rg ro w r) (h' : Below rg ro w' r) :
    Below rg ro (w + w') r :=
  ⟨fun l hl => (Wire.gates_add hl).elim (h.1 l) (h'.1 l), fun o o' e => by
    simp only [Wire.add_pub, Pi.add_apply, h.2 o o' e, h'.2 o o' e]⟩

omit [DecidableEq I] [DecidableEq G] in
theorem below_inputs (s : Finset I) (r : ℕ) : Below rg ro (.ofInputs s : Wire I G m) r :=
  ⟨fun _ hl => absurd hl (notMem_empty _), fun _ _ _ => rfl⟩

omit [DecidableEq I] [DecidableEq G] in
theorem Below.value {w : Wire I G m} {r : ℕ} (h : Below rg ro w r) (x : I → ZMod 2)
    {g g' : G → ZMod 2} {o o' : Fin m → ZMod 2} (hg : ∀ l, rg l < r → g l = g' l)
    (ho : ∀ k, ro k < r → o k = o' k) : w.value x g o = w.value x g' o' := by
  unfold Wire.value
  rw [h.2 o o' ho, sum_congr rfl fun l hl => hg l (h.1 l hl)]

theorem below_carry {gate : ℕ → G} {short : ℕ → Option (Fin m)} (hg : ∀ j, rg (gate j) ≤ 2 * j + 1)
    (hs : ∀ j k, short j = some k → ro k ≤ 2 * j) (i : ℕ) :
    Below rg ro (carry gate short i : Wire I G m) (2 * i) ∧
      Below rg ro (base gate short i : Wire I G m) (2 * i + 1) := by
  have step : ∀ i, Below rg ro (carry gate short i : Wire I G m) (2 * i) →
      Below rg ro (base gate short i : Wire I G m) (2 * i + 1) := by
    intro i h
    unfold base
    cases hi : short i with
    | none => exact h.mono (by omega)
    | some k =>
      refine ⟨fun _ hl => absurd hl (notMem_empty _), fun o o' e => ?_⟩
      have := hs i k hi
      simp [Wire.bar, e k (by omega)]
  suffices h : Below rg ro (carry gate short i : Wire I G m) (2 * i) from ⟨h, step i h⟩
  induction i with
  | zero => exact below_inputs _ _
  | succ i ih =>
    rw [carry_succ]
    refine ((step i ih).mono (by omega)).add ⟨fun l hl => ?_, fun _ _ _ => rfl⟩
    obtain rfl : l = gate i := mem_singleton.1 hl
    have := hg i
    omega

omit [DecidableEq S] in
theorem below_sum {t : AdderTree S I G} {short : ℕ → Option (Fin m)}
    (hg : ∀ g j, t.At g j → rg g ≤ 2 * j + 1) (hs : ∀ j k, short j = some k → ro k ≤ 2 * j) (i : ℕ) :
    Below rg ro (t.sum short i) (2 * i) := by
  induction t generalizing short with
  | leaf s bit => exact below_inputs _ _
  | node gate l r ihl ihr =>
    exact ((ihl (fun g j h => hg g j (Or.inr (Or.inl h))) fun _ _ h => by cases h).add
      (ihr (fun g j h => hg g j (Or.inr (Or.inr h))) fun _ _ h => by cases h)).add
      (below_carry (fun j => hg _ j (Or.inl rfl)) hs i).1

omit [DecidableEq I] [DecidableEq G] in
/-- If each gate and output reads only gates and outputs of lower rank, each choice of inputs has a
run. -/
theorem exists_run (p : Program S I G m) (rg : G → ℕ) (ro : Fin m → ℕ)
    (hg : ∀ l, Below rg ro (p.left l) (rg l) ∧ Below rg ro (p.right l) (rg l))
    (ho : ∀ k, Below rg ro (p.out k) (ro k)) (x : I → ZMod 2) : ∃ g o, p.Run x g o := by
  let v : ℕ → (G → ZMod 2) × (Fin m → ZMod 2) := fun n => Nat.rec (0, 0)
    (fun _ u => (fun l => (p.left l).value x u.1 u.2 * (p.right l).value x u.1 u.2,
      fun k => (p.out k).value x u.1 u.2)) n
  have stable : ∀ r a b, r ≤ a → r ≤ b → (∀ l, rg l < r → (v a).1 l = (v b).1 l) ∧
      ∀ k, ro k < r → (v a).2 k = (v b).2 k := by
    intro r
    induction r with
    | zero => exact fun _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro a b ha hb
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨e1, e2⟩ := ih a b (by omega) (by omega)
      refine ⟨fun l hl => ?_, fun k hk => ?_⟩
      · exact congrArg₂ (· * ·) (((hg l).1.mono (by omega)).value x e1 e2)
          (((hg l).2.mono (by omega)).value x e1 e2)
      · exact ((ho k).mono (by omega)).value x e1 e2
  have agree : ∀ r, (∀ l, rg l < r → (v r).1 l = (v (rg l + 1)).1 l) ∧
      ∀ k, ro k < r → (v r).2 k = (v (ro k + 1)).2 k := fun r =>
    ⟨fun l hl => (stable (rg l + 1) r _ hl le_rfl).1 l (by omega),
      fun k hk => (stable (ro k + 1) r _ hk le_rfl).2 k (by omega)⟩
  refine ⟨fun l => (v (rg l + 1)).1 l, fun k => (v (ro k + 1)).2 k, fun l => ?_, fun k => ?_⟩
  · exact congrArg₂ (· * ·) ((hg l).1.value x (agree _).1 (agree _).2)
      ((hg l).2.value x (agree _).1 (agree _).2)
  · exact (ho k).value x (agree _).1 (agree _).2

end Runs

/-! ## A program for any shapes of trees -/

/-- A binary tree with a signer at each leaf. -/
inductive Shape (S : Type) where
  | leaf (signer : S)
  | node (left right : Shape S)
  deriving DecidableEq

/-- An input is a bit of a number (tree, path to the leaf, signer, place) or a pad (signer, index). -/
abbrev Input (S T : Type) := (T × List Bool × S × ℕ) ⊕ (S × ℕ)

/-- A gate is named by its tree, the path to its node, the two halves of the node and its place. -/
abbrev Gate (S T : Type) := T × List Bool × Shape S × Shape S × ℕ

section Build

variable {S T : Type} [DecidableEq S] [DecidableEq T] {m : ℕ}

instance : DecidableEq (Input S T) := inferInstance

instance : DecidableEq (Gate S T) := inferInstance

/-- The signers at the leaves. -/
def Shape.signers : Shape S → Finset S
  | .leaf s => {s}
  | .node l r => l.signers ∪ r.signers

/-- The tree of adders on a shape that stands at the path `a` of tree `τ`. -/
def label (τ : T) : List Bool → Shape S → AdderTree S (Input S T) (Gate S T)
  | a, .leaf s => .leaf s fun i => .inl (τ, a, s, i)
  | a, .node l r => .node (fun i => (τ, a, l, r, i)) (label τ (false :: a) l) (label τ (true :: a) r)

/-- The owner of an input. -/
def ownerOf : Input S T → S
  | .inl a => a.2.2.1
  | .inr a => a.1

/-- The group of a gate: the signers below its node. -/
def groupOf (g : Gate S T) : Finset S := g.2.2.1.signers ∪ g.2.2.2.1.signers

/-- Only a root, whose path is empty, takes the second form of the carry. -/
def shortAt (short : T → ℕ → Option (Fin m)) (τ : T) : List Bool → ℕ → Option (Fin m)
  | [] => short τ
  | _ :: _ => full

omit [DecidableEq T] in
theorem label_signers (τ : T) (a : List Bool) (u : Shape S) : (label τ a u).signers = u.signers := by
  induction u generalizing a with
  | leaf s => rfl
  | node l r ihl ihr => simp [label, AdderTree.signers, Shape.signers, ihl, ihr]

omit [DecidableEq T] in
theorem label_bits {τ : T} {a : List Bool} {u : Shape S} {i : ℕ} {b : Input S T}
    (h : b ∈ (label τ a u).bits i) : ∃ a' s, b = .inl (τ, a', s, i) ∧ a <:+ a' ∧ s ∈ u.signers := by
  induction u generalizing a with
  | leaf s => exact ⟨a, s, by simpa [label, AdderTree.bits] using h, List.suffix_rfl, mem_singleton_self s⟩
  | node l r ihl ihr =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a', s, e, ha, hs⟩ := ihl h
      exact ⟨a', s, e, (List.suffix_cons _ _).trans ha, mem_union_left _ hs⟩
    · obtain ⟨a', s, e, ha, hs⟩ := ihr h
      exact ⟨a', s, e, (List.suffix_cons _ _).trans ha, mem_union_right _ hs⟩

omit [DecidableEq T] in
theorem label_at {τ : T} {a : List Bool} {u : Shape S} {g : Gate S T} {j : ℕ}
    (h : (label τ a u).At g j) : g.2.2.2.2 = j ∧ groupOf g ⊆ u.signers := by
  induction u generalizing a with
  | leaf s => exact h.elim
  | node l r ihl ihr =>
    rcases h with h | h | h
    · subst h
      exact ⟨rfl, Subset.rfl⟩
    · exact ⟨(ihl h).1, (ihl h).2.trans subset_union_left⟩
    · exact ⟨(ihr h).1, (ihr h).2.trans subset_union_right⟩

omit [DecidableEq S] [DecidableEq T] in
theorem label_gates {τ : T} {a : List Bool} {u : Shape S} {n : ℕ} {g : Gate S T}
    (h : g ∈ (label τ a u).gates n) : g.1 = τ ∧ a <:+ g.2.1 := by
  induction u generalizing a with
  | leaf s => simp [label, AdderTree.gates] at h
  | node l r ihl ihr =>
    simp only [label, AdderTree.gates, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, -, rfl⟩ | h | h
    · exact ⟨rfl, List.suffix_rfl⟩
    · exact ⟨(ihl h).1, (List.suffix_cons _ _).trans (ihl h).2⟩
    · exact ⟨(ihr h).1, (List.suffix_cons _ _).trans (ihr h).2⟩

theorem paths_apart {a a' : List Bool} (h : false :: a <:+ a') (h' : true :: a <:+ a') : False := by
  have := (List.suffix_of_suffix_length_le h h' (by simp)).eq_of_length (by simp)
  simp at this

omit [DecidableEq T] in
theorem label_bits_nodup (τ : T) (a : List Bool) (u : Shape S) (i : ℕ) :
    ((label τ a u).bits i).Nodup := by
  induction u generalizing a with
  | leaf s => simp [label, AdderTree.bits]
  | node l r ihl ihr =>
    refine List.nodup_append.2 ⟨ihl _, ihr _, fun b hb b' hb' e => ?_⟩
    obtain ⟨a₁, s, rfl, h, -⟩ := label_bits hb
    obtain ⟨a₂, s', rfl, h', -⟩ := label_bits hb'
    simp only [Sum.inl.injEq, Prod.mk.injEq] at e
    exact paths_apart h (e.2.1 ▸ h')

omit [DecidableEq S] [DecidableEq T] in
theorem label_gates_nodup (τ : T) (a : List Bool) (u : Shape S) (n : ℕ) :
    ((label τ a u).gates n).Nodup := by
  induction u generalizing a with
  | leaf s => simp [label, AdderTree.gates]
  | node l r ihl ihr =>
    refine List.nodup_append.2 ⟨List.nodup_range.map fun i j e => ?_,
      List.nodup_append.2 ⟨ihl _, ihr _, fun g hg g' hg' e => ?_⟩, fun g hg g' hg' e => ?_⟩
    · simpa using e
    · exact paths_apart (label_gates hg).2 (e ▸ (label_gates hg').2)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      subst e
      rcases List.mem_append.1 hg' with h | h <;>
      · have := (label_gates h).2.length_le
        simp at this

theorem label_owners (τ : T) (a : List Bool) (u : Shape S) (short : ℕ → Option (Fin m)) (i : ℕ) :
    ((label τ a u).sum short i).owners ownerOf groupOf ⊆ u.signers := by
  intro s hs
  rcases Wire.mem_owners.1 hs with ⟨b, hb, rfl⟩ | ⟨g, hg, hs⟩
  · obtain ⟨a', s, rfl, -, h⟩ := label_bits (AdderTree.sum_inputs_sub hb)
    exact h
  · obtain ⟨j, -, h⟩ := AdderTree.sum_gates hg
    exact (label_at h).2 hs

/-- An operand of a gate: the sum bit of one half plus the wire that both operands add. -/
def operand (short : T → ℕ → Option (Fin m)) (side : Bool) (g : Gate S T) :
    Wire (Input S T) (Gate S T) m :=
  (label g.1 (side :: g.2.1) (bif side then g.2.2.2.1 else g.2.2.1)).sum full g.2.2.2.2
    + base (fun i => (g.1, g.2.1, g.2.2.1, g.2.2.2.1, i)) (shortAt short g.1 g.2.1) g.2.2.2.2

theorem operand_owners (short : T → ℕ → Option (Fin m)) (side : Bool) (g : Gate S T) :
    (operand short side g).owners ownerOf groupOf ⊆ groupOf g := by
  have half : (bif side then g.2.2.2.1 else g.2.2.1).signers ⊆ groupOf g := by
    cases side
    · exact subset_union_left
    · exact subset_union_right
  intro s hs
  rcases Wire.mem_owners.1 hs with ⟨b, hb, rfl⟩ | ⟨g', hg, hs⟩
  · rcases Wire.inputs_add hb with hb | hb
    · exact half (label_owners _ _ _ _ _ (Wire.mem_owners.2 (Or.inl ⟨b, hb, rfl⟩)))
    · simp [base_inputs] at hb
  · rcases Wire.gates_add hg with hg | hg
    · exact half (label_owners _ _ _ _ _ (Wire.mem_owners.2 (Or.inr ⟨g', hg, hs⟩)))
    · obtain ⟨j, -, rfl⟩ := base_gates hg
      exact hs

/-- The shapes, widths and outputs of a program. Output `k` adds the pads `pads k`. -/
structure Plan (S T : Type) (m : ℕ) where
  shape : T → Shape S
  width : T → ℕ
  short : T → ℕ → Option (Fin m)
  place : Fin m → Option (T × ℕ)
  pads : Fin m → Finset (S × ℕ)

namespace Plan

variable (a : Plan S T m)

/-- The trees of the plan. -/
def forest : Forest S (Input S T) (Gate S T) T m :=
  ⟨fun τ => label τ [] (a.shape τ), a.width, a.short, a.place⟩

/-- The sum of the pads of output `k`. -/
def padWire (k : Fin m) : Wire (Input S T) (Gate S T) m := .ofInputs ((a.pads k).image .inr)

/-- The program of the plan. -/
def program : Program S (Input S T) (Gate S T) m where
  owner := ownerOf
  left := operand a.short false
  right := operand a.short true
  group := groupOf
  holds g := union_subset (operand_owners _ _ g) (operand_owners _ _ g)
  out k := match a.place k with
    | none => a.padWire k
    | some (τ, i) => (label τ [] (a.shape τ)).sum (a.short τ) i + a.padWire k

theorem out_some {k : Fin m} {τ : T} {i : ℕ} (h : a.place k = some (τ, i)) :
    a.program.out k = (label τ [] (a.shape τ)).sum (a.short τ) i + a.padWire k := by
  simp only [program, h]

theorem out_none {k : Fin m} (h : a.place k = none) : a.program.out k = a.padWire k := by
  simp only [program, h]

theorem label_wired (τ : T) (b : List Bool) (u : Shape S) (n : ℕ) :
    (label τ b u).Wired a.program n (shortAt a.short τ b) := by
  induction u generalizing b with
  | leaf s => exact fun _ _ => rfl
  | node l r ihl ihr =>
    refine ⟨ihl _, ihr _, fun i _ => ⟨rfl, rfl, ?_⟩⟩
    rw [label_signers, label_signers]
    rfl

theorem wired (hs : ∀ τ i k, a.short τ i = some k → a.place k = some (τ, i) ∧ a.pads k = ∅) :
    a.forest.Wired a.program := by
  refine fun τ => ⟨a.label_wired τ [] _ _, fun i k h => ?_⟩
  obtain ⟨h1, h2⟩ := hs τ i k h
  rw [a.out_some h1, padWire, h2]
  change _ = (label τ [] (a.shape τ)).sum (a.short τ) i
  generalize (label τ [] (a.shape τ)).sum (a.short τ) i = w
  cases w
  change Wire.mk _ _ _ = Wire.mk _ _ _
  simp [Wire.ofInputs]

omit [DecidableEq T] in
theorem apart : a.forest.Apart :=
  ⟨fun _ _ _ => label_bits_nodup _ _ _ _, fun _ => label_gates_nodup _ _ _ _,
    fun _ _ hne _ h h' => hne ((label_gates h).1.symm.trans (label_gates h').1)⟩

/-- All signers of a tree own each of its outputs. -/
theorem owns {k : Fin m} {τ : T} {i : ℕ} (h : a.place k = some (τ, i)) :
    (a.shape τ).signers ⊆ a.program.owners (a.program.out k) := by
  intro s hs
  obtain ⟨b, hb, e⟩ := (a.label_wired τ [] (a.shape τ) (i + 1)).exists_bit (Nat.lt_succ_self i)
    (label_signers τ [] (a.shape τ) ▸ hs)
  refine a.program.mem_owners.2 (Or.inl ⟨b, ?_, e⟩)
  rw [a.out_some h, Wire.add_inputs, mem_symmDiff]
  refine Or.inl ⟨AdderTree.sum_inputs (label_bits_nodup _ _ _ _) hb, fun h' => ?_⟩
  obtain ⟨a', s', rfl, -⟩ := label_bits hb
  simp [padWire, Wire.ofInputs] at h'

theorem runs (hs : ∀ τ i k, a.short τ i = some k → a.place k = some (τ, i))
    (x : Input S T → ZMod 2) : ∃ g o, a.program.Run x g o := by
  let rg : Gate S T → ℕ := fun g => 2 * g.2.2.2.2 + 1
  let ro : Fin m → ℕ := fun k => ((a.place k).map fun u => 2 * u.2).getD 0
  have hro : ∀ τ j k, a.short τ j = some k → ro k ≤ 2 * j := fun τ j k h => by simp [ro, hs τ j k h]
  have hrg : ∀ τ b u g j, (label τ b u).At g j → rg g ≤ 2 * j + 1 := fun τ b u g j h => by
    simp [rg, (label_at h).1]
  have hop : ∀ side g, Below rg ro (operand a.short side g) (rg g) := by
    intro side g
    refine ((below_sum (hrg _ _ _) (fun _ _ h => by cases h) _).mono (Nat.le_succ _)).add
      (below_carry (rg := rg) (gate := fun i => (g.1, g.2.1, g.2.2.1, g.2.2.2.1, i))
        (fun _ => le_rfl) (fun j k h => ?_) _).2
    cases hb : g.2.1 with
    | nil =>
      rw [hb] at h
      exact hro _ j k h
    | cons _ _ =>
      rw [hb] at h
      cases h
  refine exists_run a.program rg ro (fun g => ⟨hop false g, hop true g⟩) (fun k => ?_) x
  cases hk : a.place k with
  | none =>
    rw [a.out_none hk]
    exact below_inputs _ _
  | some u =>
    rw [a.out_some (τ := u.1) (i := u.2) hk]
    have : ro k = 2 * u.2 := by simp [ro, hk]
    rw [this]
    exact (below_sum (hrg _ _ _) (hro _) _).add (below_inputs _ _)

end Plan

/-- The balanced tree on the signers `s lo, …, s (lo + n - 1)`. -/
def balanced (s : ℕ → S) (lo n : ℕ) : Shape S :=
  if n ≤ 1 then .leaf (s lo) else .node (balanced s lo (n / 2)) (balanced s (lo + n / 2) (n - n / 2))
termination_by n
decreasing_by all_goals omega

theorem mem_balanced (s : ℕ → S) (lo n j : ℕ) (hj : j < n) :
    s (lo + j) ∈ (balanced s lo n).signers := by
  induction n using Nat.strong_induction_on generalizing lo j with
  | _ n ih =>
    rw [balanced]
    split_ifs with h
    · obtain rfl : j = 0 := by omega
      exact mem_singleton_self _
    · by_cases hl : j < n / 2
      · exact mem_union_left _ (ih (n / 2) (by omega) lo j hl)
      · have := ih (n - n / 2) (by omega) (lo + n / 2) (j - n / 2) (by omega)
        rw [show lo + n / 2 + (j - n / 2) = lo + j by omega] at this
        exact mem_union_right _ this

omit [DecidableEq S] [DecidableEq T] in
theorem balanced_leaves (τ : T) (a : List Bool) (s : ℕ → S) (lo n i : ℕ) (hn : 0 < n) :
    ((label τ a (balanced s lo n)).bits i).length = n := by
  induction n using Nat.strong_induction_on generalizing lo a with
  | _ n ih =>
    rw [balanced]
    split_ifs with h
    · simp only [label, AdderTree.bits, List.length_singleton]
      omega
    · simp only [label, AdderTree.bits, List.length_append]
      rw [ih (n / 2) (by omega) _ _ (by omega), ih (n - n / 2) (by omega) _ _ (by omega)]
      omega

end Build

/-! ## The design's numbers -/

/-- The places of twelve outputs: the top three of tree 0, the top four of trees 1 and 2, and one
output outside the trees. -/
def designPlace : Fin 12 → Option (Fin 3 × ℕ) :=
  ![some (0, 20), some (0, 21), some (0, 22), some (1, 16), some (1, 17), some (1, 18), some (1, 19),
    some (2, 16), some (2, 17), some (2, 18), some (2, 19), none]

/-- Trees 0 and 1 take the second form of the carry above each output but the top one. -/
def designShort : Fin 3 → ℕ → Option (Fin 12)
  | 0, 20 => some 0
  | 0, 21 => some 1
  | 1, 16 => some 3
  | 1, 17 => some 4
  | 1, 18 => some 5
  | _, _ => none

/-- Three balanced trees on all `N` signers, of widths 23, 20 and 20. Each output of tree 2 adds a pad
of each signer, and the last output is an input of signer 0. -/
def designPlan (N : ℕ) [NeZero N] : Plan (Fin N) (Fin 3) 12 where
  shape _ := balanced (Fin.ofNat N) 0 N
  width := ![23, 20, 20]
  short := designShort
  place := designPlace
  pads k := if k.val < 7 then ∅ else if k.val < 11 then univ.image fun s => (s, k.val) else {(0, 11)}

theorem designShort_place {τ : Fin 3} {i : ℕ} {k : Fin 12} (h : designShort τ i = some k) :
    designPlace k = some (τ, i) ∧ k.val < 7 := by
  unfold designShort at h
  split at h <;> cases h <;> decide

theorem design_signers (N : ℕ) [NeZero N] : (balanced (Fin.ofNat N) 0 N).signers = univ := by
  refine eq_univ_of_forall fun s => ?_
  simpa using mem_balanced (Fin.ofNat N) 0 N s s.isLt

/-- **The premises of Lemma 1 can be met at the design's numbers,** for each number `N` of signers (17
and 40 among them). Each tree has `N` leaves, all signers own each of the eleven outputs of the trees,
and each choice of inputs has a run. -/
theorem design (N : ℕ) [NeZero N] :
    (designPlan N).forest.Wired (designPlan N).program ∧ (designPlan N).forest.Apart ∧
      (designPlan N).forest.Outputs (designPlan N).program 1 ∧ (designPlan N).forest.Upward ∧
      (∀ τ i, (((designPlan N).forest.tree τ).bits i).length = N) ∧
      (∀ k : Fin 12, k ≠ 11 → (designPlan N).program.owners ((designPlan N).program.out k) = univ) ∧
      ∀ x, ∃ g o, (designPlan N).program.Run x g o := by
  have hplace : ∀ k : Fin 12, match designPlace k with
      | none => k = 11
      | some (τ, i) => 1 ≤ i ∧ i < ![23, 20, 20] τ := by
    intro k
    fin_cases k <;> simp [designPlace]
  refine ⟨Plan.wired _ fun τ i k h => ?_, Plan.apart _, fun k => ?_, ?_,
    fun τ i => balanced_leaves τ [] _ 0 N i (NeZero.pos N), fun k hk => ?_,
    Plan.runs _ fun τ i k h => (designShort_place h).1⟩
  · obtain ⟨h1, h2⟩ := designShort_place h
    exact ⟨h1, if_pos h2⟩
  · have hk := hplace k
    rw [show (designPlan N).forest.place k = designPlace k from rfl]
    cases hp : designPlace k with
    | none =>
      rw [hp] at hk
      obtain rfl : k = 11 := hk
      rw [(designPlan N).out_none (k := 11) hp]
      simp [Program.owners, Wire.owners, Plan.padWire, Wire.ofInputs, designPlan]
    | some u =>
      rw [hp] at hk
      refine ⟨hk.1, hk.2, _, fun a _ => ?_, (designPlan N).out_some hp⟩
      change _ ∈ (label _ _ (balanced (Fin.ofNat N) 0 N)).signers
      rw [label_signers, design_signers]
      exact mem_univ _
  · have key : ∀ k k' : Fin 12, k < k' → ∀ u ∈ designPlace k, ∀ u' ∈ designPlace k',
        u.1 = u'.1 → u.2 < u'.2 := by decide
    exact fun k k' τ i i' hk h h' => key k k' hk (τ, i) h (τ, i') h' rfl
  · have h := hplace k
    cases hp : designPlace k with
    | none =>
      rw [hp] at h
      exact absurd h hk
    | some u =>
      refine eq_univ_of_forall fun s => (designPlan N).owns (τ := u.1) (i := u.2) hp ?_
      change s ∈ (balanced (Fin.ofNat N) 0 N).signers
      rw [design_signers]
      exact mem_univ _

/-! ## Controls -/

/-- A graph with no right ends joins no two signers. -/
theorem not_reachable {V : Type} {A B : Finset V} (h : A = ∅ ∨ B = ∅) {i j : V} (hne : i ≠ j) :
    ¬ (joins A B).Reachable i j := by
  have : joins A B = ⊥ := by
    ext a b
    rcases h with rfl | rfl <;> simp [joins]
  rw [this, SimpleGraph.reachable_bot]
  exact hne

/-- The gate at place `i`, for two places. -/
def pairGate (i : ℕ) : Fin 2 := if i = 0 then 0 else 1

/-- One adder on the numbers of the signers 0 and 1. The input `(s, i)` belongs to `s`. -/
def pairTree : AdderTree (Fin 2) (Fin 2 × ℕ) (Fin 2) :=
  .node pairGate (.leaf 0 fun i => (0, i)) (.leaf 1 fun i => (1, i))

/-- The program of this adder, with the given outputs. -/
def pairProgram {m : ℕ} (short : ℕ → Option (Fin m)) (out : Fin m → Wire (Fin 2 × ℕ) (Fin 2) m) :
    Program (Fin 2) (Fin 2 × ℕ) (Fin 2) m where
  owner := Prod.fst
  left l := .ofInputs {(0, l.val)} + base pairGate short l
  right l := .ofInputs {(1, l.val)} + base pairGate short l
  group _ := univ
  holds _ := subset_univ _
  out := out

theorem pair_wired {m : ℕ} (short : ℕ → Option (Fin m)) (out : Fin m → Wire (Fin 2 × ℕ) (Fin 2) m) :
    pairTree.Wired (pairProgram short out) 3 short := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals exact ⟨rfl, rfl, (by decide : (univ : Finset (Fin 2)) = {0} ∪ {1})⟩

theorem pair_bits (i : ℕ) : (pairTree.bits i).Nodup := by simp [pairTree, AdderTree.bits]

theorem pair_gates : (pairTree.gates 3).Nodup := by decide

/-- One tree of width 3 on this adder, with the given places of outputs. -/
def pairForest {m : ℕ} (short : ℕ → Option (Fin m)) (place : Fin m → ℕ) :
    Forest (Fin 2) (Fin 2 × ℕ) (Fin 2) Unit m :=
  ⟨fun _ => pairTree, fun _ => 3, fun _ => short, fun k => some ((), place k)⟩

theorem pair_apart {m : ℕ} (short : ℕ → Option (Fin m)) (place : Fin m → ℕ) :
    (pairForest short place).Apart :=
  ⟨fun _ i _ => pair_bits i, fun _ => pair_gates, fun _ _ h => absurd rfl h⟩

/-- The program whose output `k` is the sum bit at `place k`, with full carries. -/
def pairOpen {m : ℕ} (place : Fin m → ℕ) : Program (Fin 2) (Fin 2 × ℕ) (Fin 2) m :=
  pairProgram full fun k => pairTree.sum full (place k) + .ofInputs ∅

/-- **An output at place 0 breaks (O).** Two signers own the lowest sum bit, and it holds no gate. -/
theorem placeZero :
    (pairForest full ![0]).Wired (pairOpen ![0]) ∧ (pairForest full ![0]).Apart ∧
      (pairForest full ![0]).Outputs (pairOpen ![0]) 0 ∧ (pairForest full ![0]).Upward ∧
      ¬ (pairOpen ![0]).MeetsO univ := by
  refine ⟨fun _ => ⟨pair_wired _ _, fun _ _ h => by cases h⟩, pair_apart _ _, fun k => ?_,
    fun k k' _ _ _ h => by omega, fun h => ?_⟩
  · fin_cases k
    exact ⟨le_rfl, by decide, ∅, by simp, rfl⟩
  · obtain ⟨l, hl⟩ := h 0 (by decide)
    exact (by decide : ∀ l, l ∉ ((pairOpen ![0]).out 0).gates) l hl.summand

/-- **Outputs from the top down break (O).** If place 2 opens before place 1, the one gate under
place 1 is a summand of the earlier output. -/
theorem downward :
    (pairForest full ![2, 1]).Wired (pairOpen ![2, 1]) ∧ (pairForest full ![2, 1]).Apart ∧
      (pairForest full ![2, 1]).Outputs (pairOpen ![2, 1]) 1 ∧
      ¬ (pairOpen ![2, 1]).MeetsO univ := by
  refine ⟨fun _ => ⟨pair_wired _ _, fun _ _ h => by cases h⟩, pair_apart _ _, fun k => ?_,
    fun h => ?_⟩
  · fin_cases k <;> exact ⟨by decide, by decide, ∅, by simp, rfl⟩
  · obtain ⟨l, hl⟩ := h 1 (by decide)
    have : ∀ l ∈ ((pairOpen ![2, 1]).out 1).gates, l ∈ ((pairOpen ![2, 1]).out 0).gates := by decide
    exact (hl.fresh 0 (by decide) l (this l hl.summand)).1 rfl

/-- Two trees on the same adder. Each opens its place 1. -/
def twinForest : Forest (Fin 2) (Fin 2 × ℕ) (Fin 2) (Fin 2) 2 :=
  ⟨fun _ => pairTree, fun _ => 3, fun _ => full, fun k => some (k, 1)⟩

/-- **Trees that share gates break (O).** The first two clauses of `Apart` hold, and the gate under the
second output is a summand of the first. -/
theorem sharedGates :
    twinForest.Wired (pairOpen ![1, 1]) ∧
      (∀ τ, ∀ i < twinForest.width τ, ((twinForest.tree τ).bits i).Nodup) ∧
      (∀ τ, ((twinForest.tree τ).gates (twinForest.width τ)).Nodup) ∧
      twinForest.Outputs (pairOpen ![1, 1]) 1 ∧ twinForest.Upward ∧
      ¬ (pairOpen ![1, 1]).MeetsO univ := by
  refine ⟨fun _ => ⟨pair_wired _ _, fun _ _ h => by cases h⟩, fun _ i _ => pair_bits i,
    fun _ => pair_gates, fun k => ?_, fun k k' τ i i' hk h h' => ?_, fun h => ?_⟩
  · fin_cases k <;> exact ⟨by decide, by decide, ∅, by simp, rfl⟩
  · simp only [twinForest, Option.some.injEq, Prod.mk.injEq] at h h'
    exact absurd (h.1.trans h'.1.symm) hk.ne
  · obtain ⟨l, hl⟩ := h 1 (by decide)
    exact (hl.fresh 0 (by decide) l hl.summand).1 rfl

/-- Signer 0 puts one number on two leaves, which the gate `false` adds. The gate `true` adds the number
of signer 1. -/
def doubleTree : AdderTree (Fin 2) (Fin 2 × ℕ) Bool :=
  .node (fun _ => true) (.node (fun _ => false) (.leaf 0 fun i => (0, i)) (.leaf 0 fun i => (0, i)))
    (.leaf 1 fun i => (1, i))

/-- This tree, of width 2, with an output at place 1. -/
def doubleForest : Forest (Fin 2) (Fin 2 × ℕ) Bool Unit 1 :=
  ⟨fun _ => doubleTree, fun _ => 2, fun _ => full, fun _ => some ((), 1)⟩

/-- The program of this tree. -/
def doubleProgram : Program (Fin 2) (Fin 2 × ℕ) Bool 1 where
  owner := Prod.fst
  left
    | false => .ofInputs {(0, 0)} + .ofInputs ∅
    | true => .ofInputs {(0, 0)} + .ofInputs {(0, 0)} + .ofInputs ∅ + .ofInputs ∅
  right
    | false => .ofInputs {(0, 0)} + .ofInputs ∅
    | true => .ofInputs {(1, 0)} + .ofInputs ∅
  group
    | false => {0}
    | true => univ
  holds := by decide
  out _ := doubleTree.sum full 1 + .ofInputs ∅

/-- **One number at two leaves breaks (O).** The last two clauses of `Apart` hold. The lowest sum bit
of the left half cancels, so the gate of the root has no edge. -/
theorem sharedInput :
    doubleForest.Wired doubleProgram ∧
      (∀ τ, ((doubleForest.tree τ).gates (doubleForest.width τ)).Nodup) ∧
      (∀ τ τ', τ ≠ τ' → ((doubleForest.tree τ).gates (doubleForest.width τ)).Disjoint
        ((doubleForest.tree τ').gates (doubleForest.width τ'))) ∧
      doubleForest.Outputs doubleProgram 1 ∧ doubleForest.Upward ∧ ¬ doubleProgram.MeetsO univ := by
  refine ⟨fun _ => ⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => ?_⟩, fun _ _ => rfl,
    fun i hi => ?_⟩, fun _ _ h => by cases h⟩, by decide, fun _ _ h => absurd rfl h,
    fun k => ⟨le_rfl, by decide, ∅, by simp, rfl⟩, fun k k' _ _ _ h => by omega, fun h => ?_⟩
  · obtain rfl : i = 0 := by
      change i + 1 < 2 at hi
      omega
    exact ⟨rfl, rfl, by decide⟩
  · obtain rfl : i = 0 := by
      change i + 1 < 2 at hi
      omega
    exact ⟨rfl, rfl, by decide⟩
  · obtain ⟨l, hl⟩ := h 0 (by decide)
    cases l with
    | false => exact absurd hl.within (by decide)
    | true =>
      exact not_reachable (Or.inl (by decide)) (by decide) (hl.joined 0 (by decide) 1 (by decide))

/-- The adder on the numbers of the signers 0 and 1, of width 2, among three signers. -/
def wideForest : Forest (Fin 3) (Fin 3 × ℕ) Unit Unit 1 :=
  ⟨fun _ => .node (fun _ => ()) (.leaf 0 fun i => (0, i)) (.leaf 1 fun i => (1, i)), fun _ => 2,
    fun _ => full, fun _ => some ((), 1)⟩

/-- The program of this adder, whose gate has the group `Γ` beside the signers 0 and 1. -/
def wideProgram (Γ : Finset (Fin 3)) : Program (Fin 3) (Fin 3 × ℕ) Unit 1 where
  owner := Prod.fst
  left _ := .ofInputs {(0, 0)} + .ofInputs ∅
  right _ := .ofInputs {(1, 0)} + .ofInputs ∅
  group _ := {0} ∪ {1} ∪ Γ
  holds _ := by
    revert Γ
    decide
  out _ := (wideForest.tree ()).sum full 1 + .ofInputs ∅

/-- **A group with a signer from outside the node breaks (O).** With the signers below the node as the
group all premises of Lemma 1 hold. The same program with signer 2 added to the group fails (O) for
the signers 0 and 2. -/
theorem widerGroup :
    wideForest.Wired (wideProgram ∅) ∧ wideForest.Apart ∧ wideForest.Upward ∧
      (∀ Γ, wideForest.Outputs (wideProgram Γ) 1) ∧ ¬ (wideProgram {2}).MeetsO {0, 2} := by
  refine ⟨fun _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => ?_⟩, fun _ _ h => by cases h⟩,
    ⟨fun _ i _ => by simp [wideForest, AdderTree.bits], by decide, fun _ _ h => absurd rfl h⟩,
    fun k k' _ _ _ h => by omega, fun _ _ => ⟨le_rfl, by decide, ∅, by simp, rfl⟩, fun h => ?_⟩
  · obtain rfl : i = 0 := by
      change i + 1 < 2 at hi
      omega
    exact ⟨rfl, rfl, by decide⟩
  · obtain ⟨⟨⟩, hl⟩ := h 0 (by decide)
    exact not_reachable (Or.inr (by decide)) (by decide) (hl.joined 0 (by decide) 2 (by decide))

/-- One gate, which multiplies the sum of the inputs of signers 0 and 1 by the input of signer 2, and
opens. -/
def cheaterProgram : Program (Fin 3) (Fin 3) Unit 1 where
  owner := id
  left _ := .ofInputs {0, 1}
  right _ := .ofInputs {2}
  group _ := univ
  holds _ := subset_univ _
  out _ := .ofGate ()

/-- **A gate that joins two signers through a third only.** (O) holds for all three signers and fails
for the signers 0 and 1. -/
theorem throughCheater : cheaterProgram.MeetsO univ ∧ ¬ cheaterProgram.MeetsO {0, 1} := by
  refine ⟨fun k _ => ⟨(), mem_singleton_self _, subset_univ _, fun i _ j _ => ?_,
    fun _ _ h => absurd rfl h, fun k' h => by omega⟩, fun h => ?_⟩
  · have toTwo : ∀ a, (cheaterProgram.graph () univ).Reachable a 2 := by
      intro a
      by_cases h : a = 2
      · exact h ▸ .refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨h, Or.inl (by revert a; decide)⟩)
    exact (toTwo i).trans (toTwo j).symm
  · obtain ⟨⟨⟩, hl⟩ := h 0 (by decide)
    exact not_reachable (Or.inr (by decide)) (by decide) (hl.joined 0 (by decide) 1 (by decide))

/-- The second form of the carry at place 1, on output 0. -/
def padShort (i : ℕ) : Option (Fin 1) := if i = 1 then some 0 else none

/-- The adder on two numbers, whose output at place 1 adds the input `(0, 5)` as a pad. -/
def padProgram : Program (Fin 2) (Fin 2 × ℕ) (Fin 2) 1 :=
  pairProgram padShort fun _ => pairTree.sum padShort 1 + .ofInputs {(0, 5)}

/-- **The second form is false above an output with a pad.** The tree is wired and its output is a sum
bit plus a pad. On the numbers 2 and 0 with the pad 1, the sum bit at place 2 is 1, and bit 2 of the
sum is 0. -/
theorem shortWithPad :
    pairTree.Wired padProgram 3 padShort ∧ (pairForest padShort ![1]).Apart ∧
      (pairForest padShort ![1]).Outputs padProgram 1 ∧ (pairForest padShort ![1]).Upward ∧
      ∃ x g o, padProgram.Run x g o ∧ (pairTree.sum padShort 2).value x g o = 1 ∧
        ((pairTree.total 3 x / 2 ^ 2 : ℕ) : ZMod 2) = 0 := by
  refine ⟨pair_wired _ _, pair_apart _ _, fun k => ?_, fun k k' _ _ _ h => by omega,
    fun a => if a = (0, 1) ∨ a = (0, 5) then 1 else 0, 0, 0, ⟨by decide, by decide⟩, by decide,
    by decide⟩
  fin_cases k
  exact ⟨le_rfl, by decide, {(0, 5)}, by decide, rfl⟩

end PackedAdder.Witness
