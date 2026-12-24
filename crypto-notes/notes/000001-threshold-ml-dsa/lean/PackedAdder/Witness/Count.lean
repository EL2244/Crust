import PackedAdder.Main
import PackedAdder.Witness.Adder

/-!
# Witnesses and controls for the count under condition (O)

*The premises can be met.* The sums that a product of two masked wires gives meet `Truth` in every
program in which no gate reads itself (`products`), and they do read the bits of earlier gates
(`productsRead`). The program of `design`, cut to the gates that its
outputs hold or read, has finitely many gates, none reads itself, and it meets (O) (`designCount`).

*Controls.* The count fails with an output at place 0 (`countPlaceZero`), with a gate that joins two
signers through a third only (`countThroughCheater`), with two outputs on one gate (`countTwice`)
and with a gate that reads itself (`countSelfRead`). On two views `Truth` fails (`splitBreaksTruth`).
-/

namespace PackedAdder.Witness

open PackedAdder Finset

section Products

variable {S I G W : Type} [DecidableEq S] [Fintype S] [CommRing W] {m : ℕ} (p : Program S I G m)
  (H : Finset S)

/-- The share of `h` in the mask of a wire: the masks `μ` of its inputs and its bits on the gates. -/
def share (μ : I → W) (lam : G → S → W) (w : Wire I G m) (h : S) : W :=
  ∑ a ∈ w.inputs with p.owner a = h, μ a + ∑ l ∈ w.gates, lam l h

/-- The secrets of `b_h` at the gate `l`, on bits: `u_h (∑ v_h' + y) + x v_h` for the shares `u` and `v` of
the two operands. Here `x` and `y` are the masked values plus the masks of the partners. -/
def cross (μ : I → W) (x y : G → W) (lam : G → S → W) (l : G) (h : S) : W :=
  share p μ lam (p.left l) h * (∑ h' ∈ H, share p μ lam (p.right l) h' + y l)
    + x l * share p μ lam (p.right l) h

/-- The equations of a batch on bits: the sum on a component is a value `α` that the past fixes, plus
the terms of its members. -/
noncomputable def productSystem (μ : I → W) (x y : G → W)
    (α : (l : G) → (p.graph l H).ConnectedComponent → W) (t : Fin m → S → W) : System p H W where
  σ l lam Γ := α l Γ + ∑ h ∈ members Γ, cross p H μ x y lam l h
  σ_reads l lam lam' e := by
    have key : ∀ w : Wire I G m, (∀ l' ∈ w.gates, p.Reads l l') → ∀ h,
        share p μ lam w h = share p μ lam' w h := fun w hw h =>
      congrArg _ (sum_congr rfl fun l' hl' => congrFun (e l' (hw l' hl')) h)
    funext Γ
    simp only [cross, key _ fun _ h => .single (Or.inl h), key _ fun _ h => .single (Or.inr h)]
  t := t

variable {p H}

/-- A sum over the members of a gate, component by component. -/
theorem sum_components {l : G} (f f' : S → W)
    (h : ∀ a ∈ p.group l ∩ H, ∑ b ∈ members ((p.graph l H).connectedComponentMk a), f b
      = ∑ b ∈ members ((p.graph l H).connectedComponentMk a), f' b) :
    ∑ a ∈ p.group l ∩ H, f a = ∑ a ∈ p.group l ∩ H, f' a := by
  classical
  have e : ∀ a ∈ p.group l ∩ H,
      ((p.group l ∩ H).filter fun b => (p.graph l H).connectedComponentMk b
        = (p.graph l H).connectedComponentMk a) = members ((p.graph l H).connectedComponentMk a) := by
    intro a ha
    ext b
    rw [mem_filter]
    exact ⟨fun hb => mem_members.2 hb.2, fun hb => ⟨members_subset ha hb, mem_members.1 hb⟩⟩
  rw [← sum_fiberwise_of_maps_to (g := (p.graph l H).connectedComponentMk)
      (fun a ha => mem_image_of_mem _ ha) f,
    ← sum_fiberwise_of_maps_to (g := (p.graph l H).connectedComponentMk)
      (fun a ha => mem_image_of_mem _ ha) f']
  refine sum_congr rfl fun Γ hΓ => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hΓ
  rw [e a ha, h a ha]

/-- **Products meet `Truth`.** For all masks of inputs, public values and values `α`, the sums on the
outputs are the same for all solutions of (E2), whatever values were sent. -/
theorem products [Finite G] (acyclic : ∀ l, ¬ p.Reads l l) (μ : I → W) (x y : G → W)
    (α : (l : G) → (p.graph l H).ConnectedComponent → W) :
    ∃ τ, ∀ t, (productSystem p H μ x y α t).Truth τ := by
  classical
  have wf : WellFounded fun l' l => p.Reads l l' :=
    have : IsTrans G fun l' l => p.Reads l l' := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun l' l => p.Reads l l' := ⟨acyclic⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have same : ∀ lam lam', (∀ l, (productSystem p H μ x y α 0).Gate lam l) →
      (∀ l, (productSystem p H μ x y α 0).Gate lam' l) → ∀ l, ∑ h ∈ H, lam l h = ∑ h ∈ H, lam' l h := by
    intro lam lam' h1 h2 l
    induction l using wf.induction with
    | _ l ih =>
      have wire : ∀ w : Wire I G m, (∀ l' ∈ w.gates, p.Reads l l') →
          ∑ h ∈ H, share p μ lam w h = ∑ h ∈ H, share p μ lam' w h := by
        intro w hw
        simp only [share, sum_add_distrib]
        rw [sum_comm (s := H) (t := w.gates), sum_comm (s := H) (t := w.gates),
          sum_congr rfl fun l' hl' => ih l' (hw l' hl')]
      have off : ∀ f, (∀ l, (productSystem p H μ x y α 0).Gate f l) → ∀ w : Wire I G m,
          p.owners w ⊆ p.group l → ∀ h ∉ p.group l, share p μ f w h = 0 := by
        intro f hf w hw h hh
        rw [share, sum_eq_zero, sum_eq_zero, add_zero]
        · exact fun l' hl' => (hf l').1 h fun e =>
            hh (hw (p.group_subset_owners hl' (mem_inter.1 e).1))
        · exact fun a ha => absurd (hw (p.mem_owners.2 (Or.inl ⟨a, mem_filter.1 ha⟩))) hh
      have cut : ∀ f, (∀ l, (productSystem p H μ x y α 0).Gate f l) →
          ∑ h ∈ p.group l ∩ H, (f l h - cross p H μ x y f l h)
            = ∑ h ∈ H, f l h - ((∑ h ∈ H, share p μ f (p.left l) h)
              * (∑ h ∈ H, share p μ f (p.right l) h + y l)
              + x l * ∑ h ∈ H, share p μ f (p.right l) h) := by
        intro f hf
        rw [sum_subset inter_subset_right fun h hH hh => ?_, sum_sub_distrib]
        · simp only [cross, sum_add_distrib, ← sum_mul, ← mul_sum]
        · have hg : h ∉ p.group l := fun e => hh (mem_inter.2 ⟨e, hH⟩)
          simp [cross, (hf l).1 h hh, off f hf _ (p.left_subset l) h hg,
            off f hf _ (p.right_subset l) h hg]
      have e := sum_components (p := p) (H := H) (l := l) (fun h => lam l h - cross p H μ x y lam l h)
        (fun h => lam' l h - cross p H μ x y lam' l h) fun a ha => by
          rw [sum_sub_distrib, sum_sub_distrib, (h1 l).2 a ha, (h2 l).2 a ha]
          simp [productSystem]
      rw [cut lam h1, cut lam' h2, wire _ fun _ h => .single (Or.inl h),
        wire _ fun _ h => .single (Or.inr h)] at e
      exact sub_left_injective e
  have out : ∀ f, (∀ l, (productSystem p H μ x y α 0).Gate f l) → ∀ k,
      ∑ h ∈ p.owners (p.out k) ∩ H, ∑ l ∈ (p.out k).gates, f l h
        = ∑ l ∈ (p.out k).gates, ∑ h ∈ H, f l h := by
    intro f hf k
    rw [sum_comm]
    refine sum_congr rfl fun l hl => sum_subset inter_subset_right fun h hH hh => (hf l).1 h fun e => ?_
    exact hh (mem_inter.2 ⟨p.group_subset_owners hl (mem_inter.1 e).1, hH⟩)
  by_cases hs : ∃ lam, ∀ l, (productSystem p H μ x y α 0).Gate lam l
  · obtain ⟨lam, hl⟩ := hs
    refine ⟨fun k => ∑ l ∈ (p.out k).gates, ∑ h ∈ H, lam l h, fun t f hf k => ?_⟩
    rw [out f hf k]
    exact sum_congr rfl fun l _ => same f lam hf hl l
  · exact ⟨0, fun t f hf => absurd ⟨f, hf⟩ hs⟩

end Products

section Cut

variable {S I G : Type} [DecidableEq S] [DecidableEq G] {m : ℕ} (p : Program S I G m) (s : Finset G)

/-- A wire, read on the gates in `s`. -/
def cutWire (w : Wire I G m) : Wire I s m := ⟨w.inputs, w.gates.subtype (· ∈ s), w.pub⟩

theorem cut_owners {w : Wire I G m} (hw : w.gates ⊆ s) :
    (cutWire s w).owners p.owner (fun l : s => p.group l) = p.owners w := by
  ext a
  rw [Wire.mem_owners, p.mem_owners]
  refine or_congr Iff.rfl ⟨fun ⟨l, hl, e⟩ => ⟨l, mem_subtype.1 hl, e⟩,
    fun ⟨l, hl, e⟩ => ⟨⟨l, hw hl⟩, mem_subtype.2 hl, e⟩⟩

/-- The program on a set `s` of gates that holds the gates under its operands. -/
def cut (hs : ∀ l ∈ s, (p.left l).gates ⊆ s ∧ (p.right l).gates ⊆ s) : Program S I s m where
  owner := p.owner
  left l := cutWire s (p.left l)
  right l := cutWire s (p.right l)
  group l := p.group l
  holds l := by
    rw [cut_owners p s (hs l l.2).1, cut_owners p s (hs l l.2).2]
    exact p.holds l
  out k := cutWire s (p.out k)

variable {p s} {hs : ∀ l ∈ s, (p.left l).gates ⊆ s ∧ (p.right l).gates ⊆ s}

theorem cut_reads {l l' : s} (h : (cut p s hs).Reads l l') : p.Reads l l' := by
  induction h with
  | single e => exact .single (e.imp mem_subtype.1 mem_subtype.1)
  | tail _ e ih => exact ih.tail (e.imp mem_subtype.1 mem_subtype.1)

theorem cut_meets (ho : ∀ k, (p.out k).gates ⊆ s) {H : Finset S} (h : p.MeetsO H) :
    (cut p s hs).MeetsO H := by
  intro k hk
  have e : ∀ k, (cut p s hs).owners ((cut p s hs).out k) = p.owners (p.out k) :=
    fun k => cut_owners p s (ho k)
  rw [e] at hk
  obtain ⟨l, hl⟩ := h k hk
  have hg : (cut p s hs).graph ⟨l, ho k hl.summand⟩ H = p.graph l H :=
    congrArg₂ (fun A B => joins (A ∩ H) (B ∩ H)) (cut_owners p s (hs l (ho k hl.summand)).1)
      (cut_owners p s (hs l (ho k hl.summand)).2)
  refine ⟨⟨l, ho k hl.summand⟩, mem_subtype.2 hl.summand, e k ▸ hl.within, ?_, fun l' hl' hne hr =>
    hl.unread l' (mem_subtype.1 hl') (fun a => hne (Subtype.ext a)) (cut_reads hr),
    fun k' hk' l' hl' => ⟨fun a => (hl.fresh k' hk' l' (mem_subtype.1 hl')).1 (congrArg Subtype.val a),
      fun hr => (hl.fresh k' hk' l' (mem_subtype.1 hl')).2 (cut_reads hr)⟩⟩
  rw [e, hg]
  exact hl.joined

omit [DecidableEq G] in
/-- If operands hold gates of lower rank alone, no gate reads itself, and a finite set of gates holds
all that the outputs hold or read. -/
theorem exists_cut (p : Program S I G m) (r : G → ℕ)
    (hr : ∀ l l', l' ∈ (p.left l).gates ∨ l' ∈ (p.right l).gates → r l' < r l) :
    (∀ l, ¬ p.Reads l l) ∧ ∃ s : Finset G, (∀ l ∈ s, (p.left l).gates ⊆ s ∧ (p.right l).gates ⊆ s) ∧
      ∀ k, (p.out k).gates ⊆ s := by
  classical
  have lower : ∀ l l', p.Reads l l' → r l' < r l := fun l l' h => by
    induction h with
    | single h => exact hr _ _ h
    | tail _ h ih => exact (hr _ _ h).trans ih
  have fin : ∀ n l, r l < n → {l' | l' = l ∨ p.Reads l l'}.Finite := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro l hl
      refine ((Set.finite_singleton l).union (((p.left l).gates ∪ (p.right l).gates).finite_toSet.biUnion
        fun a ha => ih a (by have := hr l a (mem_union.1 ha); omega))).subset ?_
      rintro l' (rfl | h)
      · exact Or.inl rfl
      · obtain ⟨a, ha, h⟩ := Relation.TransGen.head'_iff.1 h
        refine Or.inr (Set.mem_biUnion (mem_coe.2 (mem_union.2 ha)) ?_)
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with e | e
        · exact Or.inl e
        · exact Or.inr e
  have all : (⋃ k, ⋃ l ∈ ((p.out k).gates : Set G), {l' | l' = l ∨ p.Reads l l'}).Finite :=
    Set.finite_iUnion fun k => (p.out k).gates.finite_toSet.biUnion fun l _ => fin _ l (Nat.lt_succ_self _)
  have step : ∀ l ∈ all.toFinset, ∀ l', l' ∈ (p.left l).gates ∨ l' ∈ (p.right l).gates →
      l' ∈ all.toFinset := by
    intro l hl l' h
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at hl ⊢
    obtain ⟨k, a, ha, rfl | e⟩ := hl
    · exact ⟨k, l, ha, Or.inr (.single h)⟩
    · exact ⟨k, a, ha, Or.inr (e.tail h)⟩
  refine ⟨fun l h => lt_irrefl _ (lower l l h), all.toFinset,
    fun l hl => ⟨fun l' h => step l hl l' (Or.inl h), fun l' h => step l hl l' (Or.inr h)⟩,
    fun k l hl => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
  exact ⟨k, l, hl, Or.inl rfl⟩

end Cut

/-- **The premises of the count can be met at the design's numbers.** For each number `N` of signers,
the program of `design` on a finite set of gates that holds all gates under its outputs: no gate reads
itself, (O) holds for each set, and all signers own each of the eleven outputs of the trees. -/
theorem designCount (N : ℕ) [NeZero N] :
    ∃ (s : Finset (Gate (Fin N) (Fin 3))) (hs : _), (∀ k, ((designPlan N).program.out k).gates ⊆ s) ∧
      (∀ l, ¬ (cut (designPlan N).program s hs).Reads l l) ∧
      (∀ H, (cut (designPlan N).program s hs).MeetsO H) ∧
      ∀ k : Fin 12, k ≠ 11 →
        (cut (designPlan N).program s hs).owners ((cut (designPlan N).program s hs).out k) = univ := by
  have hop : ∀ side (l l' : Gate (Fin N) (Fin 3)),
      l' ∈ (operand (designPlan N).short side l).gates → l'.2.2.2.2 < l.2.2.2.2 := by
    intro side l l' h
    rcases Wire.gates_add h with h | h
    · obtain ⟨j, hj, e⟩ := AdderTree.sum_gates h
      exact (label_at e).1 ▸ hj
    · obtain ⟨j, hj, rfl⟩ := base_gates h
      exact hj
  obtain ⟨h1, s, hs, ho⟩ := exists_cut (designPlan N).program (fun l => l.2.2.2.2)
    fun l l' h => h.elim (hop false l l') (hop true l l')
  obtain ⟨a, b, c, d, -, e, -⟩ := design N
  exact ⟨s, hs, ho, fun l h => h1 l (cut_reads h),
    fun H => cut_meets ho (Main.treesMeetO _ _ _ _ _ _ _ a b c d H),
    fun k hk => (cut_owners _ s (ho k)).trans (e k hk)⟩

section Controls

variable {S I G : Type} [DecidableEq S] [Fintype S] [Fintype G] {m : ℕ} {p : Program S I G m}
  {H : Finset S}

/-- The count fails if true sums leave no solution. -/
theorem not_countAt {W : Type} [AddCommGroup W] [Fintype W] (y : System p H W) (τ : Fin m → W)
    (h1 : y.Truth τ) (h2 : ∀ k, ∑ h ∈ p.owners (p.out k) ∩ H, y.t k h = τ k)
    (h3 : ∀ lam, (∀ l, y.Gate lam l) → ¬ ∀ k, y.Row lam k) : ¬ CountAt p H W := by
  classical
  rintro ⟨c, hc, h⟩
  have := h y τ h1
  rw [if_pos h2] at this
  obtain ⟨lam, hl⟩ := card_pos.1 (this ▸ hc)
  simp only [mem_filter, mem_univ, true_and] at hl
  exact h3 lam hl.1 hl.2

/-- All sums on components are zero. -/
def zeroSystem (p : Program S I G m) (H : Finset S) (t : Fin m → S → ZMod 2) : System p H (ZMod 2) :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, t⟩

omit [Fintype G] in
theorem zero_truth (t : Fin m → S → ZMod 2) : (zeroSystem p H t).Truth 0 := by
  intro lam hl k
  rw [sum_comm]
  refine sum_eq_zero fun l hl' => ?_
  rw [← sum_subset (s₁ := p.group l ∩ H) (fun a ha => mem_inter.2
    ⟨p.group_subset_owners hl' (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩) fun a _ ha => (hl l).1 a ha,
    sum_components (lam l) 0 fun a ha => by simpa [zeroSystem] using (hl l).2 a ha]
  simp

end Controls

theorem pair_acyclic {m : ℕ} (place : Fin m → ℕ) (l : Fin 2) : ¬ (pairOpen place).Reads l l :=
  (exists_cut (pairOpen place) Fin.val (by
    have : ∀ l l' : Fin 2, l' ∈ (base pairGate (full (m := m)) l : Wire (Fin 2 × ℕ) (Fin 2) m).gates →
        l'.val < l.val := by
      intro l l' h
      obtain ⟨j, hj, rfl⟩ := base_gates h
      obtain rfl : j = 0 := by omega
      exact hj
    rintro l l' (h | h) <;> rcases Wire.gates_add h with h | h
    all_goals first | exact this l l' h | exact absurd h (notMem_empty _))).1 l

/-- **With an output at place 0 the count fails.** The rows 1 and 1 have the true sum 0, and no bits
give them. -/
theorem countPlaceZero :
    (∀ l, ¬ (pairOpen ![0]).Reads l l) ∧ ¬ CountAt (pairOpen ![0]) univ (ZMod 2) := by
  refine ⟨pair_acyclic _, not_countAt (zeroSystem _ _ 1) 0 (zero_truth _) (by decide) fun lam _ h => ?_⟩
  have := h 0 0 (by decide)
  rw [show ((pairOpen ![0]).out 0).gates = ∅ by decide, sum_empty] at this
  exact absurd this (by decide)

/-- **With two outputs on one gate the count fails.** If place 1 opens twice, the two rows of a signer
hold the same bit. -/
theorem countTwice :
    (∀ l, ¬ (pairOpen ![1, 1]).Reads l l) ∧ ¬ CountAt (pairOpen ![1, 1]) univ (ZMod 2) := by
  refine ⟨pair_acyclic _, not_countAt (zeroSystem _ _ ![0, 1]) 0 (zero_truth _) (by decide)
    fun lam _ h => ?_⟩
  have := (h 0 0 (by decide)).symm.trans (h 1 0 (by decide))
  exact absurd this (by decide)

/-- **With a gate that joins two signers through a third only, the count fails.** Each of the two is a
component, so (E2) fixes its bit. -/
theorem countThroughCheater :
    (∀ l, ¬ cheaterProgram.Reads l l) ∧ ¬ CountAt cheaterProgram {0, 1} (ZMod 2) := by
  refine ⟨(exists_cut cheaterProgram (fun _ => 0) (by decide)).1,
    not_countAt (zeroSystem _ _ 1) 0 (zero_truth _) (by decide) fun lam hl h => ?_⟩
  have e1 : lam () 0 = 1 := by simpa [cheaterProgram, Wire.ofGate, zeroSystem] using h 0 0 (by decide)
  have e2 := (hl ()).2 0 (by decide)
  have e3 := (sum_eq_single_of_mem (0 : Fin 3) (mem_members.2 rfl) fun b hb hne => absurd
    (SimpleGraph.ConnectedComponent.exact (mem_members.1 hb))
    (not_reachable (Or.inr (by decide)) hne)).symm.trans e2
  exact one_ne_zero (e1.symm.trans e3)

/-- One gate of one signer, whose operands are the gate itself. -/
def loopProgram : Program Unit Unit Unit 0 where
  owner := id
  left _ := .ofGate ()
  right _ := .ofGate ()
  group _ := univ
  holds _ := subset_univ _
  out := Fin.elim0

/-- **With a gate that reads itself the count fails,** though (O) holds: the sum may read the bit that
it fixes. -/
theorem countSelfRead : loopProgram.MeetsO univ ∧ ¬ CountAt loopProgram univ (ZMod 2) := by
  let y : System loopProgram univ (ZMod 2) := ⟨fun _ lam _ => lam () () + 1, fun _ _ _ e => by
    rw [e () (.single (Or.inl (mem_singleton_self _)))], 0⟩
  refine ⟨fun k => k.elim0, not_countAt y 0 (fun _ _ k => k.elim0) (fun k => k.elim0)
    fun lam hl _ => ?_⟩
  have e := (hl ()).2 () (by decide)
  exact one_ne_zero (left_eq_add.1
    ((sum_eq_single_of_mem () (mem_members.2 rfl) fun _ _ hne => absurd rfl hne).symm.trans e))

/-- The gate `false` multiplies the inputs of signers 0 and 1 and opens. The gate `true` multiplies it by
the input of signer 2. -/
def readProgram : Program (Fin 3) (Fin 3) Bool 1 where
  owner := id
  left l := bif l then .ofGate false else .ofInputs {0}
  right l := bif l then .ofInputs {2} else .ofInputs {1}
  group l := bif l then univ else {0, 1}
  holds := by decide
  out _ := .ofGate false

/-- **The sums of products do read earlier bits.** Under (O) for the signers 0 and 1, two solutions of
(E2) give the component of signer 0 at the second gate two different sums. -/
theorem productsRead : (∀ l, ¬ readProgram.Reads l l) ∧ readProgram.MeetsO {0, 1} ∧
    ∃ lam lam' : Bool → Fin 3 → ZMod 2,
      (∀ l, (productSystem readProgram {0, 1} 0 0 1 0 0).Gate lam l) ∧
      (∀ l, (productSystem readProgram {0, 1} 0 0 1 0 0).Gate lam' l) ∧
      (productSystem readProgram {0, 1} 0 0 1 0 0).σ true lam
          ((readProgram.graph true {0, 1}).connectedComponentMk 0)
        ≠ (productSystem readProgram {0, 1} 0 0 1 0 0).σ true lam'
          ((readProgram.graph true {0, 1}).connectedComponentMk 0) := by
  have edge : (readProgram.graph false {0, 1}).Reachable 0 1 :=
    SimpleGraph.Adj.reachable (joins_adj.2 ⟨by decide, Or.inl (by decide)⟩)
  have hs : readProgram.Serves {0, 1} 0 false := by
    refine ⟨mem_singleton_self _, by decide, fun i hi j hj => ?_,
      fun l hl hne => absurd (mem_singleton.1 hl) hne, fun k h => by omega⟩
    have two : ∀ a ∈ readProgram.owners (readProgram.out 0) ∩ {0, 1}, a = 0 ∨ a = 1 := by decide
    rcases two i hi with rfl | rfl <;> rcases two j hj with rfl | rfl
    exacts [.refl _, edge, edge.symm, .refl _]
  have cr : ∀ (lam : Bool → Fin 3 → ZMod 2) (l : Bool) (h : Fin 3),
      cross readProgram {0, 1} 0 0 1 lam l h = bif l then lam false h else 0 := by
    intro lam l h
    cases l <;> simp [cross, share, readProgram, Wire.ofGate, Wire.ofInputs]
  refine ⟨(exists_cut readProgram Bool.toNat (by decide)).1, fun k _ => ⟨false, Fin.eq_zero k ▸ hs⟩,
    0, fun _ h => if h = 2 then 0 else 1, fun l => ⟨fun _ _ => rfl, fun h _ => ?_⟩,
    fun l => ⟨by cases l <;> decide, fun h hh => ?_⟩, ?_⟩
  · cases l <;> simp [productSystem, cr]
  · cases l
    · rw [hs.members_eq hh]
      simp only [productSystem, cr, Pi.zero_apply, cond_false, sum_const_zero, add_zero]
      decide
    · simp [productSystem, cr]
  · have one : ∀ f : Fin 3 → ZMod 2,
        ∑ h ∈ members ((readProgram.graph true {0, 1}).connectedComponentMk 0), f h = f 0 :=
      fun f => sum_eq_single_of_mem (0 : Fin 3) (mem_members.2 rfl) fun b hb hne => absurd
        (SimpleGraph.ConnectedComponent.exact (mem_members.1 hb))
        (not_reachable (Or.inr (by decide)) hne)
    simp only [productSystem, cr, cond_true, one]
    simp

/-- The gate `true` multiplies the gate `false` by the input of signer 1 and opens. -/
def splitProgram : Program (Fin 2) (Fin 2) Bool 1 where
  owner := id
  left l := bif l then .ofGate false else .ofInputs {0}
  right _ := .ofInputs {1}
  group _ := univ
  holds _ := subset_univ _
  out _ := .ofGate true

/-- Two views: if signer 0 holds the public value 1 and signer 1 holds 0 for the second operand, the sum
at the gate `true` is the bit of signer 0 alone. -/
noncomputable def splitSystem (t : Fin 1 → Fin 2 → ZMod 2) : System splitProgram univ (ZMod 2) where
  σ l lam _ := bif l then lam false 0 else 0
  σ_reads l lam lam' e := by
    cases l
    · rfl
    · funext _
      simp only [cond_true]
      rw [e false (.single (Or.inl (mem_singleton_self _)))]
  t := t

theorem split_edge (l : Bool) : (splitProgram.graph l univ).Reachable 0 1 :=
  SimpleGraph.Adj.reachable (joins_adj.2 ⟨by decide, Or.inl (by cases l <;> decide)⟩)

theorem split_members (l : Bool) (h : Fin 2) :
    members ((splitProgram.graph l univ).connectedComponentMk h) = univ := by
  refine eq_univ_of_forall fun a => mem_members.2 (SimpleGraph.ConnectedComponent.sound ?_)
  have two : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases two a with rfl | rfl <;> rcases two h with rfl | rfl
  exacts [.refl _, split_edge l, (split_edge l).symm, .refl _]

theorem split_gate (t) (lam : Bool → Fin 2 → ZMod 2) (l : Bool) :
    (splitSystem t).Gate lam l ↔ lam l 0 + lam l 1 = bif l then lam false 0 else 0 := by
  constructor
  · intro h
    have := h.2 0 (by cases l <;> decide)
    rw [split_members, Fin.sum_univ_two] at this
    exact this
  · intro h
    refine ⟨fun a ha => absurd (by cases l <;> revert a <;> decide) ha, fun a _ => ?_⟩
    rw [split_members, Fin.sum_univ_two]
    exact h

/-- **On two views `Truth` fails.** No gate reads itself and (O) holds, but no sum is the same for all
solutions, and each sent pair has a solution. -/
theorem splitBreaksTruth : (∀ l, ¬ splitProgram.Reads l l) ∧ splitProgram.MeetsO univ ∧
    (∀ t τ, ¬ (splitSystem t).Truth τ) ∧
    ∀ t, ∃ lam, (∀ l, (splitSystem t).Gate lam l) ∧ ∀ k, (splitSystem t).Row lam k := by
  refine ⟨(exists_cut splitProgram Bool.toNat (by decide)).1, fun k _ => ⟨true, mem_singleton_self _, subset_univ _,
    fun i _ j _ => ?_, fun l hl hne => absurd (mem_singleton.1 hl) hne, fun k' h => by omega⟩, fun t τ h => ?_, fun t => ?_⟩
  · have two : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
    exacts [.refl _, split_edge true, (split_edge true).symm, .refl _]
  · have e : splitProgram.owners (splitProgram.out 0) ∩ univ = univ := by decide
    have a := h 0 (fun l => (split_gate t 0 l).2 (by cases l <;> decide)) 0
    have b := h (fun l h => bif l then (if h = 0 then 1 else 0) else 1)
      (fun l => (split_gate t _ l).2 (by cases l <;> decide)) 0
    rw [e] at a b
    exact absurd (a.trans b.symm) (by decide)
  · refine ⟨fun l h => bif l then t 0 h else t 0 0 + t 0 1, fun l => (split_gate t _ l).2 ?_, fun k h _ => ?_⟩
    · cases l
      · simp [CharTwo.add_self_eq_zero]
      · rfl
    · obtain rfl : k = 0 := Fin.eq_zero k
      simp [splitProgram, Wire.ofGate, splitSystem]

end PackedAdder.Witness
