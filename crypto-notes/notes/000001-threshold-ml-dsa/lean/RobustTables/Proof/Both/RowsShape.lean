import RobustTables.Proof.Both.RowsPlan
import RobustTables.Proof.Sworn.Shapes

/-! # The account of a run has degree two, and so have the four statements on the larger hand -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Affine)
open RobustTools.Proof.Form (mem_mul mem_add mem_sub mem_neg mem_sum mem_list)

/-! ## Spaces of forms -/
section Spaces
variable {η K σ : Type} [CommRing K] {M : Submodule K (η → K)}
theorem mem_when {P : Prop} [Decidable P] {φ ψ : η → K} (h : φ ∈ M) (h' : ψ ∈ M) : (fun u => if P then φ u else ψ u) ∈ M := by
  split_ifs; exacts [h, h']
theorem mem_zero : (fun _ => 0 : η → K) ∈ M := M.zero_mem
theorem mem_raised {n : ℕ} {x : η → Vec n K} (h : ∀ i, (x · i) ∈ M) (c i) : (fun u => Course.raised c (x u) i) ∈ M := mem_when (h _) (mem_neg (h _))
/-- A list whose entries are forms. -/
def Formed (M : Submodule K (η → K)) (L : η → List K) : Prop := ∃ l : List (η → K), (∀ φ ∈ l, φ ∈ M) ∧ ∀ u, L u = l.map (· u)
theorem Formed.append {L L' : η → List K} (h : Formed M L) (h' : Formed M L') : Formed M fun u => L u ++ L' u :=
  let ⟨l, a, e⟩ := h; let ⟨l', a', e'⟩ := h'
  ⟨l ++ l', fun φ k => (List.mem_append.1 k).elim (a φ) (a' φ), fun u => by beta_reduce; rw [e, e', List.map_append]⟩
theorem Formed.ofFn {n : ℕ} {x : η → Fin n → K} (h : ∀ i, (x · i) ∈ M) : Formed M fun u => List.ofFn (x u) :=
  ⟨List.ofFn fun i u => x u i, List.forall_mem_ofFn_iff.2 h, fun u => by rw [List.map_ofFn]; rfl⟩
theorem Formed.one {x : η → K} (h : x ∈ M) : Formed M fun u => [x u] := ⟨[x], fun _ k => List.mem_singleton.1 k ▸ h, fun _ => rfl⟩
theorem Formed.getD {L : η → List K} (h : Formed M L) (k : ℕ) : (fun u => (L u).getD k 0) ∈ M := by
  obtain ⟨l, a, e⟩ := h
  simp only [e, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c : l[k]?
  exacts [mem_zero, a _ (List.mem_of_getElem? c)]
theorem mem_two {m n : ℕ} {x : η → Fin m → K} {y : η → Fin n → K} (hx : ∀ i, (x · i) ∈ M) (hy : ∀ i, (y · i) ∈ M) (k : ℕ) :
    (fun u => (List.ofFn (x u) ++ List.ofFn (y u)).getD k 0) ∈ M := ((Formed.ofFn hx).append (.ofFn hy)).getD k
theorem mem_three {m n : ℕ} {x : η → Fin m → K} {y : η → Fin n → K} {z : η → K} (hx : ∀ i, (x · i) ∈ M) (hy : ∀ i, (y · i) ∈ M) (hz : z ∈ M) (k : ℕ) :
    (fun u => (List.ofFn (x u) ++ List.ofFn (y u) ++ [z u]).getD k 0) ∈ M := (((Formed.ofFn hx).append (.ofFn hy)).append (.one hz)).getD k
theorem all_range {P : (η → K) → Prop} (n : ℕ) {φ ψ : ℕ → η → K} {χ : η → K} (h : ∀ k, P (φ k) ∧ P (ψ k)) (h' : P χ) :
    Quad.All ⟨(List.range n).map fun k => (φ k, ψ k), χ⟩ P := ⟨List.forall_mem_map.2 fun k _ => h k, h'⟩
/-- All entries of a claim are forms. -/
def Inside (M : Submodule K (η → K)) (c : η → Triple σ K) : Prop :=
  ∀ s, (∀ k, (fun u => (c u).X s k) ∈ M) ∧ (∀ k, (fun u => (c u).Y s k) ∈ M) ∧ (fun u => (c u).Z s) ∈ M
theorem mem_fold {x : η → ℕ → K} (h : ∀ k, (x · k) ∈ M) (ν b B z k) : (fun u => fold ν b B (x u) z k) ∈ M := mem_sum _ fun _ _ => mem_mul _ (h _)
theorem Inside.next {c : η → Triple σ K} (h : Inside M c) {g : η → ℕ → K} (hg : ∀ m, (g · m) ∈ M) (ν b B s₀ z) :
    Inside M fun u => (c u).next ν b B s₀ (g u) z := fun s =>
  ⟨mem_fold (h s).1 _ _ _ _, mem_fold (h s).2.1 _ _ _ _, mem_add (mem_mul _ (h s).2.2)
    (mem_when (mem_sub (mem_sum _ fun m _ => mem_mul _ (hg m)) (mem_mul _ (mem_sum _ fun m _ => hg m))) mem_zero)⟩
theorem Inside.tested {c : η → Triple σ K} (h : Inside M c) (one : ∀ k : K, (fun _ => k) ∈ M) (x : σ → K) (i s) : (fun u => (c u).tested x i s) ∈ M := by
  cases i
  exacts [mem_sub (mem_mul _ ((h s).2.1 0)) (h s).2.2, mem_when (mem_sub ((h s).1 0) (one _)) mem_zero]
theorem affine_fst {φ : η → K} (h : φ ∈ M) : Affine (J := ℕ) M fun v => φ v.1 := ⟨φ, h, 0, fun _ _ => by simp⟩
theorem affine_input (i : ℕ) : Affine (J := ℕ) M fun v => v.2 i := RobustTools.Proof.Form.affine_at M i
theorem affine_less {q : Quad η K} (h : q.All (· ∈ M)) (i : ℕ) : (q.less i).All (Affine M) := by
  refine ⟨fun y hy => ?_, q.rest, h.2, -.proj i, fun _ _ => by simp [Quad.less, sub_eq_add_neg]⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact ⟨affine_fst (h.1 z hz).1, affine_fst (h.1 z hz).2⟩
/-- A statement has degree two if its inner forms and its rows have. -/
theorem straight_of {x : Claim η K} (h : ∀ q ∈ x.inner, q.All (· ∈ M)) (h' : ∀ q ∈ x.rows, q.All (Affine M)) : ∀ y ∈ x.all, y.1.All (Affine M) := fun y hy => by
  rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx hy) with k | k
  · obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 k
    exact e ▸ affine_less (h _ (List.getElem_mem hi)) i
  · exact h' _ k
theorem length_all (x : Claim η K) : x.all.length = x.inner.length + x.rows.length := by simp [Claim.all]
theorem length_products (x : Claim η K) : x.products.length = (x.inner.map (·.prods.length)).sum + (x.rows.map (·.prods.length)).sum := by
  rw [Claim.products, Claim.all, Sworn.Shaping.length_products, List.map_append, List.sum_append]
  congr 2
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [Quad.less]
end Spaces

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable (J) in
/-- Constants and sums of wires. -/
abbrev forms (c : Ring) : Submodule (J.Y.carrier c) ((J.WireOf c → J.Y.carrier c) → J.Y.carrier c) := Submodule.span _ (insert 1 (Set.range fun y u => u y))
theorem mem_wire {c : Ring} (y : J.WireOf c) : (fun u => u y) ∈ forms J c := Submodule.subset_span (.inr ⟨y, rfl⟩)
theorem mem_const {c : Ring} (k : J.Y.carrier c) : (fun _ => k) ∈ forms J c := by
  simpa using mem_mul k (Submodule.subset_span (.inl rfl) : (1 : (J.WireOf c → J.Y.carrier c) → J.Y.carrier c) ∈ forms J c)

/-! ## The account of a run -/
variable (b : Name) (j : p.Party) (u : J.R.Sight)
theorem inside_start : Inside (forms J .word) (startOn b u) := fun s => by
  have w (y : J.WireOf .word) := mem_wire (c := .word) y
  simp only [startOn]
  exact ⟨mem_three (fun i => mem_sum _ fun a _ => mem_sum _ fun c _ => mem_mul _ (mem_raised (fun i => w _) c i))
      (fun i => mem_sum _ fun a _ => mem_sum _ fun c _ => mem_mul _ (mem_raised (fun i => w _) c i)) (mem_when (w _) mem_zero),
    mem_two (fun i => w _) fun i => w _, mem_sum _ fun a _ => mem_sum _ fun c _ => mem_mul _ (mem_add (w _) (mem_const (c := .word) _))⟩
theorem inside_folded (l : List ℕ) (n : ℕ) : Inside (forms J .word) fun v => foldedOn b u v l n := by
  induction n with
  | zero => exact inside_start b u
  | succ n ih => exact ih.next (fun m => mem_add (mem_wire (c := .word) (.inr (.mask b n m))) (mem_const (c := .word) _)) _ _ _ _ _
theorem formed_element (m : J.R.Msg) (x : J.R.Pos) : (onElement b j u m x).All (· ∈ forms J .word) := by
  have w (y : J.RunWire) := mem_wire (c := .word) (.inr y); have k := mem_const (J := J) (c := .word)
  rcases x with x | i | s
  · refine ⟨fun y hy => ?_, mem_sub (mem_sub (w _) (mem_list _ fun a _ => mem_mul _ (w _))) (k _)⟩
    obtain ⟨a, -, hy⟩ := List.mem_flatMap.1 hy
    rcases List.mem_append.1 hy with e | e <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 e
    exacts [⟨mem_mul _ (mem_raised (fun i => mem_wire (c := .word) (.inl (.first a i))) _ i), w _⟩,
      ⟨mem_mul _ (mem_raised (fun i => mem_wire (c := .word) (.inl (.second a i))) _ i), w _⟩]
  · refine ⟨fun y hy => ?_, mem_sub (mem_mul _ (mem_sub (w _) (w _))) (k _)⟩
    obtain ⟨s, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨mem_mul _ (mem_fold (inside_folded b u _ _ s).1 _ _ _ _ _), mem_fold (inside_folded b u _ _ s).2.1 _ _ _ _ _⟩
  · exact ⟨nofun, mem_sub (mem_add (mem_mul _ ((inside_folded b u _ _ s).1 0)) (mem_mul _ (w _))) (k _)⟩
theorem formed_entry (e : J.R.Λ) : (∀ q ∈ (onEntry b j u e).1, q.All (· ∈ forms J .word)) ∧ (onEntry b j u e).2.All (Affine (forms J .word)) := by
  have w (y : J.RunWire) := mem_wire (c := .word) (.inr y); have k := mem_const (J := J) (c := .word)
  unfold onEntry
  dsimp only
  split
  · refine ⟨nofun, fun y hy => ?_, affine_fst (mem_sub (mem_mul _ (w _)) (k _))⟩
    obtain ⟨s, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨affine_fst (mem_mul _ (w _)), affine_fst ((inside_folded b u _ _).tested k _ i s)⟩
  · refine ⟨fun q hq => ?_, fun y hy => ?_, affine_fst (mem_sub (mem_mul _ (w _)) (k _))⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
      exact all_range 2816 (fun n => ⟨(inside_start b u s).1 n, (inside_start b u s).2.1 n⟩) (mem_neg (inside_start b u s).2.2)
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨affine_fst (mem_mul _ (w _)), affine_input _⟩
/-- **The account of a run has degree two,** for each record. -/
theorem straight_run (C : Finset p.Party) (r : J.Record) : Checks.Straight (G := (J.accounting C).toChecks) (onRun b j r) := fun c => by
  cases c with
  | word =>
    refine straight_of (M := forms J .word) (fun q hq => ?_) fun q hq => ?_
    · simp only [onRun] at hq
      cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.not_mem_nil] at hq
      exact (formed_entry b j _ _).1 q hq
    · rcases List.mem_append.1 hq with k | k
      · obtain ⟨q', h₁, rfl⟩ := List.mem_map.1 k
        obtain ⟨y, -, h₂⟩ := List.mem_flatMap.1 h₁
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 h₂
        have := formed_element b j y.1 y.2 x
        refine ⟨fun z hz => ?_, affine_fst this.2⟩
        obtain ⟨z', h₃, rfl⟩ := List.mem_map.1 hz
        exact ⟨affine_fst (this.1 z' h₃).1, affine_fst (this.1 z' h₃).2⟩
      · cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.not_mem_nil, List.mem_singleton] at k
        exact k ▸ (formed_entry b j _ _).2
  | _ => exact nofun

/-! ## The larger hand -/
theorem mem_wider {c : Ring} {φ : J.Y.Form c} (h : φ ∈ Sworn.Shaping.forms J.Y c) : (fun v => φ (v ∘ J.old c)) ∈ forms J c := by
  induction h using Submodule.span_induction with
  | mem φ h => exact h.elim (fun e => e ▸ mem_const 1) fun ⟨y, e⟩ => e ▸ mem_wire (J.old c y)
  | zero => exact mem_zero
  | add _ _ _ _ h h' => exact mem_add h h'
  | smul k _ _ h => exact mem_mul k h
theorem affine_wider {c : Ring} {φ} (h : Affine (J := ℕ) (Sworn.Shaping.forms J.Y c) φ) : Affine (J := ℕ) (forms J c) (φ ∘ fun v => (v.1 ∘ J.old c, v.2)) :=
  let ⟨_, ha, l, e⟩ := h; ⟨_, mem_wider ha, l, fun _ _ => e _ _⟩
/-- A row on the larger hand. -/
def recast (c : Ring) (q : Quad ((X.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c)) :
    Quad ((J.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c) :=
  let g (v : (J.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) := (v.1 ∘ J.old c, v.2)
  ⟨q.prods.map fun y => (y.1 ∘ g, y.2 ∘ g), q.rest ∘ g⟩
theorem all_wider (S : J.Y.Statement) (c : Ring) : (wider (J := J) S c).all = (S c).all.map (Prod.map (recast c) id) := by
  rw [Claim.all, Claim.all, ← List.zipIdx_map, List.map_append]
  congr 2
  refine List.ext_getElem (by simp [wider]) fun i _ _ => ?_
  simp only [wider, List.getElem_mapIdx, List.getElem_map, Quad.less, recast, List.map_map]
  rfl
theorem admitted_wider {S : J.Y.Statement} (valid : Checks.Valid (G := (J.Y.accounting C).toChecks) S) (straight : Checks.Straight (G := (J.Y.accounting C).toChecks) S)
    (deep : Checks.depth (G := (J.Y.accounting C).toChecks) S ≤ J.Y.deep) (wide : ∀ c, (S c).inner.length ≤ J.Y.wide) : Admitted C (wider (J := J) S) := by
  have count (r) : (wider (J := J) S r).products.length = (S r).products.length := by
    simp only [length_products, wider, List.map_map, comp_def, List.length_map]
  refine ⟨fun r => ⟨?_, ?_⟩, fun r y hy => ?_, deep, fun r => by simpa only [wider, List.length_map] using wide r⟩
  · simpa only [all_wider, List.length_map] using (valid r).1
  · have := (valid r).2
    simp only [Claim.Plain, ← List.length_eq_zero_iff (l := Claim.products _)] at this ⊢
    rwa [count]
  · rw [all_wider] at hy
    obtain ⟨q, h₁, rfl⟩ := List.mem_map.1 hy
    have := straight r q h₁
    refine ⟨fun z hz => ?_, affine_wider this.2⟩
    obtain ⟨z', h₂, rfl⟩ := List.mem_map.1 hz
    exact ⟨affine_wider (this.1 z' h₂).1, affine_wider (this.1 z' h₂).2⟩

/-! ## The caps -/
theorem inner_run (r : J.Record) : (onRun b j r .word).inner.length ≤ Fintype.card X.R.Slot := by
  simp only [onRun]
  cases r.entry with
  | none => exact Nat.zero_le _
  | some e =>
    simp only [Option.map_some, Option.getD_some, onEntry]
    split
    exacts [Nat.zero_le _, by rw [List.length_map, length_toList, card_univ]]
theorem blocks_run (r : J.Record) :
    (onRun b j r .word).blocks = if (onRun b j r .word).products.length = 0 then [] else J.Y.blocks (onRun b j r .word).products.length := by
  rw [length_products]; rfl
theorem admitted_run (r : J.Record) (rows : (onRun b j r .word).all.length ≤ J.Y.cap) (wide : Fintype.card X.R.Slot ≤ J.Y.wide)
    (fold : let n := (onRun b j r .word).products.length
      0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep) : Admitted C (onRun b j r) := by
  refine ⟨fun c => ?_, straight_run b j C r, Finset.sup_le fun c _ => ?_, fun c => ?_⟩
  · cases c with
    | word =>
      refine ⟨rows, ?_⟩
      simp only [Claim.Plain, ← List.length_eq_zero_iff (l := Claim.products _)]
      split_ifs with z
      · rw [blocks_run, if_pos z]
      · rw [blocks_run, if_neg z]
        exact ⟨(fold (Nat.pos_of_ne_zero z)).1, (fold (Nat.pos_of_ne_zero z)).2.1⟩
    | _ => exact ⟨Nat.zero_le _, (if_pos rfl).mpr rfl⟩
  · cases c with
    | word =>
      rw [blocks_run]
      split_ifs with z
      exacts [Nat.zero_le _, (fold (Nat.pos_of_ne_zero z)).2.2]
    | _ => exact Nat.zero_le _
  · cases c with
    | word => exact (inner_run b j r).trans wide
    | _ => exact Nat.zero_le _
end RobustTables.Rowing

namespace RobustTables
/-- **Honest statements are admitted.** -/
theorem runAdmitted : RunAdmitted := fun _ _ _ _ _ _ _ => ⟨Rowing.admitted_run, fun _ => Rowing.admitted_wider⟩
end RobustTables
