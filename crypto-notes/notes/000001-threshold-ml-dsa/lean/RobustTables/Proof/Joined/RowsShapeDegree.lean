import RobustTables.Proof.Joined.RowsPlan
import RobustTables.Proof.Both.RowsCount

/-! # The joined account of a run has degree two -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Affine)
open RobustTools.Proof.Form (mem_mul mem_add mem_sub mem_neg mem_sum mem_list)
open RobustTables.Rowing (forms mem_wire mem_const mem_two mem_raised mem_fold mem_when mem_zero inside_start inside_folded formed_element formed_entry
  affine_fst affine_input straight_of)
open Groups (Row Grouped)

/-- All factors and the rest of a spread row meet a test, if its parts do. -/
theorem spread_all {η K : Type} [CommRing K] {P : (η → K) → Prop} {q : Row η K} {l : List (η → K)} (own : q.toQuad.All P) (other : ∀ g, P (q.other g))
    (shared : ∀ φ ∈ l, P φ) : (q.spread l).All P := by
  refine ⟨fun y hy => ?_, own.2⟩
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨other i, shared _ (List.getElem_mem hi)⟩
  · exact own.1 y h
/-- A statement has degree two if its shared factors, inner forms and rows have. -/
theorem straight_grouped {η K : Type} [CommRing K] {M : Submodule K (η → K)} {x : Grouped η K} (shared : ∀ φ ∈ x.shared, φ ∈ M)
    (inner : ∀ q ∈ x.inner, q.toQuad.All (· ∈ M) ∧ ∀ g, q.other g ∈ M) (rows : ∀ q ∈ x.rows, q.toQuad.All (Affine M) ∧ ∀ g, Affine M (q.other g)) :
    ∀ y ∈ x.spread.all, y.1.All (Affine M) := by
  refine straight_of (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨q', h, rfl⟩ := List.mem_map.1 hq
    exact spread_all (inner q' h).1 (inner q' h).2 shared
  · obtain ⟨q', h, rfl⟩ := List.mem_map.1 hq
    refine spread_all (rows q' h).1 (rows q' h).2 fun φ hφ => ?_
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
    exact affine_fst (shared ψ hψ)

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] (b : Name) (j : p.Party) (u : J.R.Sight)
theorem formed_keys : ∀ φ ∈ keyPlaces J b, φ ∈ forms J .word := fun φ h => by
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
  exact mem_two (fun i => mem_wire (c := .word) _) (fun i => mem_wire (c := .word) _) _
theorem formed_beside (x : J.R.Pos) (s : X.R.Slot) (k : ℕ) : besideKey b j u x s k ∈ forms J .word := by
  rcases x with x | i | t
  · exact mem_sum _ fun a _ => mem_mul _ (mem_two (mem_raised (fun i => mem_wire (c := .word) (.inl (.first a i))) _)
      (mem_raised (fun i => mem_wire (c := .word) (.inl (.second a i))) _) k)
  · refine mem_mul _ (mem_sum _ fun n _ => ?_)
    simp only [mul_comm (fold _ _ _ ((foldedOn b u _ _ _).X s) _ _)]
    exact mem_mul _ (mem_fold (inside_folded b u _ _ s).1 _ _ _ _ _)
  · exact mem_zero
theorem formed_sum (m : J.R.Msg) (B : List (J.Y.Λ × J.R.Pos)) :
    (onSum b j u m B).prods = [] ∧ (onSum b j u m B).rest ∈ forms J .word ∧ ∀ g, (onSum b j u m B).other g ∈ forms J .word :=
  ⟨rfl, mem_list _ fun y _ => mem_mul _ (formed_element b j u m y.2).2, fun _ => mem_when (mem_list _ fun y _ => mem_mul _ (formed_beside b j u y.2 _ _)) mem_zero⟩
theorem formed_message (θ : List J.Bundle) (m : J.R.Msg) : ∀ q ∈ onMessage b j u θ m, q.rest ∈ forms J .word ∧ ∀ g, q.other g ∈ forms J .word := fun q hq => by
  rcases List.mem_append.1 hq with h | h <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 h <;> exact (formed_sum b j u m _).2
theorem formed_tally (e : J.R.Λ) : (∀ q ∈ (onTally b j u e).1, q.toQuad.All (· ∈ forms J .word) ∧ ∀ g, q.other g ∈ forms J .word) ∧
    (onTally b j u e).2.toQuad.All (Affine (forms J .word)) ∧ ∀ g, Affine (forms J .word) ((onTally b j u e).2.other g) := by
  have w (y : J.RunWire) := mem_wire (c := .word) (.inr y); have k := mem_const (J := J) (c := .word)
  have rest := (formed_entry b j u e).2.2
  have zero : Affine (J := ℕ) (forms J .word) 0 := affine_fst mem_zero
  unfold onTally
  dsimp only
  split
  · refine ⟨nofun, ⟨fun y hy => ?_, rest⟩, fun _ => zero⟩
    rcases List.mem_append.1 hy with h | h <;> obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
    · exact ⟨affine_fst (mem_mul _ (w _)), affine_fst ((inside_folded b u _ _).tested k (fun t => J.ι (u.opened b t)) (some s) s)⟩
    · exact ⟨affine_fst (mem_mul _ (w _)), affine_fst ((inside_folded b u _ _).tested k (fun t => J.ι (u.opened b t)) none s)⟩
  · refine ⟨fun q hq => ?_, ⟨fun y hy => ?_, rest⟩, fun _ => zero⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨⟨nofun, mem_neg (inside_start b u s).2.2⟩, fun g => mem_when ((inside_start b u s).1 _) mem_zero⟩
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨affine_fst (mem_mul _ (w _)), affine_input _⟩
/-- **The joined account of a run has degree two,** for each record. -/
theorem straight_joined (C : Finset p.Party) (θ : Name → List J.Bundle) (r : J.Record) :
    Checks.Straight (G := (J.accounting C).toChecks) (flat C (joinedRun θ b j r)) := fun c => by
  cases c with
  | word =>
    refine straight_grouped (M := forms J .word) (x := joinedRun θ b j r .word) (formed_keys b) (fun q hq => ?_) fun q hq => ?_
    · simp only [joinedRun] at hq
      cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.not_mem_nil] at hq
      exact (formed_tally b j _ _).1 q hq
    · rcases List.mem_append.1 hq with k | k
      · obtain ⟨q', h₁, rfl⟩ := List.mem_map.1 k
        obtain ⟨y, -, h₂⟩ := List.mem_flatMap.1 h₁
        have := formed_message b j y.1 _ y.2 q' h₂
        exact ⟨⟨nofun, affine_fst this.1⟩, fun g => affine_fst (this.2 g)⟩
      · cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.not_mem_nil, List.mem_singleton] at k
        exact k ▸ (formed_tally b j _ _).2
  | _ => exact nofun

end RobustTables.Knots
