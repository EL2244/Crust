import RobustTables.Proof.Joined.RowsTally

/-! # The joined account of a run: when its rows are zero, on each hand -/
noncomputable section
namespace RobustTables.Knots.Values
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks)
open Groups (Row Grouped)
open Rowing (holds_iff eval_fst)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] {C : Finset p.Party} {ε : ℝ} (θ : Name → List J.Bundle) (b : Name) (j : p.Party)

/-- The true inputs of the row for the entry, for single elements. -/
def trueInputs (u : J.R.Sight) (e : J.R.Λ) (v : J.Held) (i : ℕ) : J.Y.Λ := ((onEntry b j u e).1[i]?.map (·.eval v)).getD 0
theorem trueInputs_eq (u : J.R.Sight) (e : J.R.Λ) (v : J.Held) (i) (hi : i < (onEntry b j u e).1.length) : trueInputs b j u e v i = (onEntry b j u e).1[i].eval v := by
  rw [trueInputs, List.getElem?_eq_getElem hi]; rfl
/-- The value of the rows for the elements of a bundle, summed with its factors. -/
def bundleValue (u : J.R.Sight) (m : J.R.Msg) (B : J.Bundle) (v : J.Held) : J.Y.Λ := (B.map fun x => J.Y.in₁ x.1 * (onElement b j u m (.inl x.2)).eval v).sum
/-- The rows for single elements are zero in each bundle, at each later element and at the entry. -/
def Zero (r : J.Record) (v : J.Held) : Prop :=
  (∀ y ∈ r.said, (∀ B ∈ θ b, bundleValue b j y.1 y.2 (sentOf b j y.1 B) v = 0) ∧ ∀ x, j ∈ (y.1.frame b (.inr x)).P → (onElement b j y.1 y.2 (.inr x)).eval v = 0) ∧
    ∀ e ∈ r.entry, (onEntry b j r.now e).2.eval (v, trueInputs b j r.now e v) = 0

theorem prods_message {u : J.R.Sight} {T : List J.Bundle} {m : J.R.Msg} {q} (h : q ∈ onMessage b j u T m) : q.prods = [] := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 h <;> rfl
/-- The rows for a message. -/
theorem zero_message (beside : BesideKey) (hX : X.Ok ε) (ok : J.Ok C) (u : J.R.Sight) (T : List J.Bundle) (m : J.R.Msg) (v : J.Held) :
    (∀ q ∈ onMessage b j u T m, (q.spread (keyPlaces J b)).eval v = 0) ↔
      (∀ B ∈ T, bundleValue b j u m (sentOf b j u B) v = 0) ∧ ∀ x, j ∈ (u.frame b (.inr x)).P → (onElement b j u m (.inr x)).eval v = 0 := by
  rw [onMessage, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
  simp only [eval_onSum b j u beside hX ok, List.map_map, comp_def, List.mem_filter, mem_toList, mem_univ, true_and, decide_eq_true_eq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one_mul, add_zero, List.mem_map]
  refine and_congr_left' ⟨fun h B hB => ?_, ?_⟩
  · by_cases z : sentOf b j u B = []
    · rw [z]; rfl
    · exact h _ ⟨⟨B, hB, rfl⟩, z⟩
  · rintro h _ ⟨⟨B, hB, rfl⟩, -⟩
    exact h B hB
/-- **The joined account holds on a hand and the wires of inputs just if these hold the inner forms and the rows for single elements are zero** in the sense above. -/
theorem holds_joined (beside : BesideKey) (hX : X.Ok ε) (ok : J.Ok C) (r : J.Record) (v : J.Held) (z : ℕ → J.Y.Λ) :
    (joinedRun θ b j r .word).spread.Holds (v, z) ↔
      (∀ i (hi : i < (joinedRun θ b j r .word).spread.inner.length), z i = (joinedRun θ b j r .word).spread.inner[i].eval v) ∧ Zero θ b j r v := by
  rw [holds_iff]
  refine and_congr_right fun inputs => ?_
  obtain ⟨now, said, e⟩ := r
  simp only [joinedRun, Grouped.spread, List.map_append, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, Zero, List.length_map,
    List.getElem_map] at inputs ⊢
  refine and_congr (forall₂_congr fun y _ => .trans (forall₂_congr fun q hq => ?_) (zero_message b j beside hX ok y.1 (θ b) y.2 v)) ?_
  · rw [eval_lifted b q (prods_message b j hq)]
  cases e with
  | none => simp
  | some e =>
    simp only [Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.mem_def, Option.some.injEq, forall_eq', Option.getD_some] at inputs ⊢
    rw [eval_tally b j now e v ok.course z _ inputs (trueInputs_eq b j now e v)]
/-- The account has rows in the ring of words alone. -/
theorem sound_joined (r : J.Record) (k : (J.accounting C).Hand) (e : (J.accounting C).Part) :
    Checks.Sound (G := (J.accounting C).toChecks) (flat C (joinedRun θ b j r)) k e ↔
      (joinedRun θ b j r .word).spread.Holds ((joinedRun θ b j r .word).spread.wires (k .word) (e .word)) :=
  ⟨fun e => e .word, fun e c => by cases c; exacts [nofun, nofun, nofun, e]⟩
/-- The first part gives each wire of an input the value of its inner form. -/
theorem first_inputs {G : Checks} (S : G.Statement) (h : G.Hand) (c : G.Rg) (i) (hi : i < (S c).inner.length) :
    ((S c).wires (h c) (Checks.part S [] h c)).2 i = (S c).inner[i].eval (h c).1 := by
  simp only [Claim.wires, Checks.part, Checks.Used, List.length_nil, if_true, if_pos hi, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, add_sub_cancel]
/-- With true inputs. -/
theorem sound_true (beside : BesideKey) (hX : X.Ok ε) (ok : J.Ok C) (r : J.Record) (h : (J.accounting C).Hand) :
    Checks.Sound (G := (J.accounting C).toChecks) (flat C (joinedRun θ b j r)) h (Groups.part (G := (J.accounting C).toChecks) (joinedRun θ b j r) [] h) ↔
      Zero θ b j r (h .word).1 :=
  (sound_joined θ b j r h _).trans ((holds_joined θ b j beside hX ok r _ _).trans
    (and_iff_right (first_inputs (G := (J.accounting C).toChecks) (flat C (joinedRun θ b j r)) h .word)))
/-- The rows for single elements give these zeros. -/
theorem zero_of_run (r : J.Record) (h : (J.accounting C).Hand)
    (sound : Checks.Sound (G := (J.accounting C).toChecks) (onRun b j r) h (Checks.part (G := (J.accounting C).toChecks) (onRun b j r) [] h)) :
    Zero θ b j r (h .word).1 := by
  obtain ⟨inputs, rows⟩ := (holds_iff _ _).1 (sound .word)
  change ∀ i hi, _ = Quad.eval _ (h .word).1 at inputs
  change ∀ q ∈ _, Quad.eval q ((h .word).1, ((onRun b j r .word).wires (h .word) (Checks.part (G := (J.accounting C).toChecks) (onRun b j r) [] h .word)).2) = 0 at rows
  generalize ((onRun b j r .word).wires (h .word) (Checks.part (G := (J.accounting C).toChecks) (onRun b j r) [] h .word)).2 = z at inputs rows
  generalize (h .word).1 = v at inputs rows ⊢
  obtain ⟨now, said, e⟩ := r
  simp only [onRun, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, eval_fst, List.mem_filter, mem_toList, mem_univ, true_and,
    decide_eq_true_eq] at inputs rows
  refine ⟨fun y hy => ⟨fun B _ => List.sum_eq_zero fun t ht => ?_, fun x hx => rows.1 y hy _ hx⟩, fun e' he => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    rw [rows.1 y hy _ (of_decide_eq_true (List.mem_filter.1 hx).2), mul_zero]
  · obtain rfl : e = some e' := he
    simp only [Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.getD_some] at inputs rows
    have same := eval_tally_inputs b j now e' v z (trueInputs b j now e' v) inputs (trueInputs_eq b j now e' v)
    exact same ▸ rows.2

end RobustTables.Knots.Values
