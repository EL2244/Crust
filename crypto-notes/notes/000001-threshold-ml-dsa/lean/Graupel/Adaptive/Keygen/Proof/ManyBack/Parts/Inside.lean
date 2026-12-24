import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Layers
/-! # Pads above the layer of sessions, or split by it: the calls of the pads in one session -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded)
open Graupel.Keygen.Whole.Mirror (map_same)
open NetBack (beside_some beside_none)
open Pads (Cover Edge)
open Plays (Real)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {τ α : Type}
  {g : (x : Bare T N F) → τ → PMF (x.Ans T N D F × τ)} {o : Option ℕ} {j : ℕ} {d : Net.Digest N} {bad : Prop} {L : List Party}
  {S : List (Net.Digest N × Option (Real T N D F))} {l : List (Many.Shown D (E := E))}

variable (o) in
/-- The table a holds the table b at the chosen number, and the table a' at all others. -/
def Tabs (a a' : Looks) (b : Edges) : Prop := ∀ i z, a (i, z) = if o = some i then b z else a' (i, z)
/-- The table a₂ is the table a with the value v at z. -/
def Filled {Z V : Type} (a a₂ : Tab fun _ : Z => V) (z : Z) (v : V) : Prop := a₂ z = some v ∧ ∀ y, y ≠ z → a₂ y = a y
theorem Tabs.own {a a' b a₂ b₂ z v} (e : Tabs (some j) a a' b) (p : Filled a a₂ (j, z) v) (q : Filled b b₂ z v) : Tabs (some j) a₂ a' b₂ := fun i y => by
  by_cases u : (i, y) = (j, z)
  · cases u; rw [p.1, if_pos rfl, q.1]
  · rw [p.2 _ u, e]
    exact ite_congr rfl (fun w => (q.2 _ fun w' => u (by cases w; rw [w'])).symm) fun _ => rfl
theorem Tabs.other {a a' b a₂ a₃ z v} (e : Tabs o a a' b) (n : o ≠ some j) (p : Filled a a₂ (j, z) v) (q : Filled a' a₃ (j, z) v) :
    Tabs o a₂ a₃ b := fun i y => by
  by_cases u : (i, y) = (j, z)
  · cases u; rw [p.1, if_neg n, q.1]
  · rw [p.2 _ u, q.2 _ u, e]
/-- Two private tables with the same entry answer alike. -/
theorem draw_alike {Q Q' Z Z' V μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → μ → PMF (R x × μ)} {H' : (x : Q') → μ' → PMF (R' x × μ')}
    {ν : PMF V} {z : Z} {z' : Z'} {a : Tab fun _ : Z => V} {b : Tab fun _ : Z' => V} {m m'} (e : a z = b z') {Rel}
    (old : ∀ v, Rel (v, a, m) (v, b, m')) (new : ∀ v a₂ b₂, Filled a a₂ z v → Filled b b₂ z' v → Rel (v, a₂, m) (v, b₂, m')) :
    Coupled Rel 1 0 (NetBack.beside H ν (.inr z) (a, m)) (NetBack.beside H' ν (.inr z') (b, m')) := by
  rcases v : b z' with _ | v'
  · rw [beside_none (e.trans v), beside_none v]; exact map_same _ fun r _ => new r _ _ ⟨update_self .., fun _ n => update_of_ne n ..⟩ ⟨update_self .., fun _ n => update_of_ne n ..⟩
  · rw [beside_some (e.trans v), beside_some v]; exact Coupled.pure (old _)
theorem inward_game (y : Call T N F) (q : falls (.inl y) = false) {u} (run : S[j]? = some u) (a t) :
    lawWith (above loads c g) (inward j (.inl (.inl y))) (a, (bad, L, S, l), t) = (lawWith g (u.2.elim
      ((fun r => (r, bad, L, S, l)) <$> step T N D F (.base y)) fun s =>
        (fun r => (r.1, bad, L, S.set j (u.1, some r.2), l)) <$> code T N D F (Plays.real loads c y s)) t).map fun r => (r.1.1, a, r.1.2, r.2) := by
  have ne : ∀ i, y ≠ .fall i := by rintro i rfl; cases q
  refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((lawWith_call ..).trans (above_move ..))).trans ?_)
  simp only [plain, run, Option.filter_some, ne, ne_eq, not_false_eq_true, implies_true, decide_true, if_true, Option.elim_some]
  obtain ⟨d, _ | s⟩ := u <;> simp only [Option.elim_none, Option.elim_some, lawWith_map, PMF.map_comp] <;> rfl
/-- The calls of the pads in the chosen session. -/
theorem inside_chosen {p : Pads.Under T N D F α} (few : Law.Calls (onBelow falls) p 0) (run : S[j]? = some (d, none)) {a a' b}
    (tabs : Tabs (some j) a a' b) (t) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2.2 = ((bad, L, S, l), r'.2.2) ∧ Tabs (some j) r.2.1 a' r'.2.1) 1 0
      (lawWith (above loads c g) (p.via (inward j)) (a, (bad, L, S, l), t)) (lawWith (chosen g) p (b, t)) := by
  rw [lawWith_via]
  refine run_on (Rel := fun (s : Looks × Sheet T N D F × τ) (s' : Edges × τ) => s.2 = ((bad, L, S, l), s'.2) ∧ Tabs (some j) s.1 a' s'.1)
    ?_ few ⟨rfl, tabs⟩
  rintro ((y | σ) | z) q ⟨a, _⟩ ⟨b, t⟩ ⟨rfl, tabs⟩
  · rw [inward_game y q run, chosen_game, Option.elim_none, lawWith_map, step, lawWith_call, PMF.map_comp]
    exact map_same _ fun r _ => ⟨rfl, rfl, tabs⟩
  · exact Coupled.pure ⟨rfl, rfl, tabs⟩
  · have e : a (j, z) = b z := (tabs j z).trans (if_pos rfl)
    rw [inward, lawWith_call, chosen]
    refine draw_alike (H := under g (plain T N loads D F c)) (H' := g) (ν := unif Padded) (z := (j, z)) (z' := z) (a := a) (b := b)
      (m := ((bad, L, S, l), t)) (m' := t) e (fun _ => ?_) fun _ _ _ p p' => ?_
    exacts [⟨rfl, rfl, tabs⟩, ⟨rfl, rfl, Tabs.own tabs p p'⟩]
variable (loads c j) in
/-- The answers to the calls of the pads in another session, below the layer. -/
def native : (x : (Call T N F ⊕ Names) ⊕ Edge) → Real T N D F →
    Outer T N D F (Two (Tamper.Named (Call.Ans T N D F) Names) (fun _ => Padded) x × Real T N D F)
  | .inl (.inl y), a => down T N D F (Plays.real loads c y a) | .inl (.inr _), a => pure ((), a) | .inr z, a => (·, a) <$> call (Sum.inr (j, z))
theorem inside_other {p : Pads.Under T N D F α} (few : Law.Calls (onBelow falls) p 0) {s} (run : S[j]? = some (d, some s)) (n : o ≠ some j)
    {a a' b} (tabs : Tabs o a a' b) (fresh : ∀ i z, S.length ≤ i → a' (i, z) = none) (k t) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ r.2.2 = ((bad, L, S.set j (d, some r'.1.2), l), r'.2.2.2.2) ∧ r'.2.2.1 = k ∧ r'.2.2.2.1 = b ∧
        Tabs o r.2.1 r'.2.1 b ∧ ∀ i z, S.length ≤ i → r'.2.1 (i, z) = none) 1 0
      (lawWith (above loads c g) (p.via (inward j)) (a, (bad, L, S, l), t)) (lawWith (below g) (p.serve (native loads c j) s) (a', k, b, t)) := by
  obtain ⟨lt, nth⟩ := List.getElem?_eq_some_iff.1 run
  rw [lawWith_via, lawWith_serve]
  have := run_on (H := fun x t => lawWith (above loads c g) (inward j x) t) (H' := under (below g) (native loads c j))
    (Rel := fun (u : Looks × Sheet T N D F × τ) (u' : Real T N D F × Looks × Cover × Edges × τ) =>
      u.2 = ((bad, L, S.set j (d, some u'.1), l), u'.2.2.2.2) ∧ u'.2.2.1 = k ∧ u'.2.2.2.1 = b ∧ Tabs o u.1 u'.2.1 b ∧
        ∀ i z, S.length ≤ i → u'.2.1 (i, z) = none) ?_ few (s := (a, (bad, L, S, l), t)) (t := (s, a', k, b, t))
    ⟨by rw [← nth, List.set_getElem_self], rfl, rfl, tabs, fresh⟩
  · exact fun G G' one le => (this G _ one fun r r' e => le _ _ e).trans_eq (congrArg (1 * · + 0) (mean_map ..).symm)
  rintro ((y | σ) | z) q ⟨a, _⟩ ⟨s, a', _, _, t⟩ ⟨rfl, rfl, rfl, tabs, fresh⟩
  · rw [inward_game y q (List.getElem?_set_self lt), under, native, below_down, Option.elim_some, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact map_same _ fun r _ => ⟨rfl, by simp only [comp_apply, List.set_set], rfl, rfl, tabs, fresh⟩
  · rw [under, native, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, tabs, fresh⟩
  · have e : a (j, z) = a' (j, z) := (tabs j z).trans (if_neg n)
    rw [inward, lawWith_call, under, native, lawWith_map, lawWith_call, PMF.map_comp]
    rw [← PMF.map_id (above loads c g _ _)]
    refine Coupled.map (draw_alike (Z := Look) (Z' := Look) (z := (j, z)) (z' := (j, z)) (a := a) (b := a') e (fun _ => ?_) fun _ _ _ p p' => ?_)
    exacts [⟨rfl, rfl, rfl, rfl, tabs, fresh⟩, ⟨rfl, rfl, rfl, rfl, Tabs.other tabs n p p', fun i y le =>
      (p'.2 (i, y) fun w => by cases w; omega).trans (fresh i y le)⟩]
end Graupel.Adaptive.Keygen.ManyBack.Part
