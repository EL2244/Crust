import RobustTables.Proof.Luck.Flat

/-! # Second preimages of tags: the potential on the table -/
noncomputable section
namespace RobustTables.Luck.Tags
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}

/-- The cell is a tag on a view that meets `K`. -/
def tagAt (K : View p → Prop) : Cell X → Prop | .inl (.inr (.inl (.tag v ..))) => K v | _ => False
/-- All cells but tags are fixed. -/
def Plain (z : Cell X) : Prop := ¬ tagAt (fun _ => True) z
/-- A view, a position, an owner and a key. -/
abbrev Place (X : Firm p) := View p × Fin 16 × p.Party × X.Keyed
abbrev cell (x : Place X) : Cell X := aft (.tag x.1 x.2.1 x.2.2.1 x.2.2.2)
def seen (T : Tabs X) (x : Place X) : Option Tag := T (cell x)
theorem cell_inj {x y : Place X} (h : cell x = cell y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simpa [cell, aft] using h
theorem not_plain (x : Place X) : ¬ Plain (cell x) := fun h => h trivial
theorem exists_cell {z : Cell X} (h : ¬ Plain z) : ∃ y, z = cell y := by
  rcases z with ((z | (z | z)) | z) <;> try exact (h id).elim
  cases z with
  | tag v i j k => exact ⟨(v, i, j, k), rfl⟩
  | _ => exact (h id).elim
theorem seen_update [DecidableEq (Cell X)] (T : Tabs X) (x y : Place X) (v : Tag) : seen (update T (cell y) (some v)) x = if x = y then some v else seen T x := by
  unfold seen; split
  · subst x; exact update_self ..
  · exact update_of_ne (fun e => ‹¬ x = y› (cell_inj e)) ..
theorem seen_grown {T T' : Tabs X} (h : Grown T T') {x : Place X} {a : Tag} (e : seen T x = some a) : seen T' x = some a := h _ _ e

/-- The chance of one tag. -/
@[irreducible] def one : ℝ≥0∞ := (2 ^ 128)⁻¹
theorem mean_tag (b : Tag) : mean (unif Tag) (fun v => ind (v = b)) = one := by
  rw [mean_ind_eq, unif_apply, one]
  have : Fintype.card Tag = 256 ^ 16 := by simp [Tag]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem mean_tsum {ι : Type} (l : PMF α) (f : ι → α → ℝ≥0∞) : mean l (fun a => ∑' x, f x a) = ∑' x, mean l (f x) := by
  unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm

variable (G : Place X → Prop) (t : Place X → Place X)
/-- The cost of a false key: its chance to meet the tag of the true key. -/
def cost (T : Tabs X) (x : Place X) : ℝ≥0∞ :=
  if G x ∧ x ≠ t x then (seen T x).elim 0 fun a => (seen T (t x)).elim one fun b => ind (a = b) else 0
def total (T : Tabs X) : ℝ≥0∞ := ∑' x, cost G t T x
/-- A false key has the tag of the true one. -/
def Twin (T : Tabs X) : Prop := ∃ x a, G x ∧ x ≠ t x ∧ seen T x = some a ∧ seen T (t x) = some a
variable {G t}
theorem Twin.grown {T T' : Tabs X} (h : Twin G t T) (l : Grown T T') : Twin G t T' :=
  let ⟨x, a, h1, h2, h3, h4⟩ := h; ⟨x, a, h1, h2, seen_grown l h3, seen_grown l h4⟩
theorem Twin.one_le {T : Tabs X} (h : Twin G t T) : 1 ≤ total G t T := by
  obtain ⟨x, a, h1, h2, h3, h4⟩ := h
  refine le_trans ?_ (ENNReal.le_tsum x)
  simp [cost, h1, h2, h3, h4, ind_pos]
theorem total_empty : total G t (fun _ => none) = 0 := by simp [total, cost, seen]
theorem cost_new (l : PMF Tag) (hl : ∀ b, mean l (fun v => ind (v = b)) ≤ one) (T : Tabs X) (y : Place X) (hy : seen T y = none)
    (U : Tag → Tabs X) (hU : ∀ v x, seen (U v) x = if x = y then some v else seen T x) (x : Place X) :
    mean l (fun v => cost G t (U v) x) ≤ cost G t T x + if x = y then ind (y ≠ t y) * one else 0 := by
  unfold cost
  by_cases hx : G x ∧ x ≠ t x
  · simp only [if_pos hx, hU]
    by_cases e : x = y
    · subst e
      simp only [if_true, if_neg hx.2.symm, hy, Option.elim_none, Option.elim_some, zero_add, ind_pos hx.2, one_mul]
      cases seen T (t x) with
      | none => simp only [Option.elim_none, mean_const, le_refl]
      | some b => exact hl b
    · simp only [if_neg e, add_zero]
      by_cases e' : t x = y
      · simp only [e', if_true, hy]
        cases seen T x with
        | none => simp only [Option.elim_none, mean_const, le_refl]
        | some a => exact (mean_congr l fun v _ => ind_congr eq_comm).le.trans (hl a)
      · simp only [if_neg e', mean_const, le_refl]
  · simp only [if_neg hx, mean_const, zero_le]

variable (H : Bytes → Out) (ν : Shares → PMF Pair) (g : X.Fixed)
/-- The host with tags drawn as they are read. -/
abbrev tagged : Host X := mixed (cellLaw H ν) Plain g
/-- One call raises the mean only at an empty cell of a false key. -/
theorem total_call (z : Cell X) (T : Tabs X) :
    mean (tagged H ν g z T) (fun r => total G t r.2) ≤ total G t T + ind (∃ y, z = cell y ∧ seen T y = none ∧ y ≠ t y) * one := by
  by_cases hz : Plain z
  · rw [tagged, mixed_fixed _ _ _ hz, mean_pure]; exact le_self_add
  obtain ⟨y, rfl⟩ := exists_cell hz
  cases e : T (cell y) with
  | some v => rw [tagged, mixed_some _ _ _ hz e, mean_pure]; exact le_self_add
  | none =>
    rw [tagged, mixed_none _ _ _ hz e, mean_map]
    have law : cellLaw H ν (cell y) = unif Tag := rfl
    have hl : ∀ b, mean (cellLaw H ν (cell y)) (fun v => ind (v = b)) ≤ one := fun b => by rw [law]; exact (mean_tag b).le
    generalize cellLaw H ν (cell y) = l at hl
    refine (mean_tsum l _).le.trans ?_
    refine (ENNReal.tsum_le_tsum (cost_new (G := G) (t := t) l hl T y e
      (fun v => @update _ _ (fun _ _ => propDecidable _) T (cell y) (some v)) fun v x => @seen_update _ _ (fun _ _ => propDecidable _) T x y v)).trans ?_
    rw [ENNReal.tsum_add, tsum_ite_eq]
    exact add_le_add le_rfl (mul_le_mul_left (ind_mono fun h => ⟨y, rfl, e, h⟩) _)
/-- Code with at most `n` calls for tags. -/
theorem total_calls {c : X.Whole α} {n : ℕ} (hc : Law.Calls (fun z => decide (tagAt (fun _ => True) z)) c n) (T : Tabs X) :
    mean (lawWith (tagged H ν g) c T) (fun r => total G t r.2) ≤ total G t T + n * one := by
  refine mean_lawWith_le_calls (h := tagged H ν g) (Ψ := total G t) (Inv := fun _ _ => True) (c := fun z => decide (tagAt (fun _ => True) z))
    (fun _ _ _ _ _ _ _ => trivial) (fun z T _ _ _ => (total_call H ν g z T).trans (add_le_add le_rfl (mul_le_mul_left ?_ _))) hc hc trivial
  by_cases h : ∃ y, z = cell y ∧ seen T y = none ∧ y ≠ t y
  · obtain ⟨y, rfl, -⟩ := h
    rw [decide_eq_true (p := tagAt (fun _ => True) (cell y)) trivial]
    exact (ind_le_one _).trans (by simp)
  · rw [ind_neg h]; exact zero_le

/-- A test on a list of entries, each of which keeps the mean and holds only with `B`. -/
theorem mean_anyOf {h : Host X} {Ψ : Tabs X → ℝ≥0∞} {I B : Tabs X → Prop} (hB : ∀ T, B T → 1 ≤ Ψ T) (l : List β) (f : β → X.Whole Prop)
    (hf : ∀ e ∈ l, ∀ T, I T → mean (lawWith h (f e) T) (fun r => Ψ r.2) ≤ Ψ T ∧ ∀ r ∈ (lawWith h (f e) T).support, I r.2 ∧ (r.1 ∨ B T → B r.2))
    {T : Tabs X} (hT : I T) : mean (lawWith h (anyOf l f) T) (fun r => ind r.1) ≤ Ψ T := by
  have key : ∀ T, I T → mean (lawWith h (l.mapM f) T) (fun r => Ψ r.2) ≤ Ψ T ∧
      ∀ r ∈ (lawWith h (l.mapM f) T).support, (∃ x ∈ r.1, x) ∨ B T → B r.2 := by
    induction l with
    | nil =>
      intro T _
      refine ⟨(mean_lawWith_pure h _ _ _).le, fun r hr => ?_⟩
      rw [List.mapM_nil, mem_lawWith_pure] at hr; subst hr; simp
    | cons e l ih =>
      intro T hT
      have ih := ih fun e he => hf e (List.mem_cons_of_mem _ he)
      obtain ⟨m, s⟩ := hf e List.mem_cons_self T hT
      rw [List.mapM_cons]
      refine ⟨?_, fun r hr hb => ?_⟩
      · rw [mean_lawWith_seq]
        refine (mean_mono _ fun y hy => ?_).trans m
        rw [mean_lawWith_seq]
        exact (mean_mono _ fun _ _ => (mean_lawWith_pure h _ _ _).le).trans (ih _ (s y hy).1).1
      · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
        rw [mem_lawWith_pure] at hr; subst hr
        refine (ih _ (s y hy).1).2 w hw ?_
        rcases hb with ⟨x, hx, hx'⟩ | hb
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inr ((s y hy).2 (.inl hx'))
          · exact .inl ⟨x, hx, hx'⟩
        · exact .inr ((s y hy).2 (.inr hb))
  rw [anyOf, mean_lawWith_map]
  refine (mean_mono _ fun r hr => ?_).trans (key T hT).1
  by_cases e : ∃ x ∈ r.1, x
  · exact (ind_le_one _).trans (hB _ ((key T hT).2 r hr (.inl e)))
  · simp [ind_neg e]

end RobustTables.Luck.Tags
