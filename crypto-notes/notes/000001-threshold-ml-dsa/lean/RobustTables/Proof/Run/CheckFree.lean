import RobustTables.Proof.Run.CheckValues

/-! # The run for `u`: coins rarely free a false reply

The state of a transcript is the error of the claim after the levels so far. -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]
  {u u' : Y.Sight} {v : Under} {μ : Y.Masks} {b : Name} {l : List ℕ}

/-- The length of the vectors after `n` levels. -/
def lengthAt (Y : X.Course) (b : Name) (n : ℕ) : ℕ := if Y.blocks b = none then 2816 else ((levels Y b).drop n).prod
/-- Some `e_u` of the first reply is false. -/
def Misses (u : Y.Sight) (v : Under) (b : Name) : Prop := ∃ a ∈ X.attempts b, u.first.1 a ≠ reply v a
/-- The first reply is false, and the error after the levels so far is zero. -/
def Free (v : Under) (μ : Y.Masks) (b : Name) (g : Y.Dg) (t : List (Y.Reply × Y.Coins)) : Prop :=
  let u : Y.Sight := ⟨g, g, t⟩; let n := min (t.length - 1) (levels Y b).length
  t ≠ [] ∧ Misses u v b ∧ (foldedV u v μ b (levels Y b) n).error (lengthAt Y b n) = 0

theorem le_lengthAt (ok : Y.Ok) : 2816 ≤ lengthAt Y b 0 := by
  unfold lengthAt
  cases hl : Y.blocks b with
  | none => simp
  | some l => simpa [levels_eq hl] using (blocks_ok ok hl).2.2.le

/-- A whole view with a false first reply and tested wires of zero is free. -/
theorem free_of_wires (len : u.said.length = Sight.rounds Y b) (h : Misses u v b) (z : wires u v μ b = 0) : Free v μ b u.name u.said := by
  have same (n) : foldedV ⟨u.name, u.name, u.said⟩ v μ b (levels Y b) n = foldedV u v μ b (levels Y b) n := foldedV_congr fun _ _ => rfl
  cases hl : Y.blocks b with
  | none =>
    simp only [Sight.rounds, hl, Option.elim] at len
    refine ⟨List.ne_nil_of_length_pos (by omega), h, ?_⟩
    have := congrFun z none
    simp only [wires, testedV, hl] at this
    simp only [same, len, lengthAt, hl, if_true, Nat.sub_self, Nat.zero_min]
    exact this
  | some l =>
    simp only [Sight.rounds, hl, Option.elim] at len
    refine ⟨List.ne_nil_of_length_pos (by omega), h, ?_⟩
    simp only [same]
    simp only [levels_eq hl, lengthAt, hl, reduceCtorEq, if_false, len, show min (l.length + 2 - 1) l.length = l.length by omega, List.drop_length, List.prod_nil]
    refine Proof.Chain.error_of_tested _ (u.opened b) fun i => ?_
    simpa only [wires, testedV, hl, Pi.zero_apply] using congrFun z i

/-- The weights free a false first reply with chance at most two over the number of residues. -/
theorem weights_free (ok : Y.Ok) (e e' : Name → Fin 256 → Short) (h : ∃ a ∈ X.attempts b, e' a ≠ e a) :
    mean (unif ((Y.A → Y.Λ) × (Y.B → Y.Λ))) (fun α => ind (∑ a ∈ (X.attempts b).toFinset, ∑ c,
      α.1 (Y.pair (Y.group a, Y.slotOf a, c)).1 * α.2 (Y.pair (Y.group a, Y.slotOf a, c)).2 * Y.emb (X.R.up₁ (e a c - e' a c)) = 0)) ≤ 2 / residues Y.Λ := by
  let S := (X.attempts b).toFinset
  let pair : S × Fin 256 ↪ Y.A × Y.B := ⟨fun y => Y.pair (Y.group y.1, Y.slotOf y.1, y.2), fun y y' k => by
    have := ok.pair k
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext (((ok.layout b).2 _ (List.mem_toFinset.1 y.1.2)).2.2 _ (List.mem_toFinset.1 y'.1.2) this.1 this.2.1)) this.2.2⟩
  have ne : (fun y : S × Fin 256 => Y.emb (X.R.up₁ (e y.1 y.2 - e' y.1 y.2))) ≠ 0 := fun k => by
    obtain ⟨a, ha, ne⟩ := h
    refine ne (funext fun c => (sub_eq_zero.1 (ok.ring.1 ?_)).symm)
    simpa using congrFun k (⟨a, List.mem_toFinset.2 ha⟩, c)
  refine le_trans (le_of_eq (mean_congr _ fun α _ => ind_congr ?_)) ((SeedEngine.Proof.weights _ _ _ _ _ ne).1 pair)
  rw [Fintype.sum_prod_type, ← sum_coe_sort]
  rfl

theorem rounds_free (ok : Y.Ok) (g : Y.Dg) (t : List (Y.Reply × Y.Coins)) (e : Y.Reply) (h : ¬ Free v μ b g t) :
    mean (unif Y.Coins) (fun c => ind (Free v μ b g (t ++ [(e, c)]))) ≤ 14 / residues Y.Λ := by
  rcases t with _ | ⟨y, t⟩
  · let e' := (Sight.first ⟨g, g, [(e, 0)]⟩).1
    have first (c : Y.Coins) : (Sight.first ⟨g, g, [(e, c)]⟩).1 = e' := by cases e <;> rfl
    by_cases m : ∃ a ∈ X.attempts b, e' a ≠ reply v a
    · rw [mean_unif_prod]
      refine le_trans (mean_mono _ fun α _ => mean_le _ fun z _ => ind_mono fun k => ?_) ((weights_free ok (reply v) e' m).trans (by gcongr; norm_num))
      have := k.2.2
      simp only [List.nil_append, List.length_singleton, Nat.sub_self, Nat.zero_min, foldedV] at this
      rw [startV_error (o := 0) ok (le_lengthAt ok), errorAt] at this
      simpa only [first, Sight.weight, List.head?_cons, Option.map_some, Option.getD_some] using this
    · exact mean_le _ fun c _ => (ind_neg fun k => m (first c ▸ k.2.1)).le.trans zero_le
  · have same (c : Y.Coins) {n} (hn : n ≤ t.length) : foldedV ⟨g, g, y :: t ++ [(e, c)]⟩ v μ b (levels Y b) n = foldedV ⟨g, g, y :: t⟩ v μ b (levels Y b) n :=
      foldedV_congr fun k hk => List.getElem?_append_left (by simp; omega)
    by_cases m : Misses ⟨g, g, y :: t⟩ v b
    · have err := fun k => h ⟨List.cons_ne_nil _ _, m, k⟩
      simp only [List.length_cons, Nat.add_sub_cancel] at err
      by_cases lt : t.length < (levels Y b).length
      · obtain ⟨l, hl⟩ : ∃ l, Y.blocks b = some l := by
          cases k : Y.blocks b with
          | none => simp [levels, k] at lt
          | some l => exact ⟨l, rfl⟩
        simp only [levels_eq hl] at lt same err
        simp only [min_eq_left lt.le, lengthAt, hl, reduceCtorEq, if_false, levels_eq hl, drop_prod lt] at err
        have r := block_mem ok hl lt
        rw [mean_unif_prod]
        refine mean_le _ fun β _ => le_trans (mean_ind_mono _ fun z _ k => ?_) (SeedEngine.Proof.levelSound _ _ _ ok.ring.2.1 _ _ r.1 r.2 _ default
          (fun m => maskAt μ t.length m + Sight.kept ⟨g, g, y :: t ++ [(e, 0)]⟩ t.length m) (.inl err))
        have := k.2.2
        simp only [levels_eq hl, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, zero_add, min_eq_left (Nat.succ_le_of_lt lt),
          lengthAt, hl, reduceCtorEq, if_false, foldedV, same _ le_rfl] at this
        have at' (c : Y.Coins) : (y :: t ++ [(e, c)])[t.length + 1]? = some (e, c) := by simp
        have kept : Sight.kept ⟨g, g, y :: t ++ [(e, β, z)]⟩ t.length = Sight.kept ⟨g, g, y :: t ++ [(e, 0)]⟩ t.length := by
          funext m; simp only [Sight.kept, at']; cases e <;> rfl
        simpa only [kept, Sight.coin, at', Option.map_some, Option.getD_some] using this
      · refine mean_le _ fun c _ => (ind_neg fun k => err ?_).le.trans zero_le
        have := k.2.2
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, zero_add] at this
        rw [min_eq_right (by omega), same c (by omega)] at this
        rwa [min_eq_right (by omega)]
    · exact mean_le _ fun c _ => (ind_neg fun k => m k.2.1).le.trans zero_le

end RobustTables.Run
