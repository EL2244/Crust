import ExactSeeds.SlotBatch.Witness.Frame
/-! # An order of Table 1 with this frame has the sizes, slots and bundles that the engine asks for -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Room
open Classical Finset Function Batch Lines Prep Prep.Design
open SeedEngine (Setting)
open ExactSeeds.Prep.Witness (entries_le_sum)
open scoped BigOperators

variable {N : ℕ} {D : Design N} (R : Room D) {y : D.Order} {Λ : D.Pattern} {node : D.Node → D.base.σ}
theorem placed_any {P : D.setting.Program} {k} {w : D.setting.Wire k} (h : P.Placed False w) (b : Prop) : P.Placed b w :=
  ⟨h.1, fun _ l => l.elim⟩
/-- **An order of Table 1 with this frame has the sizes, slots and bundles that the engine asks for,** in each profile with rows in all rings. The levels
hold all products, or there is no level and `3 f + 1` holders test the rows at once. -/
theorem framed_shape (slots : InSlots) (table : (framed R y).Table Λ node) (near : ∀ p ∈ y.r.attempts, p.1.2 < D.n ∧ p.2.2 < D.n)
    (apart : ∀ l d, y.leader l d ≠ y.further l) {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ)
    (nums : ∀ j, #((program y).numbers j) ≤ 2 ^ 20)
    (rows : if D.base.top = 0 then 3 * D.base.f + 1 ≤ Fintype.card D.base.H else
      384 * D.n + Fintype.card D.base.H * SeedEngine.parts D.base.deep + ∑ x, (D.prods y.r x).length < 8 ^ D.base.top)
    (long : ∀ m, ¬ (D.base.modulus m).bits < 23 := by intro m; cases m <;> exact Nat.lt_irrefl 23) :
    (program (framed R y)).Shape X := by
  obtain ⟨forms, bits, sides, outs⟩ := slots N D _ Λ node table near
  exact {
    short := fun m h => absurd h (long m)
    preparers := ⟨Subset.rfl, R.many⟩
    places := fun p => by
      obtain ⟨le, a⟩ := R.framed_rounds y apart p
      have b := forms p
      have c := R.framed_checks y (D.setting.sort p)
      refine ⟨?_, le⟩
      unfold Setting.Program.Fitted
      generalize (program (framed R y)).role p = x at a b
      cases x with
      | idle => exact a
      | input | note => exact ⟨a, mem_univ _⟩
      | kept S φ | opened S φ =>
        exact ⟨a.1, a.2 ▸ framed_panel .., ⟨fun t ht => ⟨placed_any (b.1 t ht).1.2 _, placed_any (b.1 t ht).2.1.2 _, (b.1 t ht).2.2⟩,
          fun w hw => placed_any (b.2 w hw).2 _⟩, c⟩
      | loose => exact a.elim
      | sum => exact ⟨a.1, subset_univ _, b, fun _ => a.2⟩
    depth := le_trans (by omega) R.times.2
    claims := fun c => c.elim
    outputs := fun s o u h => by
      refine ⟨outs s o u h, ?_⟩
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 hv).2
      nofun
    link := fun _ => ⟨(R.times.1.1 .nonce).1.trans (R.times.1.1 .nonce).2, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
    dealers := fun j _ => by
      have spec {x l} (h : (program (framed R y)).leafAt j x = some l) : own (program y) j l ∧ (position R l).toList = x := by
        change (if h : ∃ l, own (program y) j l ∧ (position R l).toList = x then some h.choose else none) = _ at h
        split_ifs at h with e
        exact Option.some.inj h ▸ e.choose_spec
      rw [framed_uses]
      refine ⟨mem_univ _, nums j, le_rfl, fun l hl => ⟨?_, fun i => ⟨bits j l i, framed_known R y (mem_filter.1 hl).2 i⟩⟩,
        fun x l h => (spec h).1, fun l h => ⟨(position R l).toList, ⟨(position R l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
      · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
        change (if _ then _ else _) ≤ _
        split_ifs
        exacts [le_rfl, Nat.zero_le _]
      · have e : ∃ l', own (program y) j l' ∧ (position R l').toList = (position R l).toList := ⟨l, h, rfl⟩
        exact (dif_pos e).trans (congrArg some ((position R).injective (List.Vector.toList_injective e.choose_spec.2)))
    sides := sides
    wide := ⟨Subset.rfl, R.many⟩
    narrow := ⟨Subset.rfl, R.more⟩
    rowed := fun _ _ _ => rowed ▸ mem_univ _
    lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
    blocks := fun _ => ⟨List.length_replicate.le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => rowed ▸ mem_univ _⟩
    folds := fun c o W v s => by
      split_ifs at rows with flat
      · exact (if_neg fun e : (program (framed R y)).Folds c => e ((List.replicate_eq_nil_iff _).2 flat)).mpr (.inr rows)
      have le := entries_le_sum (program (framed R y)) c o W v s _ (row_le R y c o W v)
      rw [show (program (framed R y)).lines = univ.toList from rfl, sum_map_toList] at le
      rw [if_pos (show (program (framed R y)).Folds c from fun e => flat (List.replicate_eq_nil_iff _ |>.1 e))]
      intro i hi
      refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
      exact (((hi.trans le).trans (sum_rowProducts y)).trans_lt rows).trans_eq (List.prod_replicate ..).symm
    packs := fun p b h => by
      refine ⟨R.spare _ rfl, ?_⟩
      have a := Lanes.round_eq (P := program y) (P' := program (framed R y)) rfl rfl h
      have c : (program (framed R y)).Checked p := framed_checked R y ▸ (Lanes.bundle_some (P := program y) h).1
      have f := forms p
      unfold Setting.Program.Packs
      rcases c with ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩ <;> rw [e] at f ⊢ <;>
        exact ⟨a, fun t ht => ⟨(f.1 t ht).1.1, (f.1 t ht).2.1.1, (f.1 t ht).2.2⟩, fun w hw => (f.2 w hw).1⟩ }
/-- **Each packed value reads back,** and the index of its bundle is below the number of bundles that the places of its kind, round and slot
fill. -/
theorem framed_back (p b) (h : (program (framed R y)).bundle p = some b) :
    (∀ τ : D.setting.Replies, R.lanes.value (program y) p b ((program (framed R y)).joined b (fun x => (D.setting.kind _).up (τ x))
      ((program (framed R y)).maskSlot p)) = τ p) ∧
    ∃ i, R.lanes.name (D.setting.sort p) (D.when y.r p) i = some b ∧
      i * R.lanes.lanes (D.setting.sort p) < #(Lanes.mates (program y) p) :=
  let ⟨c, e⟩ := Lanes.bundle_some (P := program y) h
  ⟨Lanes.value_joined (P := program y) rfl rfl rfl h, _, e, (Nat.div_mul_le_self ..).trans_lt (Lanes.rank_lt c)⟩
end ExactSeeds.SlotBatch.Witness.Room
