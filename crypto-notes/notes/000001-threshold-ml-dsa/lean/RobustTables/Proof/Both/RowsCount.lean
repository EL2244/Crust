import RobustTables.Proof.Both.RowsShape

/-! # The account of a run keeps to the caps -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Affine)

theorem sum_le {T : Type} {l : List T} {f : T → ℕ} {n : ℕ} (h : ∀ y ∈ l, f y ≤ n) : (l.map f).sum ≤ l.length * n := by
  simpa using List.sum_le_card_nsmul (l.map f) n (List.forall_mem_map.2 h)
theorem length_flat {T T' : Type} {l : List T} {f : T → List T'} {n : ℕ} (h : ∀ y ∈ l, (f y).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]; exact sum_le h
theorem length_range {T : Type} (n : ℕ) (f : ℕ → T) : ((List.range n).map f).length = n := by rw [List.length_map, List.length_range]

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (b : Name) (j : p.Party) (u : J.R.Sight)
theorem drop_le (ok : J.R.Ok) (n : ℕ) : (((J.R.blocks b).getD []).drop n).prod ≤ 8 ^ J.R.deep := by
  have := ok.blocks b
  cases e : J.R.blocks b with
  | none => simpa using Nat.one_le_pow _ _ (by norm_num)
  | some l =>
    simp only [e] at this
    refine (List.prod_le_pow_card _ 8 fun k hk => (this.2.1 k (List.mem_of_mem_drop hk)).2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans this.1
theorem count_element (ok : J.R.Ok) (m : J.R.Msg) (x : J.R.Pos) :
    (onElement b j u m x).prods.length ≤ (X.attempts b).length * 2816 + Fintype.card X.R.Slot * 8 ^ J.R.deep := by
  rcases x with x | i | s
  · refine le_add_right ((length_flat (n := 2816) fun a _ => ?_).trans (Nat.mul_le_mul_right _ (List.length_filter_le ..)))
    simp only [List.length_append, List.length_ofFn, le_refl]
  · refine le_add_left ((length_flat fun s _ => (length_range _ _).le.trans (drop_le b ok _)).trans ?_)
    rw [length_toList, card_univ]
  · exact Nat.zero_le _
theorem count_entry (e : J.R.Λ) :
    ((onEntry b j u e).1.map (·.prods.length)).sum + (onEntry b j u e).2.prods.length ≤ Fintype.card X.R.Slot * (Fintype.card X.R.Slot + 2817) := by
  unfold onEntry
  dsimp only
  split
  · rw [List.map_nil, List.sum_nil, zero_add]
    refine (length_flat (n := Fintype.card X.R.Slot + 2817) fun s _ => ?_).trans (by rw [length_toList, card_univ])
    rw [List.length_map, length_toList, card_univ, Fintype.card_option]
    omega
  · simp only [List.map_map, comp_def, List.length_map, List.length_range, List.length_zipIdx, length_toList, card_univ, List.map_const', List.sum_replicate,
      smul_eq_mul]
    rw [← mul_add_one]
    exact Nat.mul_le_mul_left _ (by omega)
/-- The rows and the products of the account of a run. -/
theorem count_run (ok : J.R.Ok) (r : J.Record) (len : r.said.length ≤ J.R.deep + 2) : let x := onRun b j r .word
    x.rows.length ≤ elements J + 1 ∧ x.products.length ≤ products J b := by
  generalize hs : (r.said.flatMap fun y => (univ.toList.filter fun x => decide (j ∈ (y.1.frame b x).P)).map (onElement b j y.1 y.2)) = sent
  have few : sent.length ≤ elements J := hs ▸ (length_flat fun y _ => by
    rw [List.length_map]; exact (List.length_filter_le ..).trans (by rw [length_toList, card_univ])).trans (Nat.mul_le_mul_right _ len)
  have each : (sent.map (·.prods.length)).sum ≤ elements J * ((X.attempts b).length * 2816 + Fintype.card X.R.Slot * 8 ^ J.R.deep) := by
    refine (sum_le fun q hq => ?_).trans (Nat.mul_le_mul_right _ few)
    obtain ⟨y, -, h⟩ := List.mem_flatMap.1 (hs ▸ hq)
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact count_element b j _ ok _ x
  simp only [length_products, onRun, hs, products, List.length_append, List.length_map, List.map_append, List.sum_append, List.map_map, comp_def]
  cases r.entry with
  | none => simp only [Option.map_none, Option.getD_none, Option.toList_none, List.length_nil, List.map_nil, List.sum_nil]; omega
  | some e =>
    simp only [Option.map_some, Option.getD_some, Option.toList_some, List.length_singleton, List.map_singleton, List.sum_singleton]
    exact ⟨by omega, by rw [add_left_comm]; exact add_le_add each (count_entry b j r.now e)⟩

theorem roomyAdmitted : RoomyAdmitted := fun p X J _ _ C b j r ok room len => by
  obtain ⟨rows, count⟩ := count_run b j ok.course r len
  refine (RobustTables.runAdmitted p X J C ok).1 b j r ?_ room.wide (room.blocks b _ count)
  have := room.rows
  have := inner_run b j r
  rw [length_all]
  omega
theorem widerAdmitted : WiderAdmitted := fun p X J _ _ C C' ε a F j c fine ok => by
  obtain ⟨valid, straight, deep, inner⟩ := Sworn.shapes p X J.Y C C' ε a F j c fine ok.ledger
  exact (RobustTables.runAdmitted p X J C ok).2 _ valid straight deep fun r => by rw [(inner r).1]; exact Nat.zero_le _

end RobustTables.Rowing
