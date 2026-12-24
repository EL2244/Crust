import Pingo.Engine.Statement.Coin
import Pingo.Engine.Proof.Basic
/-! The circuit for the coin: its order, its counts, and that each place reads earlier rounds only. -/
noncomputable section
namespace Pingo.Engine.Proof.Wires
open Function
variable {T' nE far : ℕ}

theorem cell_nodup : Cell.all.Nodup := by decide +kernel
theorem cell_length : Cell.all.length = 61 := by decide +kernel
theorem name_mem (c : CellName) : c ∈ CellName.all := by cases c <;> simp [CellName.all]
theorem cell_mem (c : Cell) : c ∈ Cell.all := List.mem_filterMap.2 ⟨c.1, name_mem _, by simp [c.2]⟩

/-- The test on one term of a form of a table: a shown value comes from an earlier round. -/
def earlier (c : Cell) : Src (Fin 4 ⊕ Fin 43) Cell → Bool
  | .shown q => q.1.round < c.1.round
  | _ => true
def readsOk (t : Coin.Table) : Bool := Cell.all.all fun c =>
  ((c.1.prods t).all fun p => p.1.all (earlier c) && p.2.all (earlier c)) && (c.1.lin t).all (earlier c) &&
    1 ≤ c.1.round && c.1.round ≤ 12
theorem readsOk_low : readsOk Coin.low = true := by decide +kernel
theorem readsOk_high : readsOk Coin.high = true := by decide +kernel
theorem readsOk_table (tb : Fin 2) : readsOk (tableOf tb) = true := by
  unfold tableOf; split_ifs; exacts [readsOk_low, readsOk_high]
theorem cell_reads (tb : Fin 2) (c : Cell) :
    (∀ p ∈ c.1.prods (tableOf tb), (∀ s ∈ p.1, earlier c s) ∧ ∀ s ∈ p.2, earlier c s) ∧
      (∀ s ∈ c.1.lin (tableOf tb), earlier c s) ∧ 1 ≤ c.1.round ∧ c.1.round ≤ 12 := by
  have := List.all_eq_true.1 (readsOk_table tb) c (cell_mem c)
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] using this
theorem prods_low : (Cell.all.map fun c => (c.1.prods Coin.low).length).sum = 103 := by decide +kernel
theorem prods_high : (Cell.all.map fun c => (c.1.prods Coin.high).length).sum = 103 := by decide +kernel

theorem mem_lift {tb : Fin 2} {w : Local} {s : Src (In (FairBit nE) T') (Place T' nE)} (h : s ∈ lift tb w) :
    s = .one ∨ (∃ i, s = .drawn (.inl i)) ∨ ∃ c, .shown c ∈ w ∧ s = .shown (.cell tb c) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  cases a with
  | one => exact .inl rfl
  | drawn i => exact .inr (.inl ⟨_, rfl⟩)
  | shown c => exact .inr (.inr ⟨c, ha, rfl⟩)
theorem mem_chain {n : ℕ} {s : Src (In (FairBit nE) T') (Place T' nE)} (h : s ∈ chainWire n) : ∃ i, s = .drawn (.inl i) := by
  unfold chainWire at h; split_ifs at h
  · exact ⟨_, List.mem_singleton.1 h⟩
  · cases h
theorem mem_q {n : ℕ} {s : Src (In (FairBit nE) T') (Place T' nE)} (h : s ∈ qWire n) :
    s = .one ∨ (∃ i, s = .drawn (.inl i)) ∨ ∃ k, s = .shown (.q k) ∧ k.val + 2 = n := by
  match n with
  | 0 => exact .inl (List.mem_singleton.1 h)
  | 1 => exact .inr (.inl (mem_chain h))
  | n + 2 =>
    simp only [qWire] at h; split_ifs at h
    · exact .inr (.inr ⟨_, List.mem_singleton.1 h, rfl⟩)
    · cases h
theorem mem_e {l : ℕ} {s : Src (In (FairBit nE) T') (Place T' nE)} (h : s ∈ eWire far l) :
    s = .one ∨ (∃ i, s = .drawn (.inl i)) ∨ (∃ tb c, s = .shown (.cell tb c)) ∨ (8 ≤ l ∧ ∃ k, s = .shown (.q k)) := by
  have q : ∀ n, 8 ≤ l → s ∈ qWire n → _ := fun n hl k => (mem_q k).imp_right (Or.imp_right fun ⟨k, e, _⟩ =>
    (Or.inr ⟨hl, k, e⟩ : (∃ tb c, s = Src.shown (Place.cell tb c)) ∨ (8 ≤ l ∧ ∃ k, s = Src.shown (Place.q k))))
  unfold eWire at h
  split_ifs at h with a b c
  · exact (mem_lift h).imp_right (Or.imp_right fun ⟨c, _, e⟩ => .inl ⟨_, c, e⟩)
  · exact (mem_lift h).imp_right (Or.imp_right fun ⟨c, _, e⟩ => .inl ⟨_, c, e⟩)
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨n, -, h⟩ := List.mem_flatMap.1 h
      exact (List.mem_append.1 h).elim (q _ (by omega)) (q _ (by omega))
    · exact q _ (by omega) h
  · rw [List.append_nil] at h
    obtain ⟨n, -, h⟩ := List.mem_flatMap.1 h
    exact (List.mem_append.1 h).elim (q _ (by omega)) (q _ (by omega))
theorem mem_column {l : Fin 13} {s : Src (In (FairBit nE) T') (Place T' nE)} (h : s ∈ column l) :
    (∃ a, s = .drawn (.inr (a, l))) ∨ ∃ l' k, s = .shown (.carry l' k) ∧ l'.val + 1 = l.val := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; exact .inl ⟨a, rfl⟩
  · split_ifs at h with a
    · cases h
    unfold carryWire at h
    split_ifs at h
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact .inr ⟨_, k, rfl, by simp only; omega⟩
    · cases h
theorem mem_nth {α : Type} {w : List α} {i : ℕ} {s : α} (h : s ∈ nth w i) : s ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem val_pred {l : Fin 13} (h : l ≠ 0) : (l - 1).val = l.val - 1 := by revert l; decide

/-- All terms of the wires of a place. -/
def Reads' (far : ℕ) (p : Place T' nE) (s : Src (In (FairBit nE) T') (Place T' nE)) : Prop :=
  (∃ t ∈ p.prods far, s ∈ t.1 ∨ s ∈ t.2) ∨ s ∈ p.lin far ∨ ∃ t ∈ p.scaled far, s ∈ t.2

theorem reads_cell {tb c s} (h : Reads' far (.cell tb c : Place T' nE) s) :
    s = .one ∨ (∃ i, s = .drawn (.inl i)) ∨ ∃ c' : Cell, c'.1.round < c.1.round ∧ s = .shown (.cell tb c') := by
  obtain ⟨a, b, -⟩ := cell_reads tb c
  rcases h with ⟨t, ht, h⟩ | h | ⟨t, ht, -⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    rcases h with h | h
    · exact (mem_lift h).imp_right (Or.imp_right fun ⟨c', k, e⟩ => ⟨c', by simpa [earlier] using (a t' ht').1 _ k, e⟩)
    · exact (mem_lift h).imp_right (Or.imp_right fun ⟨c', k, e⟩ => ⟨c', by simpa [earlier] using (a t' ht').2 _ k, e⟩)
  · exact (mem_lift h).imp_right (Or.imp_right fun ⟨c', k, e⟩ => ⟨c', by simpa [earlier] using b _ k, e⟩)
  · cases ht
theorem reads_q {k s} (h : Reads' far (.q k : Place T' nE) s) :
    s = .one ∨ (∃ i, s = .drawn (.inl i)) ∨ ∃ k', s = .shown (.q k') ∧ k'.val < k.val := by
  rcases h with ⟨t, ht, h⟩ | h | ⟨t, ht, -⟩
  · obtain rfl := List.mem_singleton.1 ht
    rcases h with h | h
    · exact (mem_q h).imp_right (Or.imp_right fun ⟨k', e, e'⟩ => ⟨k', e, by omega⟩)
    · exact .inr (.inl (mem_chain h))
  · cases h
  · cases ht
theorem reads_carry {l k s} (h : Reads' far (.carry l k : Place T' nE) s) : s ∈ column l.castSucc := by
  rcases h with ⟨t, ht, h⟩ | h | ⟨t, ht, -⟩
  · obtain rfl := List.mem_singleton.1 ht
    rcases h with h | h <;> rcases List.mem_append.1 h with h | h
    exacts [List.mem_of_mem_take h, mem_nth h, mem_nth h, mem_nth h]
  · exact mem_nth h
  · cases ht
theorem reads_d {l s} (h : Reads' far (.d l : Place T' nE) s) :
    s ∈ column l ∨ s ∈ eWire far l ∨ (l ≠ 0 ∧ (s ∈ column (l - 1) ∨ s ∈ eWire far (l.val - 1))) := by
  by_cases z : l = 0
  · simpa [Reads', Place.prods, Place.lin, Place.scaled, z] using h
  · simp only [Reads', Place.prods, Place.lin, Place.scaled, if_neg z, List.mem_singleton, exists_eq_left,
      List.mem_append] at h
    tauto

theorem place_mem (p : Place T' nE) : p ∈ Place.all T' nE := by
  cases p <;> simp [Place.all, cell_mem]
  omega
theorem place_nodup : (Place.all T' nE).Nodup := by
  have a : ∀ tb, (Cell.all.map (Place.cell tb : Cell → Place T' nE)).Nodup := fun tb =>
    cell_nodup.map fun _ _ e => by simpa using e
  have b : ((List.finRange 12).flatMap fun l => (List.finRange _).map (Place.carry l : _ → Place T' nE)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun l _ => (List.nodup_finRange _).map fun _ _ e => by simpa using e,
      (List.nodup_finRange 12).imp fun {l l'} ne => ?_⟩
    simp only [onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨k, -, rfl⟩ ⟨k', -, e⟩
    cases e; exact ne rfl
  simp only [Place.all, List.nodup_append, a, b, true_and, List.mem_append, List.mem_map, List.mem_flatMap]
  refine ⟨⟨⟨?_, (List.nodup_finRange _).map fun _ _ e => by simpa using e, ?_⟩, ?_⟩,
    (List.nodup_finRange _).map fun _ _ e => by simpa using e, ?_⟩
  · rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ e; cases e
  · rintro _ (⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) _ ⟨c', -, rfl⟩ e <;> cases e
  · rintro _ ((⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) | ⟨c, -, rfl⟩) _ ⟨l, -, c', -, rfl⟩ e <;> cases e
  · rintro _ (((⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) | ⟨c, -, rfl⟩) | ⟨l, -, c, -, rfl⟩) _ ⟨c', -, rfl⟩ e <;> cases e
theorem round_range (h : nE ≤ 21) (p : Place T' nE) : 1 ≤ p.round ∧ p.round ≤ 25 := by
  cases p with
  | cell tb c => have := (cell_reads tb c).2.2; simp only [Place.round]; omega
  | q s => have := s.isLt; simp only [Place.round]; omega
  | carry l k => have := l.isLt; simp only [Place.round]; omega
  | d l => have := l.isLt; simp only [Place.round]; omega
theorem order_nodup : (coinCircuit T' nE far).order.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun r _ => place_nodup.filter _, (List.nodup_range' ..).imp fun {r r'} ne => ?_⟩
  exact List.disjoint_left.2 fun _ a b =>
    ne ((of_decide_eq_true (List.mem_filter.1 a).2).symm.trans (of_decide_eq_true (List.mem_filter.1 b).2))
theorem order_mem (h : nE ≤ 21) (p : Place T' nE) : p ∈ (coinCircuit T' nE far).order :=
  List.mem_flatMap.2 ⟨p.round, by have := round_range h p; simp only [List.mem_range'_1]; omega,
    List.mem_filter.2 ⟨place_mem p, by simp⟩⟩
theorem order_perm (h : nE ≤ 21) : (coinCircuit T' nE far).order.Perm (Place.all T' nE) :=
  (List.perm_ext_iff_of_nodup order_nodup place_nodup).2 fun p => iff_of_true (order_mem h p) (place_mem p)

theorem coin_reads (h : nE ≤ 21) : (coinCircuit T' nE far).Reads := by
  refine ⟨order_nodup, order_mem h, fun _ _ e => Place.d.inj e, round_range h, fun p q u => ?_⟩
  show Place.round q < Place.round p
  have : Reads' far p (.shown q) ∨ ∃ s ∈ Place.scaled far p, s.1 = q := by
    rcases u with u | u | ⟨s, hs, u | u⟩
    exacts [.inl (.inl u), .inl (.inr (.inl u)), .inr ⟨s, hs, u⟩, .inl (.inr (.inr ⟨s, hs, u⟩))]
  have col : ∀ l : Fin 13, Src.shown q ∈ column l → Place.round q = l.val := fun l k => by
    rcases mem_column k with ⟨a, e⟩ | ⟨l', k, e, e'⟩ <;> cases e
    exact e'
  have ew : ∀ l : ℕ, Src.shown q ∈ eWire far l → Place.round q < 13 + l := fun l k => by
    rcases mem_e k with e | ⟨i, e⟩ | ⟨tb, c, e⟩ | ⟨hl, k', e⟩ <;> cases e
    · have := (cell_reads tb c).2.2; simp only [Place.round]; omega
    · have := k'.isLt; simp only [Place.round]; omega
  rcases this with u | ⟨s, hs, rfl⟩
  · cases p with
    | cell tb c => rcases reads_cell u with e | ⟨i, e⟩ | ⟨c', a, e⟩ <;> cases e; exact a
    | q k => rcases reads_q u with e | ⟨i, e⟩ | ⟨k', e, a⟩ <;> cases e; exact Nat.succ_lt_succ a
    | carry l k => rw [col _ (reads_carry u)]; exact Nat.lt_succ_self _
    | d l =>
      show Place.round q < 13 + l.val
      rcases reads_d u with u | u | ⟨z, u | u⟩
      · have := col _ u; omega
      · exact ew _ u
      · have := col _ u; have := val_pred z; omega
      · have := ew _ u; omega
  · cases p with
    | d l =>
      simp only [Place.scaled] at hs
      split_ifs at hs with z
      · cases hs
      · obtain rfl := List.mem_singleton.1 hs
        have := val_pred z
        have : l.val ≠ 0 := fun e => z (Fin.ext e)
        simp only [Place.round]; omega
    | _ => cases hs

theorem sum_carries : ((List.finRange 12).map fun l : Fin 12 => carries T' (l + 1)).sum = ∑ l ∈ Finset.Icc 1 12, carries T' l := by
  simp [List.finRange_succ, Finset.sum_Icc_succ_top, add_assoc]
theorem order_length (h : nE ≤ 21) : (coinCircuit T' nE far).order.length =
    2 * (11 + 46 + 4) + (nE - 1) + ∑ l ∈ Finset.Icc 1 12, carries T' l + 13 := by
  rw [(order_perm h).length_eq, ← sum_carries]
  show (Place.all T' nE).length = _
  simp only [Place.all, List.length_append, List.length_map, cell_length, List.length_finRange, List.length_flatMap]
theorem ones_sum {α : Type} (n : α → ℕ) (l : List α) : (l.flatMap fun a => List.replicate (n a) 1).sum = (l.map n).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem products_length (h : nE ≤ 21) (h1 : 1 ≤ nE) : (coinCircuit T' nE far).products.length =
    217 + nE + ∑ l ∈ Finset.Icc 1 12, carries T' l := by
  have d : ((List.finRange 13).map fun l : Fin 13 => if l = 0 then 0 else 1).sum = 12 := by decide
  have a := prods_low
  have b := prods_high
  unfold Circuit.products
  rw [List.length_flatMap, ((order_perm h).map _).sum_eq, ← sum_carries]
  simp only [Place.all, List.map_append, List.sum_append, List.map_map, List.map_flatMap, comp_def, List.length_map, coinCircuit,
    Place.prods, tableOf, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, a, b, List.length_singleton, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul, mul_one, apply_ite List.length, List.length_nil, d]
  rw [ones_sum]
  omega

end Pingo.Engine.Proof.Wires
