import Pingo.Engine.Proof.CircuitReads
/-! The circuit for the coin: its forms on the types of its places, and the order of Lemma C3 (a). -/
noncomputable section
namespace Pingo.Engine.Proof.Wires
open Function Finset
variable {T' nE far : ℕ}

section Eval
variable {R : Type} [CommRing R] [CharP R 2] (x x' : In (FairBit nE) T' → R) (μ μ' : Place T' nE → R) (e : Place T' nE → Bit)
/-- The mask of a place. -/
def maskOf : Place T' nE → R
  | .d _ => 0
  | p => μ p
/-- The value of a term. -/
def term' : Src (In (FairBit nE) T') (Place T' nE) → R
  | .one => 1
  | .drawn i => x i
  | .shown p => up R (e p) + maskOf μ p
/-- The value of a wire. -/
def val' (w : Global T' nE) : R := (w.map (term' x μ e)).sum
/-- The value of a form. -/
def form' (far : ℕ) (p : Place T' nE) : R :=
  ((p.prods far).map fun t => val' x μ e t.1 * val' x μ e t.2).sum +
    (val' x μ e (p.lin far) + ((p.scaled far).map fun s => up R (e s.1) * val' x μ e s.2).sum)

theorem mask_eq (p : Place T' nE) : (coinCircuit T' nE far).mask μ p = maskOf μ p := by
  cases p with
  | d l => exact if_pos ⟨l, rfl⟩
  | _ => exact if_neg fun ⟨_, h⟩ => nomatch h
theorem src_eq : (coinCircuit T' nE far).src x μ e = term' x μ e := by
  funext s
  cases s with
  | shown p => exact congrArg _ (mask_eq μ p)
  | _ => rfl
theorem opened_eq (p : Place T' nE) : (coinCircuit T' nE far).opened x μ e p = form' x μ e far p + maskOf μ p := by
  unfold Circuit.opened Circuit.form Circuit.linear Circuit.wire
  rw [mask_eq, src_eq]
  rfl

theorem val_append (w w' : Global T' nE) : val' x μ e (w ++ w') = val' x μ e w + val' x μ e w' := by simp [val']
theorem val_nil : val' x μ e [] = 0 := rfl
theorem val_one (s) : val' x μ e [s] = term' x μ e s := by simp [val']
theorem val_column (l : Fin 13) : val' x μ e (column l) =
    ∑ a, x (.inr (a, l)) + val' x μ e (if l.val = 0 then [] else carryWire (l.val - 1)) := by
  rw [column, val_append]
  congr 1
  rw [val', List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl
theorem form_d (l : Fin 13) : form' x μ e far (.d l) =
    val' x μ e (column l) + val' x μ e (eWire far l) + if l = 0 then 0 else
      val' x μ e (column (l - 1)) * val' x μ e (eWire far (l.val - 1)) +
        (1 + up R (e (.d (l - 1)))) * (val' x μ e (column (l - 1)) + val' x μ e (eWire far (l.val - 1))) := by
  simp only [form', Place.prods, Place.lin, Place.scaled]
  split_ifs <;> simp [val_append, val_nil]
  ring
variable {x x' μ μ' e}
theorem val_same {w : Global T' nE} (h : ∀ s ∈ w, term' x μ e s = term' x' μ' e s) : val' x μ e w = val' x' μ' e w :=
  congrArg List.sum (List.map_congr_left h)
theorem form_same {p : Place T' nE} (h : ∀ s, Reads' far p s → term' x μ e s = term' x' μ' e s) :
    form' x μ e far p = form' x' μ' e far p := by
  unfold form'
  rw [val_same fun s hs => h s (.inr (.inl hs))]
  congr 1
  · refine congrArg _ (List.map_congr_left fun t ht => ?_)
    rw [val_same fun s hs => h s (.inl ⟨t, ht, .inl hs⟩), val_same fun s hs => h s (.inl ⟨t, ht, .inr hs⟩)]
  · refine congrArg _ (congrArg _ (List.map_congr_left fun t ht => ?_))
    rw [val_same fun s hs => h s (.inr (.inr ⟨t, ht, hs⟩))]
end Eval

theorem ordered' (a : Fin T') (r : ℕ) (e : Place T' nE → Bit) (x x' : In (FairBit nE) T' → Bit) (μ μ' : Place T' nE → Bit)
    (hf : ∀ i, x (.inl i) = x' (.inl i)) (hb : ∀ b (l : Fin 13), b ≠ a ∨ r < 13 + l.val → x (.inr (b, l)) = x' (.inr (b, l)))
    (hm : ∀ p : Place T' nE, r < p.round → μ p = μ' p)
    (ho : ∀ p : Place T' nE, p.round ≤ r → form' x μ e far p + maskOf μ p = form' x' μ' e far p + maskOf μ' p) :
    x = x' ∧ ∀ p, (¬ ∃ l, Place.d l = p) → μ p = μ' p := by
  let Same (s : Src (In (FairBit nE) T') (Place T' nE)) : Prop := term' x μ e s = term' x' μ' e s
  have shown : ∀ p : Place T' nE, μ p = μ' p → Same (.shown p) := fun p h => by
    cases p <;> simp only [Same, term', maskOf, h]
  have mask : ∀ p : Place T' nE, (¬ ∃ l, .d l = p) → (∀ s, Reads' far p s → Same s) → μ p = μ' p := fun p n h => by
    by_cases lt : r < p.round
    · exact hm p lt
    · have := ho p (not_lt.1 lt)
      rw [form_same h] at this
      cases p with
      | d l => exact absurd ⟨l, rfl⟩ n
      | _ => exact add_left_cancel this
  have cells : ∀ n tb (c : Cell), c.1.round < n → μ (.cell tb c) = μ' (.cell tb c) := fun n => by
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      refine fun tb c h => mask _ (by simp) fun s hs => ?_
      rcases reads_cell hs with rfl | ⟨i, rfl⟩ | ⟨c', k, rfl⟩
      exacts [rfl, hf i, shown _ (ih tb c' (by omega))]
  have qs : ∀ n (k : Fin (nE - 1)), k.val < n → μ (.q k) = μ' (.q k) := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      refine fun k h => mask _ (by simp) fun s hs => ?_
      rcases reads_q hs with rfl | ⟨i, rfl⟩ | ⟨k', rfl, lt⟩
      exacts [rfl, hf i, shown _ (ih k' (by omega))]
  have ew : ∀ l, val' x μ e (eWire far l) = val' x' μ' e (eWire far l) := fun l => val_same fun s hs => by
    rcases mem_e hs with rfl | ⟨i, rfl⟩ | ⟨tb, c, rfl⟩ | ⟨-, k, rfl⟩
    exacts [rfl, hf i, shown _ (cells _ tb c (Nat.lt_succ_self _)), shown _ (qs _ k (Nat.lt_succ_self _))]
  have cols : ∀ n (l : Fin 13), l.val < n → ∀ s ∈ column l, Same s := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro l hl
      have carry : ∀ (l' : Fin 12) k, l'.val + 1 = l.val → Same (.shown (.carry l' k)) := fun l' k h =>
        shown _ (mask _ (by simp) fun s hs => ih _ (by simp only [Fin.val_castSucc]; omega) s (reads_carry hs))
      have own : x (.inr (a, l)) = x' (.inr (a, l)) := by
        by_cases lt : r < 13 + l.val
        · exact hb a l (.inr lt)
        have := ho (.d l) (not_lt.1 lt)
        rw [form_d, form_d, ew l, ew (l.val - 1), val_column, val_column x'] at this
        have c : val' x μ e (if l.val = 0 then [] else carryWire (l.val - 1)) =
            val' x' μ' e (if l.val = 0 then [] else carryWire (l.val - 1)) := val_same fun s hs => by
          rcases mem_column (l := l) (List.mem_append_right _ hs) with ⟨b, rfl⟩ | ⟨l', k, rfl, h⟩
          · split_ifs at hs
            · cases hs
            · unfold carryWire at hs; split_ifs at hs <;> simp at hs
          · exact carry l' k h
        have p : l ≠ 0 → val' x μ e (column (l - 1)) = val' x' μ' e (column (l - 1)) := fun z =>
          val_same (ih _ (by have := val_pred z; have : l.val ≠ 0 := fun e => z (Fin.ext e); omega))
        have s : ∑ b, x (.inr (b, l)) = ∑ b, x' (.inr (b, l)) := by
          rw [c] at this
          by_cases z : l = 0
          · simpa only [if_pos z, add_left_inj, maskOf] using this
          · simpa only [if_neg z, p z, add_left_inj, maskOf] using this
        rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_univ a),
          sum_congr rfl fun b hb' => hb b l (.inl (ne_of_mem_erase hb'))] at s
        exact add_right_cancel s
      intro s hs
      rcases mem_column hs with ⟨b, rfl⟩ | ⟨l', k, rfl, h⟩
      · by_cases k : b = a
        · exact k ▸ own
        · exact hb b l (.inl k)
      · exact carry l' k h
  refine ⟨funext fun i => ?_, fun p n => ?_⟩
  · rcases i with i | ⟨b, l⟩
    · exact hf i
    · exact cols _ l (Nat.lt_succ_self _) (.drawn (.inr (b, l))) (List.mem_append_left _ (List.mem_map.2 ⟨b, by simp, rfl⟩))
  · cases p with
    | cell tb c => exact cells _ tb c (Nat.lt_succ_self _)
    | q k => exact qs _ k (Nat.lt_succ_self _)
    | carry l k => exact mask _ n fun s hs => cols _ _ (Nat.lt_succ_self _) s (reads_carry hs)
    | d l => exact absurd ⟨l, rfl⟩ n

theorem coin_ordered : (coinCircuit T' nE far).Ordered := fun a r e x x' μ μ' hf hb hm ho =>
  ordered' (far := far) a r e x x' μ μ' hf hb hm fun p hp =>
    (opened_eq x μ e p).symm.trans ((ho p hp).trans (opened_eq x' μ' e p))

end Pingo.Engine.Proof.Wires
