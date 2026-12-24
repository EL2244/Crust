import Pingo.Engine.Proof.CircuitTop
/-! The circuit for the coin at the first row of the design (three active signers, a chain of 12 bits, far 5,376), and two
controls: circuits that drop a rule and lose a property. -/
noncomputable section
namespace Pingo.Engine.Witness
open Classical Proof.Wires

/-- The circuit of the first row has the three properties, 169 places and 252 products. -/
theorem first_row : (coinCircuit 3 12 5376).Good ∧ (coinCircuit 3 12 5376).order.length = 169 ∧
    (coinCircuit 3 12 5376).products.length = 252 := by
  obtain ⟨a, -, b, c⟩ := coinCircuit_claim 3 12 21 (by norm_num) (by norm_num)
  exact ⟨a, b.trans (by decide), (c (by norm_num)).trans (by decide)⟩

/-- All carries are sent in the first round. -/
def carriesAtOnce : Circuit 3 :=
  { coinCircuit 3 12 5376 with
    round := fun p : Place 3 12 => match p with
      | .carry _ _ => 1
      | p => p.round }

/-- Control: a carry that reads a carry of its own round breaks `Reads`. -/
theorem carriesAtOnce_fails : ¬ carriesAtOnce.Reads := fun h =>
  lt_irrefl 1 (h.2.2.2.2 (Place.carry 1 ⟨1, by decide⟩) (Place.carry 0 ⟨0, by decide⟩)
    (.inl ⟨_, List.mem_singleton_self _, .inr (List.mem_append_left _ (List.mem_singleton_self _))⟩))

/-- The lowest open place reads no bit of the masks. -/
def bareBit : Circuit 3 :=
  { coinCircuit 3 12 5376 with lin := fun p : Place 3 12 => if p = .d 0 then eWire 5376 0 else p.lin 5376 }

theorem opened_bare (x : In (FairBit 12) 3 → Bit) (μ e : Place 3 12 → Bit) (p : Place 3 12) : bareBit.opened x μ e p =
    ((p.prods 5376).map fun t => val' x μ e t.1 * val' x μ e t.2).sum +
      (val' x μ e (if p = .d 0 then eWire 5376 0 else p.lin 5376) +
        ((p.scaled 5376).map fun s => up Bit (e s.1) * val' x μ e s.2).sum) + maskOf μ p := by
  have m : ∀ p : Place 3 12, bareBit.mask μ p = maskOf μ p := mask_eq (far := 5376) μ
  have s : bareBit.src x μ e = term' x μ e := funext fun s => by
    cases s with
    | shown p => exact congrArg (up Bit (e p) + ·) (m p)
    | _ => rfl
  unfold Circuit.opened Circuit.form Circuit.linear Circuit.wire
  rw [m, s]
  rfl

/-- Control: an open place that reads no bit of the masks breaks `Ordered`. -/
theorem bareBit_fails : ¬ bareBit.Ordered := fun h => by
  let x' : In (FairBit 12) 3 → Bit := fun i => if i = .inr (0, 0) then 1 else 0
  have same : ∀ s : Src (In (FairBit 12) 3) (Place 3 12), s ≠ .drawn (.inr (0, 0)) →
      term' (0 : In (FairBit 12) 3 → Bit) 0 0 s = term' x' 0 0 s := fun s hs => by
    cases s with
    | drawn i => exact (if_neg fun e => hs (by rw [e])).symm
    | _ => rfl
  have other : ∀ (x : In (FairBit 12) 3 → Bit) (p : Place 3 12), p ≠ .d 0 →
      bareBit.opened x 0 0 p = form' x 0 0 5376 p + maskOf 0 p := fun x p hp => by
    refine (opened_bare x 0 0 p).trans ?_
    rw [if_neg hp]; rfl
  have low : ∀ x : In (FairBit 12) 3 → Bit, bareBit.opened x 0 0 (Place.d 0) = val' x 0 0 (eWire 5376 0) := fun x => by
    refine (opened_bare x 0 0 _).trans ?_
    rw [if_pos rfl]
    exact (add_zero _).trans ((zero_add _).trans (add_zero _))
  have := (h 0 13 0 0 x' 0 0 (fun i => (if_neg (by simp)).symm)
    (fun b l k => (if_neg fun e => by cases e; exact k.elim (· rfl) (lt_irrefl 13)).symm) (fun _ _ => rfl) fun p hp => ?_).1
  · exact absurd ((congrFun this (.inr (0, 0))).trans (if_pos rfl)) zero_ne_one
  · by_cases z : p = Place.d 0
    · subst z
      refine (low _).trans (Eq.trans ?_ (low _).symm)
      exact val_same fun s hs => same s (by rcases mem_e hs with rfl | ⟨i, rfl⟩ | ⟨_, _, rfl⟩ | ⟨-, _, rfl⟩ <;> simp)
    refine (other _ p z).trans (Eq.trans (congrArg (· + _) ?_) (other _ p z).symm)
    cases p with
    | cell t c => exact form_same fun s hs => same s (by rcases reads_cell hs with rfl | ⟨i, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
    | q k => exact form_same fun s hs => same s (by rcases reads_q hs with rfl | ⟨i, rfl⟩ | ⟨_, rfl, _⟩ <;> simp)
    | carry l k =>
      by_cases y : l = 0
      · subst y
        obtain rfl : k = ⟨0, by decide⟩ := Fin.ext (by have : k.val < 1 := k.isLt; simp only; omega)
        show form' (0 : In (FairBit 12) 3 → Bit) 0 0 5376 _ = form' x' 0 0 5376 _
        simp [form', Place.prods, Place.lin, Place.scaled, column, nth, val', term', x', List.finRange_succ]
      · refine form_same fun s hs => same s ?_
        rcases mem_column (reads_carry hs) with ⟨a, rfl⟩ | ⟨_, _, rfl, _⟩
        · exact fun e => y (Fin.ext (congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (Src.drawn.inj e))).2 :))
        · simp
    | d l => exact absurd (congrArg Place.d (Fin.ext (show l.val = 0 by have : 13 + l.val ≤ 13 := hp; omega))) z

end Pingo.Engine.Witness
