import ExactSeeds.Prep.Witness.KeySized
/-! # Control: the folds of key generation need nodes

Four runs differ in the bits of one column only, on the numbers 0, 16, 32 and 48. The bits of 48 are the sum of the bits of the other
three, and all four runs show the same public values before the folds open. A program without nodes opens a sum of entered bits, so its
four values add to 0. Digit 6 of the fold is 1 at 48 only. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Nine
open Finset Common Key.Design KeyBatch Lines
/-- The entered bits: the number `V` in one column modulo `p`, and zeros in all others. -/
def col0 (V : ℕ) : In 350 Cols → Bit := fun x => if x.1.1 = .small ∧ x.1.2.1.val = 0 ∧ x.1.2.2 = (none, 0) then bit V x.2.val else 0
theorem small0 : ∀ V ∈ [0, 16, 32, 48], num ((ExactSeeds.Witness.chain9 0).most 10).size ((ExactSeeds.Witness.chain9 0).bits 10
    fun d i => if h : 0 / 9 < 350 ∧ i < 23 then col0 V ((.small, ⟨_, h.1⟩, d), ⟨i, h.2⟩) else 0) = V := by decide +kernel
theorem wide0 : ∀ V ∈ [0, 16, 32, 48], num ((ExactSeeds.Witness.chain9 0).most 23).size ((ExactSeeds.Witness.chain9 0).bits 23
    fun d i => if h : 0 / 9 < 350 ∧ i < 23 then col0 V ((.wide, ⟨_, h.1⟩, d), ⟨i, h.2⟩) else 0) = 0 := by decide +kernel
theorem sixth : ∀ V ∈ [0, 16, 32, 48], bit ((Lines.shown 0 (fold 10 3 (V + num 4 fun e => foldQ (bit 0) (4 * 0 + e)) % 2 ^ 10)).getD 0) (6 + 0) =
    if V = 48 then 1 else 0 := by decide +kernel
theorem col_add : col0 48 = col0 16 + col0 32 + col0 0 := by
  funext x
  have : ∀ i : Fin 23, bit 48 i.val = bit 16 i.val + bit 32 i.val + bit 0 i.val := by decide +kernel
  simp only [col0, Pi.add_apply]
  split_ifs
  exacts [this _, by simp]
theorem before_congr (D : Design) (o o' : Opened D.c D.g) (ρ : ℕ) (h : ∀ p, D.when p < ρ → D.read o p = D.read o' p) :
    D.before o ρ = D.before o' ρ := by
  unfold Design.before
  refine congrArg (fun e => (D.decode e).toEarly) (funext fun p => ?_)
  split_ifs with a
  exacts [h p a, rfl]
theorem before_runs (D : Design) (hT : D.times = schedule) (A ξ) (T T' : Entries D.g) :
    D.before (Run.opened ⟨A, ξ, T⟩) 67 = D.before (Run.opened ⟨A, ξ, T'⟩) 67 := by
  refine before_congr D _ _ 67 fun p hp => ?_
  cases p with
  | enter => simp only [Design.read]
  | node => simp only [Design.read]
  | square => simp only [Design.read]
  | cube => simp only [Design.read, Run.opened, Run.early, Run.cube]
  | diff => simp only [Design.read, Run.opened, Run.early, Run.diff, Run.wire]; rfl
  | opens x => rcases x with ⟨i, _ | _⟩ <;> simp [Design.when, Times.opens, hT, schedule] at hp
  | seed => simp [Design.when, hT, schedule] at hp
  | image => simp [Design.when, hT, schedule] at hp
/-- **Nodes are needed.** At 6,308 cubes and 630 groups among nine holders, no program without nodes computes the folds in the rounds of
the claim on size. -/
theorem not_free (A : Rho → Mat) : ¬ (bare A 6308 630).Built schedule 0 := by
  rintro ⟨Node, _, round, prods, lin, opens, -, -, -, computes, nodes, -⟩
  have : IsEmpty Node := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 nodes)
  let D := filled A 6308 630 schedule Node round prods lin opens
  let ξ : Residues 6308 630 := ⟨0, 0, 0, 0⟩
  let x (V : ℕ) : Run 6308 630 := ⟨A, ξ, D.entries (col0 V)⟩
  let y : Opening 630 := (⟨0, by decide⟩, .inl 0)
  have h (V) : D.eval (x V).opened 67 (D.through (x V).opened (col0 V) 66) (opens y) = D.read (x V).opened (.opens y) :=
    computes ξ (col0 V) y
  have r (V) (hV : V ∈ [0, 16, 32, 48]) : D.read (x V).opened (.opens y) = if V = 48 then 1 else 0 := by
    rw [← sixth V hV]
    have a : D.line (col0 V) .small 0 = V := small0 V hV
    have b : D.line (col0 V) .wide 0 = 0 := wide0 V hV
    change bit ((Lines.shown 0 (fold 10 3 (D.line (col0 V) .small 0 + num 4 fun e => foldQ (bit (D.line (col0 V) .wide 0)) (4 * 0 + e)) % 2 ^ 10)).getD 0) (6 + 0) = _
    rw [a, b]
  have b (V) : D.before (x V).opened 67 = D.before (x 0).opened 67 := before_runs D rfl A ξ _ _
  have t (V) : D.through (x V).opened (col0 V) 66 = Sum.elim (col0 V) 0 := by
    funext z
    rcases z with z | z
    exacts [rfl, isEmptyElim z]
  have e (V) (hV : V ∈ [0, 16, 32, 48]) := (h V).trans (r V hV)
  have e0 := (e 0 (by decide)).trans (if_neg (by decide))
  have e1 := (e 16 (by decide)).trans (if_neg (by decide))
  have e2 := (e 32 (by decide)).trans (if_neg (by decide))
  have e3 := (e 48 (by decide)).trans (if_pos rfl)
  simp only [Design.eval, b, t] at e0 e1 e2 e3
  have s : (Sum.elim (col0 48) 0 : In 350 Cols ⊕ Node → Bit) = Sum.elim (col0 16) 0 + Sum.elim (col0 32) 0 + Sum.elim (col0 0) 0 := by
    funext z
    rcases z with z | z
    exacts [congrFun col_add z, isEmptyElim z]
  rw [s] at e3
  simp only [Pi.add_apply, mul_add, sum_add_distrib] at e3
  exact (by decide : ∀ a0 a1 a2 k : Bit, a0 + k = 0 → a1 + k = 0 → a2 + k = 0 → a1 + a2 + a0 + k = 1 → False) _ _ _ _ e0 e1 e2 e3
end ExactSeeds.Prep.Key.Nine
