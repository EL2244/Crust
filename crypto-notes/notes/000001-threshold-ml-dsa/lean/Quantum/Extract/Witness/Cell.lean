import Quantum.Extract.Witness.Claims
import Quantum.Extract.Proof.Exact
import Quantum.Textbook.Proof.Basic
/-! # Vectors on one cell -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common Matrix Finset
open scoped ENNReal
def idle : (x : Empty) → Unit → PMF (Quiet x × Unit) := fun x => x.elim
section
variable {C Y T α : Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] {S : Regs} {c : C}
/-- The player's registers hold b, and the cell c has the amplitudes g. -/
def vec (c : C) (b : S.Basis) (g : Option Y → ℂ) (z : (regs S C Y).Basis) : ℂ := if own z = b then g (db z c) else 0
theorem cell_vec (F : Matrix (Option Y) (Option Y) ℂ) (b : S.Basis) (g : Option Y → ℂ) :
    onDB (cell c F) *ᵥ vec c b g = vec c b (F *ᵥ g) := by
  funext z
  rw [cell_mulVec]
  by_cases h : own z = b <;> simp [vec, h, mulVec, dotProduct]
theorem look_vec (v : Y ⊕ Y) (b : S.Basis) (g : Option Y → ℂ) : look ∅ c v *ᵥ vec c b g = vec c b (settled v *ᵥ (swap *ᵥ g)) := by
  rw [look_eq, ← mulVec_mulVec, cell_vec, cell_vec]; rfl
variable (hc : ∀ x, x = c)
include hc
theorem db_eq (D : DB C Y) : (fun _ => D c) = D := funext fun x => by rw [hc x]
theorem part_vec (P : DB C Y → Prop) (b : S.Basis) (g : Option Y → ℂ) :
    onDB (part P) *ᵥ vec c b g = vec c b fun v => if P (fun _ => v) then g v else 0 := by
  funext z
  rw [part_mulVec]
  by_cases h : own z = b <;> simp [vec, h, db_eq hc]
theorem mass_vec (b : S.Basis) (g : Option Y → ℂ) : mass (vec c b g) = ∑ v, ‖g v‖ ^ 2 := by
  rw [mass_eq, sum_eq_single b]
  · exact Fintype.sum_equiv (⟨fun D => D c, fun v _ => v, db_eq hc, fun _ => rfl⟩ : DB C Y ≃ Option Y) _ _ fun D => by simp [vec]
  · exact fun b _ hb => by simp [vec, hb]
  · simp
theorem empty_vec (b : S.Basis) : empty (fun z => if z = b then 1 else 0) = vec (Y := Y) c b (Pi.single none 1) := by
  funext z
  have e : (db z = fun _ => none) ↔ db z c = none := ⟨fun h => congrFun h c, fun h => by rw [← db_eq hc (db z), h]⟩
  by_cases h : own z = b <;> by_cases h' : db z c = none <;> simp [empty, vec, e, h, h']
theorem first_cell (mark : C → Y → T) (t : T) (v : Option Y) :
    first mark t (fun _ => v) = if ∃ y, v = some y ∧ mark c y = t then some c else none := by
  have u : (univ : Finset C) = {c} := by ext x; simp [hc x]
  unfold first
  split_ifs with h
  · rw [filter_true_of_mem fun x _ => by rw [hc x]; exact h, u]; rfl
  · rw [filter_false_of_mem fun x _ => by rw [hc x]; exact h]; rfl
theorem turn_cell : turn (Y := Y) (∅ : Finset C) = cell c swap := by
  rw [turn_eq, cell]; congr 1; funext x; rw [hc x]; simp [gate]
theorem tab_vec (b : S.Basis) (y : Y) (a : ℂ) :
    (tab fun (H : C → Y) z => if z = b ∧ H c = y then a else 0) = vec c b (Pi.single (some y) a) := by
  funext z
  rw [tab, vec, sum_eq_single fun _ => y]
  · have e : db z = full (fun _ => y) ↔ db z c = some y := ⟨fun h => congrFun h c, fun h => by rw [← db_eq hc (db z), h]; rfl⟩
    by_cases h : own z = b <;> by_cases h' : db z c = some y <;> simp [e, h, h']
  · exact fun H _ hH => by
      rw [if_neg (show ¬ (own z = b ∧ H c = y) from fun h => hH (funext fun x => by rw [hc x]; exact h.2)), ite_self]
  · simp
omit hc
def root (Y : Type) [Fintype Y] : ℂ := 1 / (√(Fintype.card Y) : ℝ)
def run (mark : C → Y → T) (φ : α × Unit → ℝ≥0∞) (t : Player S C T Y Quiet α) (L : Finset C) (χ : (regs S C Y).Basis → ℂ) : ℝ≥0∞ :=
  Tree.form (S := regs S C Y) idle (Quantum.value idle) φ (compress mark t L) χ ()
variable (mark : C → Y → T) (φ : α × Unit → ℝ≥0∞)
theorem run_hash (k : Y → Player S C T Y Quiet α) (b : S.Basis) (g) : run mark φ (.ask (.hash c) k) ∅ (vec c b g) =
    ∑ v : Y ⊕ Y, run mark φ (k (v.elim id id)) (insert c ∅) (vec c b (settled v *ᵥ (swap *ᵥ g))) :=
  (form_measuring _ _ _ _ _).trans (sum_congr rfl fun v _ => by rw [look_vec]; rfl)
theorem pr_simulated {t : Player S C T Y Quiet α} {q d : ℕ} (ht : t.Caps (fun _ => false) (Slot none' 0) q d 0) (E : α → Prop)
    {ψ} (hψ : mass ψ = 1) : pr E (simulated mark t ψ) = (run mark (Textbook.ind fun r => E r.1) t ∅ (empty ψ)).toReal := by
  have c := caps_compress mark (c := fun _ => false) ∅ (n := 0) (o := none') (j := 0) (q := q) (d := d) (t := t)
    (by convert ht using 2 with x; cases x <;> rfl)
  rw [pr, chance, Textbook.pr_eq, run, ← mean_eq_form (S := regs S C Y) idle _ _ c
    (fun f s u => Lifting.law_value (fun x => x.elim) u s) ((mass_empty _).trans hψ) ()]
  congr 3
  funext x; exact x.elim
theorem pr_real {t : Player S C T Y Quiet α} {q d : ℕ} (ht : t.Caps (fun _ => false) (Slot none' 0) q d 0) (E : α → Prop)
    {ψ} (hψ : mass ψ = 1) : pr E (real t ψ) = (run mark (Textbook.ind fun r => E r.1) (skip t) ∅ (empty ψ)).toReal := by
  rw [← pr_simulated mark (caps_skip ht) E hψ, pr, pr, chance, chance,
    exact _ _ _ _ _ _ _ _ mark t ψ none' 0 q d _ () hψ ht fun x => x.elim]
include hc
theorem run_ret (a : α) (L) (b : S.Basis) (g) : run mark φ (.ret a) L (vec c b g) = φ (a, ()) * .ofReal (∑ v, ‖g v‖ ^ 2) :=
  congrArg (fun m => φ (a, ()) * ENNReal.ofReal m) (mass_vec hc b g)
theorem run_extract (t : T) (k : Option C → Player S C T Y Quiet α) (L) (b : S.Basis) (g) :
    run mark φ (.ask (.extract t) k) L (vec c b g) =
      ∑ x : Option C, run mark φ (k x) L (vec c b fun v => if first mark t (fun _ => v) = x then g v else 0) :=
  (form_measuring _ _ _ _ _).trans (sum_congr rfl fun v _ => by rw [part_vec hc, run]; congr!)
/-- One layer of queries at the cell, and a measurement whose outcome y leaves the basis state b y. -/
theorem run_layer {l} {f : S.X → Code C T Y Quiet S.V} {op : Y → Matrix S.Basis S.Basis ℂ} {k : Y → Player S C T Y Quiet α} {ψ}
    {b : Y → S.Basis} (h0 : ∀ x, Quantum.value idle () (rest (S := regs S C Y) (f x)) = 0)
    (h : ∀ y (H : C → Y), op y *ᵥ shift l (fun x => hashed (f x) (full H)) ψ = fun z => if z = b y ∧ H c = y then 1 else 0) :
    run mark φ (.layer l f (measuring op k)) ∅ (empty ψ) = ∑ y, run mark φ (k y) ∅ (vec c (b y) fun v => swap v (some y) * root Y) := by
  have z0 (χ : (regs S C Y).Basis → ℂ) : shift (S := regs S C Y) l (fun _ => 0) χ = χ := by
    funext z; exact congrArg χ (Prod.ext rfl (Prod.ext (funext fun i => by simp) rfl))
  have card : Fintype.card C = 1 := Fintype.card_eq_one_iff.2 ⟨c, hc⟩
  have step (y : Y) : onOwn (op y) *ᵥ (query ∅ l f *ᵥ empty ψ) = vec c (b y) fun v => swap v (some y) * root Y := by
    rw [empty_eq, query, ← mulVec_mulVec, ← mulVec_mulVec, turn_turn, adds_tab, mulVec_mulVec, ← onDB_onOwn, ← mulVec_mulVec,
      onOwn_tab, turn_cell hc]
    simp only [shift_smul, mulVec_smul, h, card, pow_one]
    have e : (fun H : C → Y => (1 / (√(Fintype.card Y) : ℝ) : ℂ) • fun z => if z = b y ∧ H c = y then (1 : ℂ) else 0) =
        fun H z => if z = b y ∧ H c = y then root Y else 0 := by funext H z; simp [root]
    rw [e, tab_vec hc, cell_vec]
    congr 1; funext v; simp
  show ∑ _i : Fin 1, Tree.form (S := regs S C Y) idle _ φ (compress mark (measuring op k) ∅) (shift (S := regs S C Y) l _ _) () = _
  rw [Fin.sum_univ_one, funext h0, z0]
  exact (Equiv.sum_comp _ fun y => run mark φ (k y) ∅ (onOwn (op y) *ᵥ _)).trans (sum_congr rfl fun y _ => by rw [step])
end

variable {Y : Type} [Fintype Y] [AddCommGroup Y] [Inhabited Y] {T α : Type}
theorem holding_injective : Function.Injective (holding (Y := Y)) := fun _ _ e => congrFun (congrArg (·.2.1) e) (0 : Fin 1)
theorem eq_holding (z : (one Y).Basis) : ∃ y, z = holding y :=
  ⟨z.2.1 (0 : Fin 1), Prod.ext rfl (Prod.ext (funext fun i => congrArg z.2.1 (Subsingleton.elim (α := Fin 1) i 0)) rfl)⟩
theorem run_reading (mark : Unit → Y → T) (φ : α × Unit → ℝ≥0∞) (k : Y → Small Y T α) : run mark φ (reading k) ∅ (empty start) =
    ∑ y, run mark φ (k y) ∅ (vec () (holding y) fun v => swap v (some y) * root Y) := by
  refine run_layer (fun _ => rfl) mark φ (fun _ => rfl) fun y H => funext fun z => ?_
  obtain ⟨u, rfl⟩ := eq_holding z
  have : shift (S := one Y) univ (fun _ => hashed (S := one Y) (.ask (.hash ()) .ret : Code Unit T Y Quiet Y) (full H)) start
      (holding u) = start (holding (u - H ())) :=
    congrArg start (Prod.ext rfl (Prod.ext (funext fun i => if_pos (mem_univ i)) rfl))
  rw [mulVec_diagonal]
  refine (congrArg _ this).trans ?_
  by_cases e : u = y
  · subst e; simp [start, holding_injective.eq_iff, sub_eq_zero, eq_comm]
  · simp [holding_injective.eq_iff, e]
theorem mass_start : mass (start (Y := Y)) = 1 := by
  rw [mass, sum_eq_single (holding 0)] <;> simp +contextual [start]
theorem empty_start : empty (C := Unit) start = vec (Y := Y) () (holding (0 : Y)) (Pi.single none 1) := by
  rw [← empty_vec fun _ => rfl]; congr 1
theorem caps_reading {k : Y → Small Y T α} {c n} (hk : ∀ y, (k y).Caps c (Slot none' 0) 0 0 n) :
    (reading k).Caps c (Slot none' 0) 1 1 n := by
  have card : (univ : Finset (Fin (one Y).K)).card = 1 := rfl
  refine ⟨fun _ => .inl ⟨(), id, rfl⟩, card.le, le_rfl, ?_⟩
  rw [card]
  refine caps_measuring ?_ hk
  ext z z'
  obtain ⟨u, rfl⟩ := eq_holding z
  rw [Matrix.sum_apply, sum_eq_single u]
  · by_cases e : holding u = z' <;> simp [diagonal_conjTranspose, one_apply, e]
  · intro y _ hy
    simp [diagonal_conjTranspose, diagonal_apply, holding_injective.eq_iff, hy.symm]
  · simp
end Quantum.Extract.Wit
