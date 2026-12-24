import ExactSeeds.SlotBatch.Statement.KeyProgram
import ExactSeeds.Proof.KeyBatchPlain
import SeedEngine.Proof.PlainWires
/-! # The values of the wires of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open SeedEngine.Proof.Plain (wireLaws)
open ExactSeeds.Proof.KeyBatch (marked_rank exists_rank rank_inj)
open ExactSeeds.Proof (marked marked_succ card_succ keptList_eq)
open scoped BigOperators

variable {D : Design} (y : D.Order) (h : D.setting.Hand) (e : D.setting.Replies)
/-- The value of a wire. -/
abbrev val {k : SeedEngine.Kind D.base.H D.base.σ} (w : D.setting.Wire k) : k.P := (flat y).wire w none h e
/-- The sum of the pieces over the sets without `j`. -/
def tot {α : Type} [AddCommMonoid α] (j : Option D.base.H) (g : D.setting.Stream → α) : α :=
  ∑ U : D.setting.Sets with ∀ i ∈ j, i ∉ U.1, g (h.t U)
/-- A bit as a value. -/
abbrev up (D : Design) : Bit →+* D.base.E := ZMod.castHom (dvd_refl 2) D.base.E
theorem pr_up (b : Bit) : D.base.prE (up D b) = b := D.base.bits.pr_up b

theorem tot_eq {α : Type} [AddCommMonoid α] (j : Option D.base.H) (g : D.setting.Stream → α) :
    tot h j g = part (known h.t) j g + if ∀ i ∈ j, i ∉ D.base.plus.1 then g (h.t D.base.plus) else 0 := by
  unfold tot part
  have e (U : D.setting.Sets) : g (h.t U) = ((known h.t U).map g).getD 0 + if U = D.base.plus then g (h.t D.base.plus) else 0 := by
    unfold known
    by_cases c : U = D.base.plus
    · subst c; simp
    · simp [c]
  rw [sum_congr rfl fun U _ => e U, sum_add_distrib, sum_ite_eq']
  simp
theorem own_eq {α : Type} [AddCommMonoid α] (j : D.base.H) (x) (g : D.setting.Stream → α) :
    ∑ U, ((((flat y).own j h x).t U).map g).getD 0 = tot h (some j) g := by
  unfold tot
  rw [sum_filter]
  refine sum_congr rfl fun U _ => ?_
  show (((SeedEngine.Setting.Program.held (G := D.setting) j h.t U).map g).getD 0) = _
  unfold SeedEngine.Setting.Program.held
  by_cases c : j ∈ U.1 <;> simp [c]
theorem map_tot {α β F : Type} [AddCommMonoid α] [AddCommMonoid β] [FunLike F α β] [AddMonoidHomClass F α β] (f : F) (j)
    (g : D.setting.Stream → α) : f (tot h j g) = tot h j fun t => f (g t) := map_sum ..

section Laws
variable {k k' : SeedEngine.Kind D.base.H D.base.σ}
theorem val_public (s) (c : D.setting.Replies → k.W) : val y h e (.public' s c) = c e :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.1 k s c
theorem val_add {w w' : D.setting.Wire k} (c : w.slot = w'.slot) : val y h e (w.add w') = val y h e w + val y h e w' :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.2.1 k w w' c
theorem val_times (w : D.setting.Wire k) (c : D.setting.Replies → k.W) :
    val y h e (w.map fun e => .times k (c e)) = c e * val y h e w :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.2.2 k k w _
theorem val_known (j) (g : D.setting.Stream → k.W) :
    val y h e (.known (G := D.setting) D.base.base j g) = tot h (some j) fun t => (g t : k.P) := by
  refine ((wireLaws _ (flat y) none h e).1 k _ _ g).trans ?_
  unfold tot
  rw [sum_filter]
  exact sum_congr rfl fun U _ => by simp
theorem val_drawn (g : D.setting.Stream → k.W) :
    val y h e (.drawn (G := D.setting) D.base.base g) = tot h none fun t => (g t : k.P) := by
  refine ((wireLaws _ (flat y) none h e).1 k _ _ g).trans ?_
  unfold tot
  rw [sum_filter]
  exact sum_congr rfl fun U _ => by simp
theorem slot_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (hw : ∀ a, (w a).slot = D.base.base) (c z) :
    (linear w c z).slot = D.base.base := by
  unfold linear
  cases (univ : Finset α).toList
  exacts [rfl, hw _]
theorem val_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (hw : ∀ a, (w a).slot = D.base.base) (c z) :
    val y h e (linear w c z) = ∑ a, c e a * val y h e (w a) + z e := by
  rw [← sum_map_toList]
  unfold linear
  induction (univ : Finset α).toList with
  | nil => simpa using val_public y h e _ z
  | cons a l ih =>
    rw [List.foldr_cons, val_add, val_times, ih, List.map_cons, List.sum_cons, add_assoc]
    cases l
    exacts [hw _, (hw _).trans (hw _).symm]
end Laws

/-! ## Masks -/

theorem masked_input {p j value} (c : role y p = .input j value) :
    (flat y).masked p none h = tot h (some j) fun t => (D.kind p.ring).up (t.2 p) := by
  have c' : (flat y).role p = .input j value := c
  simp only [SeedEngine.Setting.Program.masked, c', tot, sum_filter]
  exact sum_congr rfl fun U _ => by
    unfold SeedEngine.without
    by_cases c : j ∈ U.1 <;> simp [c]; rfl
theorem masked_kept {p S φ} (c : role y p = .kept S φ) :
    (flat y).masked p none h = tot h none fun t => (D.kind p.ring).up (t.2 p) := by
  have c' : (flat y).role p = .kept S φ := c
  simp only [SeedEngine.Setting.Program.masked, c', tot, sum_filter]
  exact sum_congr rfl fun U _ => by simp; rfl
theorem val_input {p j value} (c : role y p = .input j value) :
    val y h e (Design.kept p (some j)) = (flat y).masked p none h + (D.kind p.ring).up (e p) :=
  (wireLaws _ (flat y) none h e).2.2.1 p j value _ c (.inr rfl)
theorem val_kept {p S φ} (c : role y p = .kept S φ) :
    val y h e (Design.kept p none) = (flat y).masked p none h + (D.kind p.ring).up (e p) :=
  (wireLaws _ (flat y) none h e).2.2.2.1 p S φ _ c (.inr rfl)

/-! ## Lines and sums of bits -/

theorem val_column (c : Col D.n D.ι) : val y h e (column y c) = tot h (y.dealer c.2.2) (·.1.1 c) := val_known ..
/-- The residue of a line, from the columns of its group. -/
def row (F : Family) (l : ℕ) : D.base.Res (D.mod F) := if b : l / D.M < D.n then
  ∑ d, (D.E l d : D.base.Res (D.mod F)) * tot h (y.dealer d) (·.1.1 (F, ⟨_, b⟩, d)) else 0
theorem val_rows (F c z) :
    val y h e (rows y F c z) = ∑ l, c (D.decode e).toEarly l * row y h F l + z (D.decode e).toEarly := by
  unfold rows
  rw [val_linear y h e fun _ => rfl]
  congr 1
  simp only [val_column, sum_mul, Fintype.sum_prod_type, sum_filter]
  rw [sum_comm]
  refine (sum_congr rfl fun d _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun l _ => ?_))
  unfold row
  split_ifs with b
  · rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_eq_single (⟨_, b⟩ : Fin D.n)]
    · simp [mul_assoc]
    · intro g _ hg
      rw [if_neg fun c => hg (Fin.ext c.symm), zero_mul]
    · simp
  · rw [mul_zero]
    exact sum_eq_zero fun d _ => sum_eq_zero fun g _ => by rw [if_neg fun c : l.val / D.M = g.val => b (c ▸ g.2), zero_mul]
theorem val_bits (ρ : ℕ) (x : Lin D.c D.g (In D.n D.ι ⊕ D.Node)) (v : In D.n D.ι ⊕ D.Node → Bit)
    (hi : ∀ i, (∃ b ∈ D.since (.inl i), b < ρ) → val y h e (Design.kept (.enter i) (some (y.dealer i.1.2.2))) = up D (v (.inl i)))
    (hn : ∀ i, D.round i < ρ → val y h e (Design.kept (.node i) none) = up D (v (.inr i))) :
    val y h e (bitWire y ρ x) =
      up D (∑ a with ∃ b ∈ D.since a, b < ρ, x.coef (D.decode e).toEarly a * v a + x.const (D.decode e).toEarly) := by
  unfold bitWire
  rw [val_linear y h e (by rintro ⟨_ | _, _⟩ <;> rfl), map_add, map_sum,
    sum_subtype (p := fun a => ∃ b ∈ D.since a, b < ρ) _ (by simp)]
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨i | i, c⟩ -
  · exact (congrArg _ (hi i c)).trans (map_mul ..).symm
  · obtain ⟨b, rfl, c'⟩ : ∃ b, D.round i = b ∧ b < ρ := by simpa [since] using c
    exact (congrArg _ (hn i c')).trans (map_mul ..).symm

/-! ## Coefficients -/

/-- The entry at position `k` of the list of kept values is the value at the kept place of rank `k`. -/
theorem getD_rank {R : Type} [AddCommMonoid R] {n : ℕ} (K : Fin n → Prop) (v : Fin n → R) (k : ℕ) :
    (marked K v).getD k 0 = ∑ l, if K l ∧ rank K l = k then v l else 0 := by
  by_cases a : ∃ l, K l ∧ rank K l = k
  · obtain ⟨l, a, rfl⟩ := a
    rw [List.getD_eq_getElem?_getD, marked_rank K v a, Option.getD_some,
      sum_eq_single l (fun l' _ ne => if_neg fun b => ne (rank_inj b.1 a b.2)) (by simp), if_pos ⟨a, rfl⟩]
  · have len {n} (K : Fin n → Prop) (v : Fin n → R) : (marked K v).length = #{i | K i} := by
      induction n with
      | zero => simp [marked]
      | succ n ih => rw [marked_succ, card_succ]; split_ifs <;> simp [ih]
    rw [sum_eq_zero fun l _ => if_neg fun b => a ⟨l, b⟩, List.getD_eq_default]
    rw [len]
    exact not_lt.1 fun b => a (exists_rank K b)
theorem coef_weight (o : Early D.c D.g) (τ : Fin D.c → Fq) (i : ℕ) : coef o.cube τ i = ∑ l, weight o i l * τ l - 4 := by
  simp only [coef, keptList_eq, id, getD_rank, mul_sum, ← sum_add_distrib]
  refine congrArg (· - 4) (sum_congr rfl fun l _ => ?_)
  unfold weight
  by_cases a : o.cube l = 0
  · simp [a]
  · simp only [a, ne_eq, not_false_eq_true, true_and, if_false]
    split_ifs <;> first | omega | simp
theorem slot_combine (a z) : (combine (D := D) a z).slot = D.base.base := slot_linear (by rintro (_ | _) <;> rfl) ..
/-- On true drawn residues, squares and cubes, the form is the sum of the coefficients with their factors. -/
theorem val_combine (ξ : Fin D.c → Fq) (hd : ∀ l, val y h e (drawn l) = D.toQ (ξ l))
    (hs : ∀ l, val y h e (Design.kept (.square l) none) = D.toQ (ξ l ^ 2)) (hc : (D.decode e).cube = (ξ · ^ 3)) (a z) :
    val y h e (combine a z) = D.toQ (∑ i, a (D.decode e) i * coef (ξ · ^ 3) (fun l => digitOf (ξ l)) i + z) := by
  unfold combine
  rw [val_linear y h e (by rintro (_ | _) <;> rfl), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hd]
  rw [sum_congr rfl fun l _ => congrArg (_ * ·) (hs l)]
  simp only [← map_mul, ← map_sum, ← map_add]
  refine congrArg _ ?_
  rw [← hc]
  simp only [coef_weight (D.decode e).toEarly, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]
  rw [sum_comm (f := fun i l => _ * _ * digitOf (ξ l)), ← sum_add_distrib, ← add_assoc, ← add_sub_assoc, ← sum_add_distrib]
  refine congrArg₂ (fun u v => u - v + z) (sum_congr rfl fun l _ => ?_) (sum_congr rfl fun _ _ => mul_comm ..)
  rw [← sum_mul, digitOf, hc]
  ring
end ExactSeeds.SlotBatch.Prep.Key.Values
