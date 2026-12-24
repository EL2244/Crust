import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedWires
import ExactSeeds.Prep.Proof.ComputedDeals
/-! # True ties of dealers give true lines of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open ExactSeeds.Proof
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators
open ExactSeeds.Prep.Proof (bits_eq exists_inverse)

variable {D : Design}

theorem p_large : (D.base.modulus D.large).p = q := by
  have := Nat.card_congr D.toQ.toEquiv
  rw [Nat.card_zmod, Nat.card_zmod] at this
  exact this.symm
theorem p_small : (D.base.modulus D.small).p = 1021 := by
  have := Nat.card_congr D.toP.toEquiv
  rw [Nat.card_zmod, Nat.card_zmod] at this
  exact this.symm
theorem width_le (F : Family) : width F ≤ 23 := by cases F <;> simp [width]
theorem val_lt {F : Family} (x : D.base.Res (D.mod F)) : x.val < 2 ^ width F := by
  have a := p_large (D := D); have b := p_small (D := D)
  have := ZMod.val_lt x
  cases F <;> simp only [width, ExactSeeds.Prep.Key.Design.mod, q] at * <;> omega
theorem cast_bits {F : Family} (x : D.base.Res (D.mod F)) :
    ((bits (width F) fun i : Fin 23 => bit x.val i : ℕ) : D.base.Res (D.mod F)) = x := by
  rw [bits_eq (width_le F), num_bit, Nat.mod_eq_of_lt (val_lt x), ZMod.natCast_zmod_val]
theorem group_index (l : ℕ) : D.M * (l / D.M) + (l : ZMod D.M).val = l := by rw [ZMod.val_natCast, Nat.div_add_mod]
theorem group_lt (hD : D.Ok) {F : Family} {l : ℕ} (hl : l < D.count F) : l / D.M < D.n := by
  have := hD.fits
  refine Nat.div_lt_of_lt_mul ?_
  cases F <;> simp only [ExactSeeds.Prep.Key.Design.count] at hl <;> omega

/-- The residue of line `l` of a family. -/
def residue (D : Design) (ξ : Residues D.c D.g) : (F : Family) → ℕ → D.base.Res (D.mod F)
  | .wide, l => if h : l < D.g then D.toQ (ξ.wide ⟨l, h⟩) else 0
  | .small, l => if h : l < D.g * 5 then D.toP (ξ.small ⟨l, h⟩) else 0
/-- The rows of a group: the residues in use, and those of the rest elsewhere. -/
def goal (ξ : Residues D.c D.g) (κ : Rest D) (F : Family) (a : Fin D.n) (i : ZMod D.M) : D.base.Res (D.mod F) :=
  if D.M * a + i.val < D.count F then residue D ξ F (D.M * a + i.val) else κ.1 F a i
/-- What the lines of a family absorb. -/
def absorbed (D : Design) (δ : Fin D.g → Fq) : (F : Family) → ℕ → D.base.Res (D.mod F)
  | .wide, l => if h : l < D.g then D.toQ (δ ⟨l, h⟩) else 0
  | .small, _ => 0

variable (y : D.Order) (t : D.setting.Sets → Option D.setting.Stream) (ξ : Residues D.c D.g) (κ : Rest D)
theorem build_column (x : Col D.n D.ι) : (build y t ξ κ).1.1 x = κ.2.1.1 x +
    (inverse y x.1 *ᵥ (goal ξ κ x.1 x.2.1 - code x.1 *ᵥ fun d => value y t κ.2.1.1 (x.1, x.2.1, d))) x.2.2 := by
  obtain ⟨F, a, d⟩ := x
  refine congrArg (fun w => κ.2.1.1 (F, a, d) + (inverse y F *ᵥ (w - _)) d) (funext fun i => ?_)
  cases F <;> simp only [goal, residue, ExactSeeds.Prep.Key.Design.count] <;> split_ifs <;> rfl
/-- The code has right inverses that are zero on the columns of dealers in `C⁺`. -/
def Inverts : Prop := ∀ F, code (D := D) F * inverse y F = 1 ∧ ∀ d, y.dealer d ∈ D.base.plus.1 → inverse y F d = 0
variable {y}
theorem inverts (hD : D.Ok) (hy : (⟨D.E, y.dealer⟩ : Code _ _ _).Hides q D.base.f ∧ (⟨D.E, y.dealer⟩ : Code _ _ _).Hides 1021 D.base.f) :
    Inverts y := fun F => by
  have : Fact (Nat.Prime q) := ⟨p_large (D := D) ▸ (hD.setting.sizes D.large).prime⟩
  have : Fact (Nat.Prime 1021) := ⟨p_small (D := D) ▸ (hD.setting.sizes D.small).prime⟩
  have a := (hides_iff _ _ _).1 hy.1 D.base.plus.1 D.base.plus.2.le
  have b := (hides_iff _ _ _).1 hy.2 D.base.plus.1 D.base.plus.2.le
  refine epsilon_spec (p := fun B : Matrix D.ι (ZMod D.M) (D.base.Res (D.mod F)) => code (D := D) F * B = 1 ∧ ∀ d, y.dealer d ∈ D.base.plus.1 → B d = 0) ?_
  cases F
  exacts [exists_inverse D.toQ.toRingHom D.E _ a, exists_inverse D.toP.toRingHom D.E _ b]
theorem group_hidden (hp : Inverts y) (F : Family) (a : Fin D.n) :
    (code F *ᵥ fun d => value y t (build y t ξ κ).1.1 (F, a, d)) = goal ξ κ F a := by
  have e : (fun d => value y t (build y t ξ κ).1.1 (F, a, d)) = (fun d => value y t κ.2.1.1 (F, a, d)) +
      inverse y F *ᵥ (goal ξ κ F a - code F *ᵥ fun d => value y t κ.2.1.1 (F, a, d)) := by
    funext d
    rw [Pi.add_apply, value, build_column, value]
    split_ifs with c
    · rw [mulVec, (hp F).2 d c, zero_dotProduct, add_zero, add_zero]
    · rw [add_assoc]
  rw [e, mulVec_add, mulVec_mulVec, (hp F).1, one_mulVec, add_sub_cancel]
theorem rows_hidden (hp : Inverts y) {F : Family} {l : ℕ} (hl : l < D.count F) {a : Fin D.n} (ha : a.val = l / D.M) :
    ∑ d, (D.E l d : D.base.Res (D.mod F)) * value y t (build y t ξ κ).1.1 (F, a, d) = residue D ξ F l := by
  have := congrFun (group_hidden t ξ κ hp F a) (l : ZMod D.M)
  rw [goal, ha, group_index, if_pos hl] at this
  exact this

theorem shift_eq (δ : Fin D.g → Fq) (F : Family) (a : Fin D.n) (d : D.ι) : shift δ (F, a, d) =
    extend D.takes (((code F).submatrix id D.takes)⁻¹ *ᵥ fun i : ZMod D.M =>
      absorbed D δ F (D.M * a + i.val) - ((D.chain i).off (width F) : D.base.Res (D.mod F))) 0 d := by
  cases F <;> rfl
theorem shift_congr {δ δ' : Fin D.g → Fq} (x : Col D.n D.ι) (h : x.1 = .wide → δ = δ') : shift δ x = shift δ' x := by
  obtain ⟨F, a, d⟩ := x
  cases F
  exacts [h rfl ▸ rfl, rfl]
/-- The public parts of the ties of a group make its rows absorb their public values. -/
theorem rows_shift (hD : D.Ok) (δ : Fin D.g → Fq) (F : Family) (a : Fin D.n) (i : ZMod D.M) :
    ∑ d, (D.E i d : D.base.Res (D.mod F)) * shift δ (F, a, d) =
      absorbed D δ F (D.M * a + i.val) - ((D.chain i).off (width F) : D.base.Res (D.mod F)) := by
  have := congrFun (mulVec_extend (code F) D.takes (((code F).submatrix id D.takes)⁻¹ *ᵥ fun i : ZMod D.M =>
    absorbed D δ F (D.M * a + i.val) - ((D.chain i).off (width F) : D.base.Res (D.mod F)))) i
  rw [mulVec_mulVec, mul_nonsing_inv ((code F).submatrix id D.takes) (hD.unit F), one_mulVec] at this
  simp only [shift_eq]
  exact this
/-- A line is within its bound, and it is the row of its group on the numbers of the columns. -/
theorem line_eq (hD : D.Ok) (v : In D.n D.ι → Bit) (F : Family) {l : ℕ} {a : Fin D.n} (ha : a.val = l / D.M) :
    D.line v F l ≤ (D.chain l).most (width F) ∧ (D.line v F l : D.base.Res (D.mod F)) =
      ∑ d, (D.E l d : D.base.Res (D.mod F)) * (bits (width F) fun i => v ((F, a, d), i) : ℕ) + (D.chain l).off (width F) := by
  obtain ⟨T, e, hT, hv⟩ := Proof.rows (width F) D.ι (D.chain l) fun d i => if h : i < 23 then v ((F, a, d), ⟨i, h⟩) else 0
  have : D.line v F l = T := by
    rw [← Nat.mod_eq_of_lt (hT.trans_lt (Nat.lt_size_self _)), ← num_bit, ← e, line]
    simp only [← ha, a.2, true_and]
  rw [this, ← Int.cast_natCast T, hv, hD.rows]
  push_cast
  exact ⟨hT, rfl⟩
/-- If the numbers of all columns in use meet their ties, then the lines are true. -/
theorem lines_true (hD : D.Ok) (hp : Inverts y) (v : In D.n D.ι → Bit) (δ : Fin D.g → Fq)
    (tie : ∀ x, D.Used x → ((bits (width x.1) fun i => v (x, i) : ℕ) : D.base.Res (D.mod x.1)) =
      Design.sign x.1 * value y t (build y t ξ κ).1.1 x + shift δ x) (F : Family) : (D.entries v).True ξ δ F := by
  have line {F : Family} {l : ℕ} (hl : l < D.count F) : D.line v F l ≤ (D.chain l).most (width F) ∧
      (D.line v F l : D.base.Res (D.mod F)) = (Design.sign F : D.base.Res (D.mod F)) * residue D ξ F l + absorbed D δ F l := by
    obtain ⟨a, b⟩ := line_eq hD v F (a := ⟨_, group_lt hD hl⟩) rfl
    refine ⟨a, b.trans ?_⟩
    have col (d) := tie (F, ⟨_, group_lt hD hl⟩, d) ((Nat.mul_div_le ..).trans_lt hl)
    simp only [col, mul_add, sum_add_distrib, mul_left_comm _ (Design.sign F : D.base.Res (D.mod F)), ← mul_sum]
    rw [rows_hidden t ξ κ hp hl rfl, rows_shift hD, group_index, add_assoc, sub_add_cancel]
  cases F
  · intro j
    obtain ⟨a, b⟩ := line (F := .wide) j.2
    refine ⟨(Nat.div_le_div_right a).trans (hD.most _).1, D.toQ.injective ?_⟩
    exact (map_natCast _ _).trans (b.trans (by simp [Design.sign, absorbed, residue]))
  · intro i
    obtain ⟨a, b⟩ := line (F := .small) i.2
    refine ⟨(Nat.div_le_div_right (Nat.add_le_add_right a 15)).trans (hD.most _).2, D.toP.injective ?_⟩
    exact (map_natCast _ _).trans (b.trans (by simp [Design.sign, absorbed, residue]))
end ExactSeeds.SlotBatch.Prep.Key.Values
