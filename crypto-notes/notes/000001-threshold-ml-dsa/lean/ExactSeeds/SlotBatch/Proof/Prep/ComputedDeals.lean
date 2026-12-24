import ExactSeeds.SlotBatch.Statement.Dealers
import ExactSeeds.Proof.LinesFold
import ExactSeeds.Proof.LinesHidden
/-! # True ties of dealers give true lines -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Matrix Design ExactSeeds.Proof
open Common hiding shown
open scoped BigOperators

variable {N : ℕ} {D : Design N}

theorem p_large : (D.base.modulus D.large).p = q := by
  have := Nat.card_congr D.toQ.toEquiv
  rw [Nat.card_zmod, Nat.card_zmod] at this
  exact this.symm
theorem p_small : (D.base.modulus D.small).p = 1021 := by
  have := Nat.card_congr D.toP.toEquiv
  rw [Nat.card_zmod, Nat.card_zmod] at this
  exact this.symm
theorem width_le (s : Stock) : s.width ≤ 23 := by cases s <;> simp [Stock.width]
theorem val_lt {s : Stock} (x : D.base.Res (D.mod s)) : x.val < 2 ^ s.width := by
  have a := p_large (D := D); have b := p_small (D := D)
  have := ZMod.val_lt x
  cases s <;> simp only [Stock.width, Design.mod, q] at * <;> omega
theorem bits_eq {m w : ℕ} (h : w ≤ m) (x : ℕ → Bit) : bits w (fun i : Fin m => x i) = num w x :=
  num_congr fun _ hi => dif_pos (hi.trans_le h)
theorem cast_bits {s : Stock} (x : D.base.Res (D.mod s)) :
    ((bits s.width fun i : Fin 23 => bit x.val i : ℕ) : D.base.Res (D.mod s)) = x := by
  rw [bits_eq (width_le s), num_bit, Nat.mod_eq_of_lt (val_lt x), ZMod.natCast_zmod_val]
theorem group_index (l : ℕ) : D.M * (l / D.M) + (l : ZMod D.M).val = l := by rw [ZMod.val_natCast, Nat.div_add_mod]

/-- The rows of a group are the residues in use, and those of the rest elsewhere. -/
theorem group_hidden {p : D.Pieces} (hp : ∀ s, ∃ B, p.Inverts s B) (r : BatchReq N) (ξ : Residues) (κ : D.Rest) (s : Stock)
    (g : Fin D.n) : (D.code s *ᵥ fun d => p.value (p.hidden r ξ κ) (s, g, d)) = fun i : ZMod D.M =>
      if (D.spot r s).symm (D.M * g + i.val) < D.count r s then D.residue ξ s ((D.spot r s).symm (D.M * g + i.val))
      else κ.1 s g i := by
  have B : p.Inverts s (p.inverse s) := epsilon_spec (hp s)
  generalize hw : (fun i : ZMod D.M => if (D.spot r s).symm (D.M * g + i.val) < D.count r s then
    D.residue ξ s ((D.spot r s).symm (D.M * g + i.val)) else κ.1 s g i) = w
  have e : (fun d => p.value (p.hidden r ξ κ) (s, g, d)) = (fun d => p.value κ.2.1.1 (s, g, d)) +
      p.inverse s *ᵥ (w - D.code s *ᵥ fun d => p.value κ.2.1.1 (s, g, d)) := by
    funext d
    simp only [Pieces.value, Pieces.hidden, hw, Pi.add_apply]
    split_ifs with c
    · rw [mulVec, B.2 d c, zero_dotProduct, add_zero, add_zero]
    · rw [add_assoc]
  rw [e, mulVec_add, mulVec_mulVec, B.1, one_mulVec, add_sub_cancel]
theorem rows_hidden {p : D.Pieces} (hp : ∀ s, ∃ B, p.Inverts s B) {r : BatchReq N} (ξ : Residues) (κ : D.Rest) {s : Stock} {l : ℕ}
    (hl : l < D.count r s) {g : Fin D.n} (hg : g.val = D.spot r s l / D.M) :
    ∑ d, (D.E (D.spot r s l) d : D.base.Res (D.mod s)) * p.value (p.hidden r ξ κ) (s, g, d) = D.residue ξ s l := by
  have := congrFun (group_hidden hp r ξ κ s g) (D.spot r s l : ZMod D.M)
  rw [hg, group_index, Equiv.symm_apply_apply, if_pos hl] at this
  exact this

/-- A matrix that is onto from some columns has a right inverse that is zero on the others. -/
theorem exists_inverse {F R κ ι : Type} [CommRing F] [CommRing R] [Fintype ι] [DecidableEq κ] (φ : F →+* R)
    (E : Matrix κ ι ℤ) (c : ι → Prop) (h : ∀ y, ∃ r : ι → F, (∀ d, c d → r d = 0) ∧ E.map ((↑) : ℤ → F) *ᵥ r = y) :
    ∃ B : Matrix ι κ R, E.map ((↑) : ℤ → R) * B = 1 ∧ ∀ d, c d → B d = 0 := by
  choose z h0 hz using fun i => h (Pi.single i 1)
  refine ⟨of fun d i => φ (z i d), ?_, fun d k => funext fun i => by rw [of_apply, h0 i d k, map_zero]; rfl⟩
  ext j i
  have := congrArg φ (congrFun (hz i) j)
  simp only [mulVec, dotProduct, map_sum, map_apply, map_mul, map_intCast, Pi.single_apply, apply_ite φ, map_one, map_zero] at this
  rw [mul_apply, one_apply, ← this]
  rfl
theorem inverts (hD : D.Ok) {y : D.Order} (hy : y.Ok) (t : D.setting.Sets → Option D.setting.Stream) (ε : D.Spare) (s : Stock) :
    ∃ B, (pieces y t ε).Inverts s B := by
  have : Fact (Nat.Prime q) := ⟨p_large (D := D) ▸ (hD.setting.sizes D.large).prime⟩
  have : Fact (Nat.Prime 1021) := ⟨p_small (D := D) ▸ (hD.setting.sizes D.small).prime⟩
  have a := (hides_iff _ _ _).1 hy.hides.1 D.base.plus.1 D.base.plus.2.le
  have b := (hides_iff _ _ _).1 hy.hides.2 D.base.plus.1 D.base.plus.2.le
  cases s
  exacts [exists_inverse D.toQ.toRingHom D.E _ a, exists_inverse D.toQ.toRingHom D.E _ a,
    exists_inverse D.toP.toRingHom D.E _ b, exists_inverse D.toP.toRingHom D.E _ b]

/-- The public parts of the ties of a group make its rows absorb their public values. -/
theorem rows_shift (hD : D.Ok) (r : BatchReq N) (o : Opened) (s : Stock) (g : Fin D.n) (i : ZMod D.M) :
    ∑ d, (D.E i d : D.base.Res (D.mod s)) * shift r o (s, g, d) =
      absorbed o s ((D.spot r s).symm (D.M * g + i.val)) - ((D.chain i).off s.width : D.base.Res (D.mod s)) := by
  have := congrFun (mulVec_extend (D.code s) D.takes (((D.code s).submatrix id D.takes)⁻¹ *ᵥ fun i : ZMod D.M =>
    absorbed o s ((D.spot r s).symm (D.M * g + i.val)) - ((D.chain i).off s.width : D.base.Res (D.mod s)))) i
  rw [mulVec_mulVec, mul_nonsing_inv ((D.code s).submatrix id D.takes) (hD.unit s), one_mulVec] at this
  exact this
/-- A line is within its bound, and it is the row of its group on the numbers of the columns. -/
theorem line_eq (hD : D.Ok) (r : BatchReq N) (v : In D.n D.ι → Bit) (s : Stock) {l : ℕ} {g : Fin D.n}
    (hg : g.val = D.spot r s l / D.M) :
    D.line r v s l ≤ (D.chain (D.spot r s l)).most s.width ∧ (D.line r v s l : D.base.Res (D.mod s)) =
      ∑ d, (D.E (D.spot r s l) d : D.base.Res (D.mod s)) * (bits s.width fun i => v ((s, g, d), i) : ℕ) +
        (D.chain (D.spot r s l)).off s.width := by
  obtain ⟨T, e, hT, hv⟩ := rows s.width D.ι (D.chain (D.spot r s l)) fun d i => if h : i < 23 then v ((s, g, d), ⟨i, h⟩) else 0
  have : D.line r v s l = T := by
    rw [← Nat.mod_eq_of_lt (hT.trans_lt (Nat.lt_size_self _)), ← num_bit, ← e, line, ← hg]
    simp only [at', dif_pos g.2]
  rw [this, ← Int.cast_natCast T, hv, hD.rows]
  push_cast
  exact ⟨hT, rfl⟩
/-- With true ties a line is its residue, with the sign of its stock, plus what it absorbs. -/
theorem line_true (hD : D.Ok) {r : BatchReq N} {p : D.Pieces} (κ : D.Rest) (ξ : Residues) {e : Family → Option (In D.n D.ι → Bit)}
    (δ : ℕ → Vec 6 Fq) {s : Stock} {v : In D.n D.ι → Bit} (he : e s.family = some v)
    (tie : Tie r p s.family v (if s.family = .round then δ else 0)) {l : ℕ} (hl : l < D.count r s) :
    D.line r (entered r p κ ξ e δ) s l ≤ (D.chain (D.spot r s l)).most s.width ∧
      (D.line r (entered r p κ ξ e δ) s l : D.base.Res (D.mod s)) =
      (sign s : D.base.Res (D.mod s)) * D.residue ξ s l + absorbed { Opened.blank with diff := δ } s l := by
  have lt : D.spot r s l / D.M < D.n := (Nat.div_le_self ..).trans_lt ((tie.2.1 s).2 l hl)
  obtain ⟨a, b⟩ := line_eq hD r (entered r p κ ξ e δ) s (g := ⟨_, lt⟩) rfl
  refine ⟨a, b.trans ?_⟩
  have col (d) : ((bits s.width fun i => entered r p κ ξ e δ ((s, ⟨_, lt⟩, d), i) : ℕ) : D.base.Res (D.mod s)) =
      p.due r (p.hidden r ξ κ) δ (s, ⟨_, lt⟩, d) := by
    by_cases c : p.inside d
    · simp only [entered, if_pos c, he, Option.getD_some]
      refine (tie.2.2 (s, ⟨_, lt⟩, d) rfl ⟨l, hl, rfl⟩ c).trans ?_
      simp only [Pieces.due, Pieces.value, if_pos c]
      cases s <;> rfl
    · simp only [entered, if_neg c]
      exact cast_bits _
  simp only [col, Pieces.due, mul_add, sum_add_distrib, mul_left_comm _ (sign s : D.base.Res (D.mod s)), ← mul_sum]
  rw [rows_hidden tie.1 ξ κ hl rfl, rows_shift hD, group_index, Equiv.symm_apply_apply, add_assoc, sub_add_cancel]

theorem deals : Deals := fun _ D hD r p κ ξ e δ F v he tie => by
  have most := hD.most.2.2
  have k : 2 ^ D.k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hD.most.2.1
  cases F
  · intro l hl
    obtain ⟨a, b⟩ := line_true hD κ ξ δ (s := .nonce) he tie hl
    refine ⟨((Nat.div_le_div_right a).trans_lt (most _).1).le.trans (k.trans (by decide)), D.toQ.injective ?_⟩
    exact (map_natCast _ _).trans (b.trans (by simp [sign, Stock.family, absorbed, residue]))
  · intro a ha i
    obtain ⟨c, b⟩ := line_true hD κ ξ δ (s := .round) (l := 1536 * a + i) he tie (by have := i.2; simp only [count]; omega)
    refine ⟨(Nat.div_le_div_right c).trans_lt (most _).1, D.toQ.injective ?_⟩
    have e₁ : (1536 * a + i.val) / 1536 = a := by have := i.2; omega
    have e₂ : (1536 * a + i.val) % 1536 = i := by have := i.2; omega
    exact (map_natCast _ _).trans (b.trans (by simp [sign, Stock.family, absorbed, residue, e₁, e₂]))
  · intro u l hl
    obtain ⟨a, b⟩ := line_true hD κ ξ δ (s := .digit u) he tie hl
    refine ⟨(Nat.div_le_div_right (a.trans (Nat.le_add_right _ 1024))).trans (most _).2, D.toP.injective ?_⟩
    exact (map_natCast _ _).trans (b.trans (by simp [sign, Stock.family, absorbed, residue]))
  · intro P i hi j hj
    have pos := (D.lay P).pos
    obtain ⟨a, b⟩ := line_true hD κ ξ δ (s := .mask P) (l := (D.lay P).slots * i + j) he tie
      ((Nat.add_lt_add_left hj _).trans_le (Nat.mul_le_mul_left _ hi))
    refine ⟨(Nat.div_le_div_right (Nat.add_le_add_right a 1024)).trans (most _).2, D.toP.injective ?_⟩
    have e₁ : ((D.lay P).slots * i + j) / (D.lay P).slots = i := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hj, add_zero]
    have e₂ : ((D.lay P).slots * i + j) % (D.lay P).slots = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [map_sub, map_neg, apply_ite D.toP, map_ofNat, map_ofNat]
    refine (map_natCast _ _).trans (b.trans ?_)
    simp only [sign, Stock.family, absorbed, residue, e₁, e₂, if_true]
    split_ifs <;> push_cast <;> ring
end ExactSeeds.SlotBatch.Prep.Proof
