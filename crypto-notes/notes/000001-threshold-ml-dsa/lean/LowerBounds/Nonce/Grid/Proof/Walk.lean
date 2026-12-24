import Common.Tools.Mean
import LowerBounds.Nonce.Grid.Statement
/-! # The walk between keys and pieces -/
noncomputable section
namespace LowerBounds.Nonce.Grid
open Common Classical Finset Function
open scoped ENNReal
variable {Key : Type} {n T M u : ℕ} [NeZero M] [NeZero u] (X : Attempt Key n T M u)

theorem grid_unique {j j' : Fin n → Fin M} {y k} (h : X.response j y k = X.response j' y k) : j = j' :=
  funext fun i => Fin.ext (by
    have := congrFun h i
    simp only [Attempt.response, add_left_inj] at this
    exact_mod_cast mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne u)) this)

/-- The chance of a pass at the one point of the grid that the pieces, the key and the response fix, if there is one. -/
def at' (y : Fin T → Fin n → ZMod u) (k : Key) (z : Fin n → ℤ) : ℝ≥0∞ := ∑ j, if X.response j y k = z then X.pass j y k else 0
/-- The pieces add up to the residue that the response and the key demand. -/
def Fits (y : Fin T → Fin n → ZMod u) (k : Key) (z : Fin n → ℤ) : Prop :=
  ∑ h, y h = fun i => ((z i - X.shift k i : ℤ) : ZMod u)

theorem at_response (j y k) : at' X y k (X.response j y k) = X.pass j y k := by
  rw [at', sum_eq_single j (fun j' _ e => if_neg fun h => e (grid_unique X h)) (by simp), if_pos rfl]
theorem fits_response (j y k) : Fits X y k (X.response j y k) := funext fun i => by
  simp [Attempt.response]
theorem exists_of_ne {y k z} (h : at' X y k z ≠ 0) : ∃ j, X.pass j y k ≠ 0 ∧ X.response j y k = z := by
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at hj with e
  exacts [⟨j, hj, e⟩, absurd rfl hj]

theorem sum_update_add (y : Fin T → Fin n → ZMod u) (h : Fin T) (x) : ∑ g, update y h x g = ∑ g, y g + (x - y h) := by
  rw [sum_update_of_mem (mem_univ h), ← add_sum_erase _ y (mem_univ h), sdiff_singleton_eq_erase]; abel

theorem shown_eq {y k z} (hy : Fits X y k z) (h : Fin T) : X.shown h k y z =
    at' X y k z / Fintype.card (Fin n → Fin M) / Fintype.card (Fin n → ZMod u) := by
  simp only [Attempt.shown, mean_unif]
  rw [sum_eq_single (y h) (fun x _ e => ?_) (by simp), update_eq_self, at']
  refine ENNReal.div_eq_zero_iff.2 (.inl (by_contra fun ne => e ?_))
  obtain ⟨j, -, rfl⟩ := exists_of_ne X (y := update y h x) ne
  have := fits_response X j (update y h x) k
  rw [Fits, sum_update_add, hy, add_eq_left, sub_eq_zero] at this
  exact this

theorem div_cancel {a b : ℝ≥0∞} {c : ℕ} (hc : 0 < c) (h : a / c = b / c) : a = b :=
  (ENNReal.mul_left_inj (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top c))
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hc.ne'))).1 h

/-- The difference of two shifts, modulo `u`. -/
def diff (k k' : Key) : Fin n → ZMod u := fun i => ((X.shift k i - X.shift k' i : ℤ) : ZMod u)

theorem fits_step {y k z} (hy : Fits X y k z) (h : Fin T) (k') : Fits X (y + Pi.single h (diff X k k')) k' z := by
  simp only [Fits, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true] at hy ⊢
  rw [hy]; funext i; simp [diff]

/-- One party takes up a change of key. -/
theorem step (hE : X.Exact) {y k z} (hy : Fits X y k z) (h : Fin T) (k') :
    at' X y k z = at' X (y + Pi.single h (diff X k k')) k' z := by
  have e : X.shown h k' y z = X.shown h k' (y + Pi.single h (diff X k k')) z := by
    have : ∀ x, update y h x = update (y + Pi.single h (diff X k k')) h x := fun x => funext fun g => by
      by_cases c : g = h
      · subst c; simp
      · simp [c]
    simp only [Attempt.shown, this]
  have := (hE h k k' y z).trans e
  rw [shown_eq X hy, shown_eq X (fits_step X hy h k')] at this
  exact div_cancel Fintype.card_pos (div_cancel Fintype.card_pos this)

/-- The moves of the pieces that keep their sum and the chance of a pass. -/
def moves (k : Key) (z : Fin n → ℤ) : AddSubgroup (Fin T → Fin n → ZMod u) where
  carrier := {e | ∑ h, e h = 0 ∧ ∀ y, Fits X y k z → at' X y k z = at' X (y + e) k z}
  zero_mem' := ⟨by simp, fun y _ => by rw [add_zero]⟩
  add_mem' := fun {a b} ha hb => ⟨by simp [sum_add_distrib, ha.1, hb.1], fun y hy => by
    rw [ha.2 y hy, ← add_assoc]
    exact hb.2 _ (by simpa only [Fits, Pi.add_apply, sum_add_distrib, ha.1, add_zero] using hy)⟩
  neg_mem' := fun {a} ha => ⟨by simp [ha.1], fun y hy => by
    rw [ha.2 (y + -a) (by simpa only [Fits, Pi.add_apply, Pi.neg_apply, sum_add_distrib, sum_neg_distrib, ha.1, neg_zero,
      add_zero] using hy), neg_add_cancel_right]⟩

theorem swap_mem (hG : X.Generates) (hE : X.Exact) (k z) (h h' : Fin T) (d : Fin n → ZMod u) :
    (Pi.single h d - Pi.single h' d : Fin T → Fin n → ZMod u) ∈ moves X k z := by
  let f : (Fin n → ZMod u) →+ Fin T → Fin n → ZMod u :=
    AddMonoidHom.single (fun _ => Fin n → ZMod u) h - AddMonoidHom.single (fun _ => Fin n → ZMod u) h'
  have base : ∀ k', diff X k k' ∈ (moves X k z).comap f := fun k' => ⟨by simp [f, sum_sub_distrib, sum_pi_single'], fun y hy => by
    rw [step X hE hy h k', step X hE (fits_step X hy h k') h' k]
    congr 1
    have : diff X k' k = -diff X k k' := funext fun i => by simp [diff]
    simp only [this, f, Pi.single_neg, AddMonoidHom.sub_apply, AddMonoidHom.single_apply]; abel⟩
  have : (moves X k z).comap f = ⊤ := top_le_iff.1 (hG ▸ (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨k₁, k₂, rfl⟩
    have e : (fun i => ((X.shift k₁ i - X.shift k₂ i : ℤ) : ZMod u)) = diff X k k₂ - diff X k k₁ := by
      funext i; simp [diff]
    exact e ▸ sub_mem (base k₂) (base k₁)))
  exact (this ▸ AddSubgroup.mem_top d : d ∈ (moves X k z).comap f)

theorem at_eq (h₀ : Fin T) (hG : X.Generates) (hE : X.Exact) {y y' k k' z} (hy : Fits X y k z) (hy' : Fits X y' k' z) :
    at' X y k z = at' X y' k' z := by
  rw [step X hE hy h₀ k']
  replace hy := fits_step X hy h₀ k'
  generalize y + Pi.single h₀ (diff X k k') = y at hy
  have s : ∑ h, (y' - y) h = 0 := by simp only [Pi.sub_apply, sum_sub_distrib]; rw [hy, hy', sub_self]
  have : y' - y ∈ moves X k' z := by
    have := sum_mem fun h (_ : h ∈ univ) => swap_mem X hG hE k' z h h₀ ((y' - y) h)
    have e : ∑ h, (Pi.single h₀ ((y' - y) h) : Fin T → Fin n → ZMod u) = 0 :=
      (map_sum (AddMonoidHom.single (fun _ => Fin n → ZMod u) h₀) _ _).symm.trans (by rw [s, map_zero])
    rwa [sum_sub_distrib, univ_sum_single, e, sub_zero] at this
  rw [this.2 y hy, add_sub_cancel]

theorem readsResponse : ReadsResponse := fun Key n T M u _ _ X hT hG hE =>
  ⟨fun z => ⨆ (y) (k) (_ : Fits X y k z), at' X y k z, fun j y k => (at_response X j y k).symm.trans (le_antisymm
    (le_iSup₂_of_le y k (le_iSup (fun _ => at' X y k _) (fits_response X j y k)))
    (iSup₂_le fun _ _ => iSup_le fun h => (at_eq X ⟨0, by omega⟩ hG hE h (fits_response X j y k)).le))⟩

end LowerBounds.Nonce.Grid
