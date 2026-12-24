import Nunatak.Statement.Attempt
/-! # Coverage at one coefficient, and the number of hidden nonce pieces with a given rounding

`Covers` puts the hidden piece in the third place. Here the hidden piece is moved to any place, coverage is read as a
congruence of integers, and the hidden nonce pieces that give a rounding are counted: `q` at each coefficient, so `q^1280`
in all. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators

section Place
variable {k b : ℕ}

theorem rnd_rot (y1 y2 y3 : ZMod (k * q)) : rnd k b y1 y2 y3 = rnd k b y2 y3 y1 := by
  unfold rnd
  rw [show index k b y1 + index k b y2 + index k b y3 = index k b y2 + index k b y3 + index k b y1 by omega]
theorem rnd_swap (y1 y2 y3 : ZMod (k * q)) : rnd k b y1 y2 y3 = rnd k b y1 y3 y2 := by
  unfold rnd
  rw [show index k b y1 + index k b y2 + index k b y3 = index k b y1 + index k b y3 + index k b y2 by omega]

/-- The first of the two pieces that a party without piece `J` holds. -/
def known1 {α : Type} (J : Piece) (Y : Piece → α) : α := if J = 0 then Y 1 else Y 0
/-- The second of the two pieces that a party without piece `J` holds. -/
def known2 {α : Type} (J : Piece) (Y : Piece → α) : α := if J = 2 then Y 1 else Y 2

theorem piece_cases (J : Piece) : J = 0 ∨ J = 1 ∨ J = 2 := by fin_cases J <;> simp
theorem rnd_update (J : Piece) (Y : Piece → ZMod (k * q)) (x : ZMod (k * q)) :
    rnd k b (update Y J x 0) (update Y J x 1) (update Y J x 2) = rnd k b (known1 J Y) (known2 J Y) x := by
  obtain rfl | rfl | rfl := piece_cases J
  · rw [update_self, update_of_ne (by decide), update_of_ne (by decide)]; exact rnd_rot x (Y 1) (Y 2)
  · rw [update_of_ne (by decide), update_self, update_of_ne (by decide)]; exact rnd_swap (Y 0) x (Y 2)
  · rw [update_of_ne (by decide), update_of_ne (by decide), update_self]; rfl
theorem val_update (J : Piece) (Y : Piece → ZMod (k * q)) (x : ZMod (k * q)) :
    (update Y J x 0).val + (update Y J x 1).val + (update Y J x 2).val =
      (known1 J Y).val + (known2 J Y).val + x.val := by
  obtain rfl | rfl | rfl := piece_cases J
  · rw [update_self, update_of_ne (by decide), update_of_ne (by decide)]
    show x.val + (Y 1).val + (Y 2).val = (Y 1).val + (Y 2).val + x.val
    omega
  · rw [update_of_ne (by decide), update_self, update_of_ne (by decide)]
    show (Y 0).val + x.val + (Y 2).val = (Y 0).val + (Y 2).val + x.val
    omega
  · rw [update_of_ne (by decide), update_of_ne (by decide), update_self]; rfl

theorem rep_dvd_of {n : ℕ} [NeZero n] (a0 : ℤ) (y1 y2 y3 : ZMod n) (Q r : ℕ) :
    (n : ℤ) ∣ ((y1.val + y2.val + y3.val : ℕ) : ℤ) - Q * r -
      (a0 + ((y1 + y2 + y3 - (Q : ZMod n) * (r : ZMod n) - (a0 : ZMod n)).val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring
theorem rep_dvd8 (a0 : ℤ) (y1 y2 y3 : ZMod (8 * q)) :
    ((8 * q : ℕ) : ℤ) ∣ ((y1.val + y2.val + y3.val : ℕ) : ℤ) - q * (rnd 8 b y1 y2 y3).val -
      repFrom 8 a0 (rem 8 b y1 y2 y3) :=
  rep_dvd_of a0 y1 y2 y3 q (rnd 8 b y1 y2 y3).val
end Place

theorem cell16 : cell 16 = 128 := by unfold cell; norm_num

/-- Coverage of a nonce with the hidden piece in place `J`: each rounding and each value of the window come from a
hidden piece. -/
theorem cover_hidden (hc : Covers) (J : Piece) (Y : Piece → ZMod (8 * q)) :
    ∃ a0 : ℤ, -128 ≤ a0 ∧ a0 ≤ 128 ∧ ∀ (g : ZMod 8) (N : ℤ), a0 ≤ N → N < a0 + q →
      ∃ x, rnd 8 16 (update Y J x 0) (update Y J x 1) (update Y J x 2) = g ∧
        ((8 * q : ℕ) : ℤ) ∣ (((update Y J x 0).val + (update Y J x 1).val + (update Y J x 2).val : ℕ) : ℤ) -
          q * g.val - N := by
  obtain ⟨a0, l, u, -, hu⟩ := hc 8 16 (known1 J Y) (known2 J Y) (by norm_num) (by norm_num) (by norm_num)
  rw [cell16] at l u
  refine ⟨a0, by exact_mod_cast l, by exact_mod_cast u, fun g N h0 h1 => ?_⟩
  obtain ⟨x, ⟨hx, hN⟩, -⟩ := hu g N h0 h1
  refine ⟨x, by rw [rnd_update, hx], ?_⟩
  have := rep_dvd8 (b := 16) a0 (known1 J Y) (known2 J Y) x
  rwa [hx, hN, ← val_update] at this

/-- Each rounding comes from exactly `q` hidden pieces of one coefficient of a nonce. -/
theorem card_fiber_of (hc : Covers) (J : Piece) (Y : Piece → ZMod (8 * q)) (g : ZMod 8) :
    #{x : ZMod (8 * q) | rnd 8 16 (update Y J x 0) (update Y J x 1) (update Y J x 2) = g} = q := by
  obtain ⟨a0, -, -, hw, hu⟩ := hc 8 16 (known1 J Y) (known2 J Y) (by norm_num) (by norm_num) (by norm_num)
  have hI : #(Finset.Ico a0 (a0 + q)) = q := by simp
  refine (Finset.card_bij (t := Finset.Ico a0 (a0 + (q : ℤ)))
    (fun x _ => repFrom 8 a0 (rem 8 16 (known1 J Y) (known2 J Y) x)) ?_ ?_ ?_).trans hI
  · intro x _
    rw [Finset.mem_Ico]
    exact ⟨by unfold repFrom; omega, hw x⟩
  · intro x1 h1 x2 h2 e
    simp only [mem_filter, mem_univ, true_and, rnd_update] at h1 h2
    exact (hu g _ (by unfold repFrom; omega) (hw x1)).unique ⟨h1, rfl⟩ ⟨h2, e.symm⟩
  · intro N hN
    rw [Finset.mem_Ico] at hN
    obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hu g N hN.1 hN.2
    exact ⟨x, by simp only [mem_filter, mem_univ, true_and, rnd_update, hx1], hx2⟩

theorem update_at {α : Type} {n : ℕ} (X : Piece → Fin n → α) (J : Piece) (x : Fin n → α) (K : Piece) (i : Fin n) :
    update X J x K i = update (fun K => X K i) J (x i) K := by
  by_cases h : K = J
  · subst h; simp
  · simp [h]

/-- The hidden nonce pieces that give a rounding number `q^1280`. -/
theorem card_nonceFiber_of (hc : Covers) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280 := by
  have e : ({x : NoncePiece | gOf (update X J x) = g} : Finset NoncePiece) = Fintype.piFinset fun i =>
      ({a : ZMod (8 * q) | rnd 8 16 (update (fun K => X K i) J a 0) (update (fun K => X K i) J a 1)
        (update (fun K => X K i) J a 2) = g i} : Finset (ZMod (8 * q))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, gOf, update_at]
  rw [e, Fintype.card_piFinset]
  simp only [card_fiber_of hc, prod_const, card_univ, Fintype.card_fin]
end Nunatak
