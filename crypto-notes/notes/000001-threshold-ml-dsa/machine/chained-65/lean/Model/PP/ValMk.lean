import Model.PP.ValSol
set_option linter.unusedSectionVars false
namespace E2E.PP.Val
open MM.Index hiding nA base
open Lean.Grind MM MM.Packed MM.Packed.Lay MM.Packed.Layout Classical

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι] {T : Task} (L : Layout F E ι T)
  (a : Nat → Nat → F) (b : Nat → F) (τ : Nat → Nat → F) (sh : Nat → F)

noncomputable def mkS (n g : Nat) : F :=
  if n < T.wd * T.nmx then
    (if h : ∃ p, p < T.b ∧ T.mx p = n then I L τ 11 (.mres (choose h)) g - a (iretM T (choose h)) g else a n g)
  else if n < T.wd * T.nmx + T.R then τ (n - T.wd * T.nmx) g * a (iρ T (n - T.wd * T.nmx)) g
  else if n < T.wd * T.nmx + T.R + PM T then
    I L τ 11 (.res (n - (T.wd * T.nmx + T.R))) g - a (iret T (n - (T.wd * T.nmx + T.R))) g
  else a n g
noncomputable def mkW1 (n : Nat) : F :=
  if h : ∃ x : Nat × Nat, x.1 < T.b ∧ x.2 < T.κ ∧ T.un (T.n6 L.live x.1) x.2 = n then
    clear L τ 6 (L.non (choose h).1) (choose h).2 - b (baseW T + T.κ * (choose h).1 + (choose h).2)
  else if h : ∃ x : Nat × Nat, (2 * T.G ≤ x.1 ∧ x.1 < 248 * T.G) ∧ x.2 < T.κ ∧ T.un (T.n11 x.1) x.2 = n then
    clear L τ 11 (L.fin (choose h).1) (choose h).2 - L.word (choose h).1 (choose h).2
  else if oS T ≤ n ∧ n < oU T then sh (n - oS T) else b n
noncomputable def mkW (n : Nat) : F :=
  if oU T ≤ n ∧ n < oX T then uV L (mkW1 L b τ sh) (n - oU T) - L.us (n - oU T) else mkW1 L b τ sh n

theorem mkS_hi {n : Nat} (hn : T.n0 - 24 ≤ n) : mkS L a τ n = a n := by
  have pl := places T
  funext g; unfold mkS; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem mkS_free {n : Nat} (h1 : n < T.wd * T.nmx) (h2 : ∀ p, p < T.b → T.mx p ≠ n) (g : Nat) : mkS L a τ n g = a n g := by
  unfold mkS; rw [if_pos h1, dif_neg fun ⟨p, hp, e⟩ => h2 p hp e]
theorem mkS_mx {p : Nat} (hp : p < T.b) (g : Nat) : mkS L a τ (T.mx p) g = I L τ 11 (.mres p) g - a (iretM T p) g := by
  have ex : ∃ q, q < T.b ∧ T.mx q = T.mx p := ⟨p, hp, rfl⟩
  unfold mkS; rw [if_pos (T.mx_lt hp), dif_pos ex, T.mx_inj (choose_spec ex).2]
theorem mkS_src {z : Nat} (hz : z < T.R) (g : Nat) : mkS L a τ (isrc T z) g = τ z g * a (iρ T z) g := by
  unfold mkS isrc; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem mkS_msk {i : Nat} (hi : i < PM T) (g : Nat) : mkS L a τ (imask T i) g = I L τ 11 (.res i) g - a (iret T i) g := by
  unfold mkS imask; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

variable {L} (h : Shape L)
include h
theorem mkW1_hi {n : Nat} (hn : oS T ≤ n) : mkW1 L b τ sh n = if n < oU T then sh (n - oS T) else b n := by
  unfold mkW1
  rw [dif_neg fun ⟨x, h1, h2, e⟩ => by have := un6_lt h h1 h2; omega,
    dif_neg fun ⟨x, h1, h2, e⟩ => by have := un11_lt h1.1 h1.2 h2; omega]
  simp only [hn, true_and]
theorem mkW1_n6 {p g : Nat} (hp : p < T.b) (hg : g < T.κ) :
    mkW1 L b τ sh (T.un (T.n6 L.live p) g) = clear L τ 6 (L.non p) g - b (baseW T + T.κ * p + g) := by
  have ex : ∃ x : Nat × Nat, x.1 < T.b ∧ x.2 < T.κ ∧ T.un (T.n6 L.live x.1) x.2 = T.un (T.n6 L.live p) g := ⟨(p, g), hp, hg, rfl⟩
  have s := choose_spec ex
  have u := T.un_inj s.2.1 hg s.2.2
  unfold mkW1; rw [dif_pos ex, u.1, T.n6_inj h.live s.1 hp u.2]
theorem mkW1_n11 {j g : Nat} (h1 : 2 * T.G ≤ j) (h2 : j < 248 * T.G) (hg : g < T.κ) :
    mkW1 L b τ sh (T.un (T.n11 j) g) = clear L τ 11 (L.fin j) g - L.word j g := by
  have ex : ∃ x : Nat × Nat, (2 * T.G ≤ x.1 ∧ x.1 < 248 * T.G) ∧ x.2 < T.κ ∧ T.un (T.n11 x.1) x.2 = T.un (T.n11 j) g :=
    ⟨(j, g), ⟨h1, h2⟩, hg, rfl⟩
  have s := choose_spec ex
  have u := T.un_inj s.2.1 hg s.2.2
  have e : (choose ex).1 = j := by have := u.2; have := s.1; unfold Task.n11 at *; omega
  unfold mkW1
  rw [dif_neg fun ⟨x, x1, x2, y⟩ => by
    have := (T.un_inj x2 hg y).2; have := T.n6_lt h.live x1; unfold Task.n11 at *; omega, dif_pos ex, u.1, e]
theorem mkW_lo {n : Nat} (hn : n < oU T ∨ oX T ≤ n) : mkW L b τ sh n = mkW1 L b τ sh n := by
  unfold mkW; rw [if_neg (by omega)]
theorem mkW_hi {n : Nat} (hn : oX T ≤ n) : mkW L b τ sh n = b n := by
  have pl := places T
  rw [mkW_lo b τ sh h (.inr hn), mkW1_hi b τ sh h (by omega), if_neg (by omega)]
theorem mkW_sh {j : Nat} (hj : j < 2816) : mkW L b τ sh (oS T + j) = sh j := by
  have pl := places T
  rw [mkW_lo b τ sh h (.inl (by omega)), mkW1_hi b τ sh h (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem mkW_free {n : Nat} (h1 : n < oS T) (h2 : ∀ r j g, T.IsUnp r j → g < T.κ → T.un (T.unp L.live r j) g ≠ n) :
    mkW L b τ sh n = b n := by
  have pl := places T
  rw [mkW_lo b τ sh h (.inl (by omega))]
  unfold mkW1
  rw [dif_neg fun ⟨x, x1, x2, y⟩ => h2 6 x.1 x.2 (.inl ⟨rfl, x1⟩) x2 y,
    dif_neg fun ⟨x, x1, x2, y⟩ => h2 11 x.1 x.2 (.inr ⟨rfl, x1⟩) x2 y, if_neg (by omega)]

variable {a b τ}
theorem mk_eqs (e : Eqs L a b) (hτ : ∀ z g, τ z g * τ z g = 1)
    (hb : ∀ j, j < 2 * T.G → ∀ g, g < T.κ → clear L τ 11 (L.fin j) g = L.word j g) :
    Eqs L (mkS L a τ) (mkW L b τ sh) ∧ ∀ z g, z < T.R → g < T.κ → sg T (mkS L a τ) z g = τ z g := by
  have pl := places T
  have hi : ∀ n, base T ≤ n → mkS L a τ n = a n := fun n hn => mkS_hi L a τ (by omega)
  have e1 : ∀ z g, z < T.R → g < T.κ → sg T (mkS L a τ) z g = τ z g := fun z g hz hg => by
    have x := idx (PM_pos (T := T)) (b_pos T) hz
    have := e.inv z hz g hg
    rw [sg, mkS_src L a τ hz, hi _ (by omega)]; grind
  have e2 : ∀ x, L.AtomOk 11 x → ∀ g, g < T.κ → av T (mkS L a τ) g x = I L τ 11 x g := fun x hx g hg => by
    cases x with
    | res i => have y := idx hx.1 (b_pos T) (R_pos (T := T)); rw [av, mkS_msk L a τ hx.1, hi _ (by omega)]; grind
    | mres p => have y := idx (PM_pos (T := T)) hx.1 (R_pos (T := T)); rw [av, mkS_mx L a τ hx.1, hi _ (by omega)]; grind
  obtain ⟨k1, k2, k3⟩ := of_ideal h e1 e2
  have nc : ∀ p g, p < T.b → g < T.κ → ncV L (mkW L b τ sh) p g = ncV L (mkW1 L b τ sh) p g := fun p g hp hg => by
    have := un6_lt h hp hg
    rw [ncV, ncV, mkW_lo b τ sh h (.inl (by omega)), mkW_lo b τ sh h (.inr (by omega))]
  refine ⟨⟨fun n hn g hg => ?_, fun n hn g hg => ?_, k2, k3, fun p hp g hg => ?_, fun j hj g hg => ?_, fun t ht => ?_⟩, e1⟩
  · have x := idx (PM_pos (T := T)) (b_pos T) hn
    have := hτ n g
    rw [mkS_src L a τ hn, hi _ (by omega)]; grind
  · have x := idx (PM_pos (T := T)) (b_pos T) hn
    rw [hi _ (by omega), hi _ (by omega)]; exact e.inv n hn g hg
  · rw [k1 6 _ g (by omega) (h.non p) hg, nc p g hp hg, ncV, mkW1_n6 b τ sh h hp hg, mkW1_hi b τ sh h (by omega), if_neg (by omega)]
    grind
  · rw [k1 11 _ g (by omega) (h.fin j) hg, tdV]
    split
    · exact hb j ‹_› g hg
    · have := un11_lt (by omega : 2 * T.G ≤ j) hj hg
      rw [mkW_lo b τ sh h (.inl (by omega)), mkW1_n11 b τ sh h (by omega) hj hg]; grind
  · rw [uV_congr h nc (fun j hj => mkW_lo b τ sh h (.inl (by omega))) t]
    unfold mkW; rw [if_pos (by omega), Nat.add_sub_cancel_left]; grind

end E2E.PP.Val
