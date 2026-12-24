import Ml87.Glaze.Game.Proof.Argument.Masks
import Ml87.Glaze.Groups.Proof.Argument.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.HidesWitness` for keys on small groups.
/-! # What a proof on a block sends before the combinations is uniform, and it meets the laws -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
variable {Γ : Setting}

/-- The opened leaf, the masked `y`, the later entries and the sent bits. -/
abbrev Sent := Opened × (Fin 70 → Score) × Later × (Fin 215 → Bool)
/-- What the prover sends for the witness `w`, the mask `y` of the test and the committed matrix `u`. -/
def sent (w : Spot .block → Score) (y : Fin 70 → ℤ) (u : Spot .block → Score) : Sent :=
  (fun c => w c - u c, fun j => y j - u (spot (533 + j)), fun c => w c - u c, fun i => w (spot (603 + i)) ≠ u (spot (603 + i)))
theorem spot_number {κ : Kind} {n : ℕ} (h : n < 17 * κ.rows) : (spot n : Spot κ).number = n := by
  have : n / 17 < κ.rows := by omega
  simp only [spot, Spot.number, Fin.val_ofNat, Nat.mod_eq_of_lt this, Nat.div_add_mod]
theorem spot_back {κ : Kind} (c : Spot κ) : spot c.number = c := by
  have := c.1.2; have := c.2.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [spot, Spot.number, Fin.val_ofNat]
  · rw [show (17 * c.1.val + c.2.val) / 17 = c.1.val by omega, Nat.mod_eq_of_lt c.1.2]
  · omega
theorem ofNat_sub {n : ℕ} [NeZero n] (a : ℕ) (j : Fin n) : Fin.ofNat n (a + j - a) = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
theorem block_number {n : ℕ} (h : n < 833) : (spot n : Spot .block).number = n := spot_number h
theorem masked_exists (hat : Fin 128 → Score) (ν : Four) : ∃ u, Masked hat ν u := by
  refine ⟨fun c => if h : c.number < 128 then hat ⟨_, h⟩ else if c.number < 132 then ν (Fin.ofNat _ (c.number - 128)) else 0, ⟨fun j => ?_, fun j => ?_⟩, fun i => .inl ?_⟩
  · have := block_number (n := j) (by omega)
    simp only [this, j.2, dif_pos]
  · simp only [block_number (n := 128 + j) (by omega), ofNat_sub]
    rw [dif_neg (by omega), if_pos (by omega)]
  · simp only [block_number (n := 603 + i) (by omega)]
    rw [dif_neg (by omega), if_neg (by omega)]
theorem keyed_exists (x : (Fin 128 → ℤ) × Four) : ∃ u, Keyed x u :=
  ⟨fun c => keyEntry x c.number, fun n hn => congrArg _ (spot_number (κ := .key) (by show n < 1292; omega))⟩
/-- A part that can be read and set may be drawn first. -/
theorem unif_lens {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (get : S → A) (put : A → S → S) (gp : ∀ a s, get (put a s) = a)
    (pg : ∀ s, put (get s) s = s) (pp : ∀ a a' s, put a (put a' s) = put a s) : Common.unif S = (Common.unif A).bind fun a => (Common.unif S).map (put a) :=
  ext_mean fun φ => by
    have inv : Involutive fun x : A × S => (get x.2, put x.1 x.2) := fun x => by simp only [gp, pp, pg]
    have := mean_unif_equiv inv.toPerm fun x => φ x.2
    simp only [mean_unif_prod, mean_const] at this
    simp only [mean_bind, mean_map]
    exact this.symm
/-- The committed matrix for which the prover sends `a`, with the other places of `u`. -/
def place (w : Spot .block → Score) (y : Fin 70 → ℤ) (a : Sent) (u : Spot .block → Score) (c : Spot .block) : Score :=
  if h : IsLeaf c then w c - a.1 ⟨c, h⟩ else if h : IsLater c then w c - a.2.2.1 ⟨c, h⟩ else
  if 533 ≤ c.number ∧ c.number < 603 then y (Fin.ofNat _ (c.number - 533)) - a.2.1 (Fin.ofNat _ (c.number - 533)) else
  if 603 ≤ c.number ∧ c.number < 818 then (if a.2.2.2 (Fin.ofNat _ (c.number - 603)) then 1 - w c else w c) else u c
theorem not_sent {n : ℕ} (h : n < 132 ∨ 533 ≤ n ∧ n < 833) : ¬ IsLeaf (spot n) ∧ ¬ IsLater (spot n) := by
  simp only [IsLeaf, IsLater, block_number (n := n) (by omega)]; omega
variable {w u : Spot .block → Score} {y : Fin 70 → ℤ} {a : Sent}
theorem place_held {n : ℕ} (h : n < 132) : place w y a u (spot n) = u (spot n) := by
  rw [place, dif_neg (not_sent (.inl h)).1, dif_neg (not_sent (.inl h)).2, block_number (by omega), if_neg (by omega), if_neg (by omega)]
theorem place_mask (j : Fin 70) : place w y a u (spot (533 + j)) = y j - a.2.1 j := by
  have := not_sent (n := 533 + j) (by omega)
  rw [place, dif_neg this.1, dif_neg this.2, block_number (by omega), if_pos (by omega), ofNat_sub]
theorem place_bit (i : Fin 215) : place w y a u (spot (603 + i)) = if a.2.2.2 i then 1 - w (spot (603 + i)) else w (spot (603 + i)) := by
  have := not_sent (n := 603 + i) (by omega)
  rw [place, dif_neg this.1, dif_neg this.2, block_number (by omega), if_neg (by omega), if_pos (by omega), ofNat_sub]
theorem later_not_leaf (c : {c // IsLater c}) : ¬ IsLeaf c := by have := c.2; simp only [IsLeaf, IsLater] at this ⊢; omega
theorem Witnesses.bits {sheet : Sheet} {x s r} (hw : Witnesses Γ sheet x s r w) (i : Fin 215) : w (spot (603 + i)) = 0 ∨ w (spot (603 + i)) = 1 := by
  have := hw.2.2.2 (Law.bit i)
  simp only [laws, Law.form, entry, map_sub, map_pow, MvPolynomial.eval_X] at this
  rw [sq, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at this
  exact this
theorem at_spot {c : Spot .block} {a n : ℕ} [NeZero n] (h : a ≤ c.number ∧ c.number < a + n) : spot (a + (Fin.ofNat n (c.number - a)).val) = c := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h.1, spot_back]
theorem flip_back {c c' : Spot .block} (e : c' = c) (hp : w c' = 0 ∨ w c' = 1) (hq : u c' = 0 ∨ u c' = 1) :
    (if decide (w c' ≠ u c') then 1 - w c else w c) = u c := by
  subst e
  generalize w c' = p at *; generalize u c' = q at *
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp
theorem masked_split {sheet : Sheet} {x s r w} (hw : Witnesses Γ sheet x s r w) (y : Fin 70 → ℤ) : ∃ ρ : Sent → PMF (Spot .block → Score),
    given (Common.unif _) (Masked sheet.hat sheet.ν) = (Common.unif Sent).bind ρ ∧ ∀ a, ∀ u ∈ (ρ a).support, Masked sheet.hat sheet.ν u ∧ sent w y u = a := by
  have : Nonempty {u // Masked sheet.hat sheet.ν u} := nonempty_subtype.2 (masked_exists ..)
  have keep (a) (u : {u // Masked sheet.hat sheet.ν u}) : Masked sheet.hat sheet.ν (place w y a u) := by
    refine ⟨⟨fun j => (place_held (by omega)).trans (u.2.1.1 j), fun j => (place_held (by omega)).trans (u.2.1.2 j)⟩, fun i => ?_⟩
    rw [place_bit]; rcases Witnesses.bits hw i with h | h <;> split_ifs <;> simp [h]
  have back (a u) : sent w y (place w y a u) = a := by
    refine Prod.ext (funext fun c => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun c => ?_) (funext fun i => ?_)))
    · simp only [sent, place, dif_pos c.2, sub_sub_cancel]
    · simp only [sent, place_mask, sub_sub_cancel]
    · simp only [sent, place, dif_neg (later_not_leaf c), dif_pos c.2, sub_sub_cancel]
    · simp only [sent, place_bit]
      rcases Witnesses.bits hw i with h | h <;> cases a.2.2.2 i <;> simp [h]
  refine ⟨fun a => (Common.unif {u // Masked sheet.hat sheet.ν u}).map fun u => place w y a u.1, ?_, fun a v hv => ?_⟩
  · refine (Game.Argument.given_unif _).trans ((congrArg (PMF.map Subtype.val) (unif_lens (fun u : {u // Masked sheet.hat sheet.ν u} => sent w y u)
      (fun a u => ⟨_, keep a u⟩) (fun a u => back a u) (fun u => Subtype.ext (funext fun c => ?_)) fun a a' u => Subtype.ext (funext fun c => ?_))).trans ?_)
    rotate_right
    · simp only [PMF.map_bind, PMF.map_comp, comp_def]
    · simp only [place, sent, sub_sub_cancel]
      split_ifs with h₁ h₂ h₃ h₄ h₅
      · rfl
      · rfl
      · rw [at_spot (n := 70) h₃]
      all_goals first | rfl | skip
      all_goals exact flip_back (at_spot (n := 215) h₄) (Witnesses.bits hw _) (u.2.2 _)
    · simp only [place]
      split_ifs <;> rfl
  · obtain ⟨u, -, e⟩ := (PMF.mem_support_map_iff ..).1 hv
    exact e ▸ ⟨keep a u, back a u⟩
/-- Two forms with one value, each at its matrix. -/
structure Alike (W w : Spot .block → Score) (f f' : Form .block) : Prop where eq : MvPolynomial.eval W f = MvPolynomial.eval w f'
namespace Alike
variable {W : Spot .block → Score} {f g f' g' : Form .block}
theorem add (h : Alike W w f f') (h' : Alike W w g g') : Alike W w (f + g) (f' + g') := ⟨by rw [map_add, map_add, h.eq, h'.eq]⟩
theorem sub (h : Alike W w f f') (h' : Alike W w g g') : Alike W w (f - g) (f' - g') := ⟨by rw [map_sub, map_sub, h.eq, h'.eq]⟩
theorem mul (h : Alike W w f f') (h' : Alike W w g g') : Alike W w (f * g) (f' * g') := ⟨by rw [map_mul, map_mul, h.eq, h'.eq]⟩
theorem pow {n : ℕ} (h : Alike W w f f') : Alike W w (f ^ n) (f' ^ n) := ⟨by rw [map_pow, map_pow, h.eq]⟩
theorem smul {x : Score} (h : Alike W w f f') : Alike W w (x • f) (x • f') := ⟨by rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, h.eq]⟩
theorem sum {ι : Type} {s : Finset ι} {f f' : ι → Form .block} (h : ∀ i ∈ s, Alike W w (f i) (f' i)) : Alike W w (∑ i ∈ s, f i) (∑ i ∈ s, f' i) :=
  ⟨by rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).eq⟩
theorem nat {n : ℕ} : Alike W w n n := ⟨by rw [map_natCast, map_natCast]⟩
theorem int {n : ℤ} : Alike W w n n := ⟨by rw [map_intCast, map_intCast]⟩
theorem lit {n : ℕ} [n.AtLeastTwo] : Alike W w (ofNat(n)) (ofNat(n)) := ⟨by rw [map_ofNat, map_ofNat]⟩
theorem const {x : Score} : Alike W w (MvPolynomial.C x) (MvPolynomial.C x) := ⟨by rw [MvPolynomial.eval_C, MvPolynomial.eval_C]⟩
end Alike
attribute [local irreducible] entry ranged in
open Alike in
/-- A law other than those of the bits and the test reads the places below 533 but 135, and the bits. -/
theorem form_congr (L : Line) {t t' : Spoken} {W : Spot .block → Score} (same : t'.shown = t.shown) (hE : ∀ n < 533, n ≠ 135 → W (spot n) = w (spot n))
    (hβ : ∀ i : Fin 215, (t.bits i).toNat + (1 - 2 * (t.bits i).toNat) * W (spot (603 + i)) = (t'.bits i).toNat + (1 - 2 * (t'.bits i).toNat) * w (spot (603 + i)))
    (l : Law) (nb : ∀ i, l ≠ .bit i) (nt : ∀ j, l ≠ .test j) : MvPolynomial.eval W (l.form L t) = MvPolynomial.eval w (l.form L t') := by
  have E (n : ℕ) (h : n < 533 ∧ n ≠ 135 := by omega) : Alike W w (entry n) (entry n) := ⟨by simpa only [entry, MvPolynomial.eval_X] using hE n h.1 h.2⟩
  let β (t : Spoken) (i : ℕ) : Form .block := ((t.bits (Fin.ofNat _ i)).toNat : Form .block) + (1 - 2 * ((t.bits (Fin.ofNat _ i)).toNat : Form .block)) * entry (603 + i)
  have T (i : ℕ) (h : i < 215) : Alike W w (β t i) (β t' i) := by
    have := hβ ⟨i, h⟩
    have e : Fin.ofNat 215 i = ⟨i, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    exact ⟨by simpa only [β, e, entry, map_add, map_mul, map_sub, map_one, map_natCast, map_ofNat, MvPolynomial.eval_X] using this⟩
  have R (first n : ℕ) {x : ℤ} (h : first + n ≤ 215 := by omega) : Alike W w (ranged (β t) first n x) (ranged (β t') first n x) := by
    unfold ranged; exact sum fun i hi => mul int (T _ (by have := Finset.mem_range.1 hi; omega))
  have H {i} (hi : i ∈ Finset.range 32) : Alike W w (β t (17 + (31 + i))) (β t' (17 + (31 + i))) := T _ (by have := Finset.mem_range.1 hi; omega)
  have H' {i} (hi : i ∈ Finset.range 63) : Alike W w (β t (17 + i)) (β t' (17 + i)) := T _ (by have := Finset.mem_range.1 hi; omega)
  have f (i : Fin 257) : Alike W w (∑ l, (t.shown.O i l : Form .block) * entry (272 + l)) (∑ l, (t.shown.O i l : Form .block) * entry (272 + l)) :=
    sum fun l _ => mul int (E _)
  clear hE hβ
  refine Alike.eq ?_
  rcases l with i | _ | _ | _ | _ | _ | (_ | _) | _ | _ | j | _ | _ | _ | _ | j | j | j <;> simp only [Law.form, same]
  · exact absurd rfl (nb i)
  · exact sub (add (sum fun _ _ => pow (E _)) (R _ _)) (pow lit)
  · exact sub (sum fun _ hi => H' hi) ⟨by rw [map_one, map_one]⟩
  · exact sub (E _) (sum fun _ hi => H hi)
  · exact sub (add (sum fun _ hi => mul nat (T _ (by have := Finset.mem_range.1 hi; omega))) (mul nat (E _))) (E _)
  · exact sub (sum fun _ hi => mul nat (H hi)) (mul (E _) (E _))
  · exact sub (sub (E _) (sum fun _ hi => mul int (H' hi))) (R _ _)
  · exact sub (sub (sum fun _ hi => mul int (H' hi)) (E _)) (R _ _)
  · exact sub (add (add (sum fun _ _ => smul (pow (E _))) (pow (E _))) (R _ _)) (pow (by first | exact nat | exact int))
  · exact sub (sub (mul lit (E _)) (R _ _)) (R _ _)
  · exact sub (E _) (smul (add (smul (sum fun _ _ => smul (f _))) (smul (sum fun _ _ => smul (f _)))))
  · exact sub (E _) (f _)
  · exact add (sub (sub (add (sum fun i hi => have := Finset.mem_range.1 hi; mul (E _) (E _)) (mul (E _) (E _))) (mul (pow lit) (E _))) (R _ _)) (pow lit)
  · exact add (sub (E _) (R _ _)) (by first | exact nat | exact int)
  · exact add (sub (add (add (sub (sub const (E _)) (by first | exact nat | exact int)) (mul (mul (by first | exact nat | exact int) (E _)) (E _)))
      (mul (by first | exact nat | exact int) (pow (E _)))) (R _ _)) (by first | exact nat | exact int)
  · exact sub (add (E _) (sum fun _ _ => smul (E _))) const
  · exact sub (add (E _) (sum fun _ _ => smul (E _))) const
  · exact absurd rfl (nt j)
theorem offset_low {sheet : Sheet} {t : Spoken} (hw : Carries sheet.hat sheet.ν w) (hu : Carries sheet.hat sheet.ν u) (leaf : t.leaf = (sent w y u).1)
    (later : t.later = (sent w y u).2.2.1) (n) (h : n < 533) (ne : n ≠ 135) : (u + offset (κ := .block) t) (spot n) = w (spot n) := by
  simp only [Pi.add_apply, offset, leaf, later, sent]
  split_ifs with h₁ h₂ h₃
  · exact add_sub_cancel ..
  · exact add_sub_cancel ..
  · rw [block_number (by omega)] at h₃; omega
  simp only [IsLeaf, IsLater, block_number (n := n) (by omega)] at h₁ h₂
  rw [add_zero]
  by_cases c : n < 128
  · exact (hu.1 ⟨n, c⟩).trans (hw.1 ⟨n, c⟩).symm
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 4, n = 128 + j := ⟨⟨n - 128, by omega⟩, by simp only; omega⟩
    exact (hu.2 j).trans (hw.2 j).symm
theorem offset_bit (t : Spoken) (i : Fin 215) : (u + offset (κ := .block) t) (spot (603 + i)) = u (spot (603 + i)) := by
  have := not_sent (n := 603 + i) (by omega)
  simp only [Pi.add_apply, offset, dif_neg this.1, dif_neg this.2, block_number (n := 603 + i) (by omega)]
  rw [if_neg (by omega), add_zero]
theorem offset_mask (t : Spoken) (j : Fin 70) : (u + offset (κ := .block) t) (spot (533 + j)) = u (spot (533 + j)) + t.y j := by
  have := not_sent (n := 533 + j) (by omega)
  simp only [Pi.add_apply, offset, dif_neg this.1, dif_neg this.2, block_number (n := 533 + j) (by omega), ofNat_sub]
  rw [if_pos (by omega)]
theorem Witnesses.dir {sheet : Sheet} {x s r} (hw : Witnesses Γ sheet x s r w) (i : Fin 257) : w (spot (272 + i)) = x.entry.a i := by
  have e := block_number (n := 272 + i) (by omega)
  rw [hw.2.1 ⟨_, by simp only [IsLeaf, e]; omega⟩]
  simp only [Leaf.entries, e, ofNat_sub]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem flip_bit {p q : Score} (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) :
    ((decide (p ≠ q)).toNat : Score) + (1 - 2 * (decide (p ≠ q)).toNat) * q = (false.toNat : Score) + (1 - 2 * false.toNat) * p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp <;> norm_num
theorem solves_sent {sheet : Sheet} {x s r w u} (hw : Witnesses Γ sheet x s r w) (hu : Masked sheet.hat sheet.ν u) (y : Fin 70 → ℤ) (salt : B32) (G : Wide) :
    let a := sent w y u; let t : Spoken := ⟨s, a.1, salt, a.2.1, G, y + G *ᵥ x.entry.a, a.2.2.1, a.2.2.2⟩
    Solves Γ (κ := .block) t (u + offset (κ := .block) t) := by
  intro a t l
  have low := offset_low (t := t) (y := y) hw.1 hu.1 rfl rfl
  have bit := offset_bit (u := u) t
  have mask := offset_mask (u := u) t
  show MvPolynomial.eval _ (Law.form (Γ.line s.row) t l) = 0
  by_cases hb : ∃ i, l = .bit i
  · obtain ⟨i, rfl⟩ := hb
    simp only [Law.form, entry, map_sub, map_pow, MvPolynomial.eval_X, bit]
    rcases hu.2 i with h | h <;> simp [h]
  by_cases ht : ∃ j, l = .test j
  · obtain ⟨j, rfl⟩ := ht
    have dir (i : Fin 257) := (low (272 + i) (by omega) (by omega)).trans (Witnesses.dir hw i)
    simp only [Law.form, entry, map_sub, map_add, map_sum, map_mul, map_intCast, MvPolynomial.eval_X, mask, dir]
    simp only [t, a, sent, add_sub_cancel, Pi.add_apply, mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul, sub_self]
  have zero : MvPolynomial.eval w (Law.form (Γ.line s.row) ⟨s, 0, 0, 0, 0, 0, 0, fun _ => false⟩ l) = 0 := hw.2.2.2 l
  refine (form_congr _ (t := t) (t' := ⟨s, 0, 0, 0, 0, 0, 0, fun _ => false⟩) rfl low (fun i => ?_) l (fun i e => hb ⟨i, e⟩) fun j e => ht ⟨j, e⟩).trans zero
  rw [bit]
  exact flip_bit (Witnesses.bits hw i) (hu.2 i)

end Glaze.Game.Joined.Argument.Hiding
