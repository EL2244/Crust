import Rime.Correctness.Proof.Combine
/-! # The opened sum, and where Steer places it -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common
attribute [local irreducible] Phases.best nearest

/-! ## The opened sum -/
theorem cell_near (w : Vec 6 Fq) (i) : ((cellOf w).wrap (t := 1) i).val = (cellOf w i).val ∧
    |2048 * ((w i).val : ℤ) - (2 * (cellOf w i).val + 1) * 8380417| ≤ 2048 * 4099 := by
  have a : (w i).val < 8380417 := ZMod.val_lt _
  have c : (cellOf w i).val = ((w i).val + (w i).val / 1024) / 8192 := Nat.mod_eq_of_lt (by omega)
  refine ⟨ZMod.val_natCast_of_lt (cellOf w i).isLt, ?_⟩
  rw [c, abs_le]; omega
theorem opened_near {ι : Type} (S : Finset ι) (hS : S.Nonempty) (w : ι → Vec 6 Fq) :
    size (centred (openSum #S (∑ j ∈ S, (cellOf (w j)).wrap) - ∑ j ∈ S, w j)) ≤ 4100 * #S := by
  refine size_le_iff.2 fun i => ?_
  have pos := card_pos.2 hS
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ∑ j ∈ S, (cellOf (w j) i).val := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ∑ j ∈ S, (w j i).val := ⟨_, rfl⟩
  have v : ((∑ j ∈ S, (cellOf (w j)).wrap (t := 1)) i).val = x % 1024 := by
    rw [Finset.sum_apply, hx]; simp only [High.wrap]; rw [← Nat.cast_sum]; exact ZMod.val_natCast _ _
  have e : |2048 * (a : ℤ) - (2 * x + #S) * 8380417| ≤ #S * (2048 * 4099) := by
    have : 2048 * (a : ℤ) - (2 * x + #S) * 8380417 = ∑ j ∈ S, (2048 * ((w j i).val : ℤ) - (2 * (cellOf (w j) i).val + 1) * 8380417) := by
      rw [hx, ha, sum_sub_distrib, ← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]; simp
    rw [this]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => (cell_near (w j) i).2).trans (by simp))
  have s : (∑ j ∈ S, w j) i = (a : ℤ) := by rw [Finset.sum_apply, ha]; simp
  refine size_le_of_int (e := ((2 * (x % 1024) + #S) * 8380417 / 2048 : ℕ) + (x / 1024 : ℕ) * 8380417 - a) ?_ ?_
  · rw [Pi.sub_apply, s, openSum, v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat, q_zero,
      mul_zero, add_zero]
    rfl
  · rw [abs_le] at e; omega

/-! ## Phases -/
/-- v is the phase of x, up to n roundings. -/
def Tracks (x : Fq) (v : ZMod (2 ^ 16)) (n : ℕ) : Prop := ∃ a b : ℤ, x = a ∧ v = b ∧ |65536 * a - 8380417 * b| ≤ n * 4190208
theorem Tracks.add {x y v w m n} (h : Tracks x v m) (h' : Tracks y w n) : Tracks (x + y) (v + w) (m + n) :=
  let ⟨a, b, e₁, e₂, l⟩ := h; let ⟨c, d, f₁, f₂, l'⟩ := h'
  ⟨a + c, b + d, by rw [e₁, f₁, Int.cast_add], by rw [e₂, f₂, Int.cast_add], by rw [abs_le] at *; push_cast; omega⟩
theorem Tracks.neg {x v n} (h : Tracks x v n) : Tracks (-x) (-v) n :=
  let ⟨a, b, e₁, e₂, l⟩ := h; ⟨-a, -b, by rw [e₁, Int.cast_neg], by rw [e₂, Int.cast_neg], by rw [abs_le] at *; omega⟩
theorem tracks_phase (w : Vec 6 Fq) (i) : Tracks (w i) (phase w i) 1 :=
  ⟨(w i).val, (((w i).val * 2 ^ 16 + q / 2) / q : ℕ), by simp, (Int.cast_natCast _).symm, by rw [abs_le]; simp only [q]; omega⟩
/-- The product of a polynomial with X^e, for e below 512. -/
theorem mul_mono (a : Fin 256 → Fq) (v : Vec 5 Fq) (j : Fin 5) (k : Fin 256) {e : ℕ} (he : e < 512)
    (h : ∀ m : Fin 256, v (finProdFinEquiv (j, m)) = if e = m then 1 else if e = m + 256 then -1 else 0) :
    ringMul a v j k = if (k.val < e % 256) != (256 ≤ e) then -a (k - .ofNat 256 e) else a (k - .ofNat 256 e) := by
  have t : (Fin.ofNat 256 e).val = e % 256 := rfl
  rw [ringMul, sum_eq_single (Fin.ofNat 256 e) (fun m _ n => ?_) (by simp), h]
  · simp only [Fin.le_def, t]
    by_cases a : 256 ≤ e <;> by_cases b : k.val < e % 256 <;> simp [a, b, not_le.2, not_lt.1, show (e = e % 256) = (e < 256) from
      propext (by omega), show (e = e % 256 + 256) = (256 ≤ e) from propext (by omega), not_lt.2, not_le.1]
  · have : m.val ≠ e % 256 := fun u => n (Fin.ext u)
    rw [h, if_neg (show ¬ e = m by omega), if_neg (show ¬ e = m + 256 by omega), mul_zero]
theorem app_shift (A : Mat) (κ : Fin 4096) (i) : A.app (shiftOf κ) i =
    (if (i.modNat.val < κ % 512 % 256) != (256 ≤ κ.val % 512) then -A i.divNat 0 (i.modNat - .ofNat 256 (κ % 512))
      else A i.divNat 0 (i.modNat - .ofNat 256 (κ % 512))) +
    if (i.modNat.val < κ / 512 % 256) != (256 ≤ κ.val / 512) then -A i.divNat 1 (i.modNat - .ofNat 256 (κ / 512))
      else A i.divNat 1 (i.modNat - .ofNat 256 (κ / 512)) := by
  have rest (s : Fin 5) (h₀ : s ≠ 0) (h₁ : s ≠ 1) : ringMul (A i.divNat s) (shiftOf κ) s i.modNat = 0 :=
    sum_eq_zero fun m _ => by simp only [shiftOf, Negacyclic.divNat_pair, if_neg h₀, if_neg h₁, mul_zero]
  rw [Mat.app, Fin.sum_univ_five, rest 2 (by decide) (by decide), rest 3 (by decide) (by decide), rest 4 (by decide) (by decide),
    add_zero, add_zero, add_zero, mul_mono _ _ 0 _ (e := κ % 512) (by omega) fun m => ?_, mul_mono _ _ 1 _ (e := κ / 512) (by omega) fun m => ?_]
  all_goals simp only [shiftOf, Negacyclic.divNat_pair, Negacyclic.modNat_pair]; rfl
theorem tracks_shift (A : Mat) (W : Vec 6 Fq) (κ : Fin 4096) (i) :
    Tracks ((W + A.app (shiftOf κ)) i) ((phases A W).a κ i + (phases A W).b κ i) 3 := by
  have col (s : Fin 5) (e : ℕ) : Tracks (if (i.modNat.val < e % 256) != (256 ≤ e) then -A i.divNat s (i.modNat - .ofNat 256 e)
      else A i.divNat s (i.modNat - .ofNat 256 e)) (turn (phase fun p => A p.divNat s p.modNat) e i) 1 := by
    have := tracks_phase (fun p => A p.divNat s p.modNat) (finProdFinEquiv (i.divNat, i.modNat - .ofNat 256 e))
    simp only [Negacyclic.divNat_pair, Negacyclic.modNat_pair] at this
    rw [turn]
    split
    exacts [this.neg, this]
  have := ((tracks_phase W i).add (col 1 (κ / 512))).add (col 0 (κ % 512))
  simp only [Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn, Pi.add_apply]
  rw [app_shift, add_comm (ite _ _ _), ← add_assoc]
  exact this
theorem gap_of {x v} (h : Tracks x v 3) (f : ℤ) (hf : f = 0 ∨ f = if 0 ≤ 8 * ((((v + 2048).val % 4096 : ℕ) : ℤ) - 2048) then 1 else -1) :
    |gap ((((v + 2048).val / 4096 : ℕ) : ZMod 16) + f) x| ≤ if f = 0 then 262080 else 523969 := by
  obtain ⟨a, b, rfl, rfl, l⟩ := h
  have u : ((((b : ZMod (2 ^ 16)) + 2048).val : ℕ) : ℤ) = (b + 2048) % 65536 := by
    have := ZMod.val_intCast (n := 2 ^ 16) (b + 2048); push_cast at this; exact this
  generalize ((b : ZMod (2 ^ 16)) + 2048).val = y at u hf
  have c : (((((y / 4096 : ℕ) : ZMod 16) + f).val : ℕ) : ℤ) = (y / 4096 + f) % 16 := by
    have := ZMod.val_intCast (n := 16) (y / 4096 + f)
    rw [Int.cast_add, show (y : ℤ) / 4096 = (y / 4096 : ℕ) from rfl, Int.cast_natCast] at this; exact this
  obtain ⟨a', ha⟩ : ∃ a', a' = a - 8380417 * ((b + 2048) / 65536) := ⟨_, rfl⟩
  have l' : |65536 * a' - 8380417 * (y - 2048)| ≤ 3 * 4190208 := by rw [abs_le] at l ⊢; omega
  have lt : y < 65536 := by omega
  have bound : |a' - 523776 * ((y / 4096 + f) % 16) - 8380417 * ((y / 4096 + f) / 16)| ≤ if f = 0 then 262080 else 523969 := by
    clear ha u l c
    rw [abs_le] at l' ⊢
    split_ifs at hf ⊢ <;> omega
  rw [gap_eq (e := a' - 523776 * ((y / 4096 + f) % 16) - 8380417 * ((y / 4096 + f) / 16)) ?_ ?_ ?_]
  · exact bound
  · rw [← c, ha]; push_cast; rw [q_zero]; simp
  all_goals rw [abs_le] at bound; split_ifs at bound <;> omega
/-- The places where the candidate j leaves the interval of the phase. -/
def flips (A : Mat) (n : ℕ) (W : Vec 6 Fq) (j : Fin 8) (i : Fin (6 * 256)) : ℤ :=
  let off : Vec 6 ℤ := fun p => 8 * (((((phases A W).a (cells A n W).shift p + (phases A W).b (cells A n W).shift p + 2048).val % 4096 : ℕ) : ℤ) - 2048)
  flip (nearest off) off j i
theorem cells_gap (A n W j i) :
    |gap ((cells A n W).w1 j i) ((W + A.app (shiftOf (cells A n W).shift)) i)| ≤ if flips A n W j i = 0 then 262080 else 523969 := by
  have e : (cells A n W).w1 j i = ((((phases A W).a (cells A n W).shift i + (phases A W).b (cells A n W).shift i + 2048).val / 4096 : ℕ) :
      ZMod 16) + flips A n W j i := by
    simp only [cells, flips, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [e]
  refine gap_of (tracks_shift A W _ i) _ ?_
  unfold flips flip
  dsimp only
  split
  exacts [.inr rfl, .inl rfl]
theorem flips_zero (A n W i) : flips A n W 0 i = 0 := by
  have z (l off) : flip l off 0 i = 0 := by simp [flip]
  rw [flips]; exact z _ _
theorem flips_card (A n W j) : #{i | flips A n W j i ≠ 0} ≤ 3 := by
  have z (l off) : #{i | flip l off j i ≠ 0} ≤ 3 := by
    refine (card_le_card (t := univ.image fun e : Fin 3 => l[e.val]?.getD 0) fun i m => ?_).trans (card_image_le.trans (by simp))
    have := (mem_filter.1 m).2
    unfold flip at this
    split at this
    · next u => obtain ⟨e, -, u⟩ := u; exact mem_image.2 ⟨e, mem_univ _, by rw [u]; rfl⟩
    · exact absurd rfl this
  exact z _ _
end Rime.Correctness
