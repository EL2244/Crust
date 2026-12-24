import NistP.Inversion.Count
import NistP.Inversion.Matrix
import NistP.Inversion.SizeCheck

/-!
# Soundness of the checker for tables of sizes
-/
namespace NistP.Inversion
namespace Cert
variable {C : Cert}

theorem narrow_sound (hN : C.Numbers) {p : Phase} {u d : Nat} (h : C.narrow p u d = true) (y : Int)
    {x z : ℝ} (hP : (C.polyAt p y).Mem x z) : d * |if 0 ≤ y then z else x| < u := by
  simp only [narrow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hT : (0 : ℝ) < C.T := by exact_mod_cast hN.T
  have hE : (0 : ℝ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at h1
  have box : ∀ (S m : Nat) (a : ℝ), S * d < u * C.T → C.T * a ≤ S * ((C.down : ℝ) / C.E) ^ m → d * a < u := by
    intro S m a hS ha
    have a1 : (S : ℝ) * d < u * C.T := by exact_mod_cast hS
    have a2 : ((C.down : ℝ) / C.E) ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hE).2 (by exact_mod_cast hN.downE))
    have a3 : C.T * a ≤ S := ha.trans (mul_le_of_le_one_right (by positivity) a2)
    have a4 := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) d)
    exact lt_of_mul_lt_mul_right (a := (C.T : ℝ)) (by linarith) hT.le
  unfold polyAt at hP
  by_cases y1 : (C.D : Int) < y
  · rw [if_pos y1, box_mem hN] at hP
    rw [if_pos (by omega)]; exact box _ _ _ h1 hP.2
  by_cases y2 : y < -(C.D : Int)
  · rw [if_neg y1, if_pos y2, box_mem hN] at hP
    rw [if_neg (by omega)]; exact box _ _ _ h2 hP.1
  rw [if_neg y1, if_neg y2] at hP
  have := Poly.implies_sound (h3 _ (by omega)) hP
  have hd : (0 : ℝ) ≤ d := by positivity
  by_cases y0 : 0 ≤ y
  · rw [if_pos (by omega)] at this
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub hu] at this
    rw [if_pos y0]; push_cast at this; linarith
  · rw [if_neg (by omega)] at this
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub hu] at this
    rw [if_neg y0]; push_cast at this; linarith

/-- STATUS: the sets of a certificate hold for every point of the plane that is carried through the matrices of a
run: if `(a, b)` lies in the set of the start, then `(L / 2)^n T (a, b)` lies in the set of phase `n` and the
current counter, for the matrix `T` of `n` steps. -/
theorem invariant_mat (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) {a b : ℝ}
    (h0 : (C.polyAt (C.phase 0) s.y).Mem a b) (n : Nat) :
    (C.polyAt (C.phase n) (run r s n).y).Mem
      (((C.A : ℝ) / C.B / 2) ^ n * ((mat r s n).u * a + (mat r s n).v * b))
      (((C.A : ℝ) / C.B / 2) ^ n * ((mat r s n).q * a + (mat r s n).r * b)) := by
  have hN := checkNumbers_sound hC.numbers
  induction n with
  | zero => simpa [Mat.one] using h0
  | succ n ih =>
    have hp := hC.phases (n % C.phases.length) (Nat.mod_lt _ hN.len)
    simp only [checkPhase, phase_mod, phase_mod_succ, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hp
    obtain ⟨m1, m2, m3⟩ := maps_of_check hN hp.1 hp.2 _ ih
    rw [← hr n] at m1 m2 m3
    rw [run_succ, mat_succ]
    rcases step_cases (r n) (run r s n) (run_odd r s hf n) with
      ⟨c, e1, -⟩ | ⟨c, hy, e1, -⟩ | ⟨c, hy, e1, -⟩ <;>
    rcases stepMat_cases (r n) (run r s n) with ⟨c', e⟩ | ⟨c', hy', e⟩ | ⟨c', hy', e⟩ <;>
    first
      | omega
      | (rw [e1, e]; simp only [Mat.mul]; push_cast
         first
           | (convert m2 hy using 1 <;> ring1)
           | (convert m3 hy using 1 <;> ring1)
           | (convert m1 using 1 <;> ring1))

theorem short_lt (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) {t : ℝ}
    (ht : 0 ≤ t) (h0 : (C.polyAt (C.phase 0) s.y).Mem (t * s.f) (t * s.g)) {n u d : Nat} {q : Int}
    (hx : C.narrow (C.phase n) u d = true) (hu : (u : ℝ) ≤ d * (((C.A : ℝ) / C.B) ^ n * t * q)) :
    |(run r s n).short| < q := by
  have h := narrow_sound (checkNumbers_sound hC.numbers) hx _ (invariant hC hr s hf t h0 n)
  by_contra hcon
  have h1 : (q : ℝ) ≤ |((run r s n).short : ℝ)| := by exact_mod_cast not_lt.1 hcon
  have hs : (0 : ℝ) ≤ ((C.A : ℝ) / C.B) ^ n * t := by positivity
  have e : |if 0 ≤ (run r s n).y then ((C.A : ℝ) / C.B) ^ n * t * (run r s n).g
      else ((C.A : ℝ) / C.B) ^ n * t * (run r s n).f| =
      ((C.A : ℝ) / C.B) ^ n * t * |((run r s n).short : ℝ)| := by
    unfold State.short
    split_ifs <;> rw [abs_mul, abs_of_nonneg hs]
  rw [e] at h
  have : (d : ℝ) * (((C.A : ℝ) / C.B) ^ n * t * q) ≤
      d * (((C.A : ℝ) / C.B) ^ n * t * |((run r s n).short : ℝ)|) := by gcongr
  linarith

theorem column_lt (hC : C.Valid) {r : Rule} (hr : C.Describes r) (hA : 0 < C.A) {d e : Nat}
    (hc : C.checkColumn d e = true) {f g : Int} (hf : f % 2 = 1) {n q : Nat}
    (hx : C.narrow (C.phase n) (q * C.A ^ n * d) (C.B ^ n * 2 ^ n * e) = true) :
    (if 0 ≤ (run r (start f g) n).y then (mat r (start f g) n).r else (mat r (start f g) n).v).natAbs < q := by
  have hN := checkNumbers_sound hC.numbers
  simp only [checkColumn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hd, he⟩, hc⟩ := hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hA' : (0 : ℝ) < C.A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < C.B := by exact_mod_cast hN.B
  have h0 : (C.polyAt (C.phase 0) (start f g).y).Mem 0 ((d : ℝ) / e) := fun s hs => by
    have : ((s.b.natAbs : ℕ) : ℝ) * d ≤ s.c * e := by exact_mod_cast hc s hs
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at this
    unfold Slab.Mem
    rw [mul_zero, zero_add, abs_mul, abs_of_pos (a := (d : ℝ) / e) (by positivity), ← mul_div_assoc,
      div_le_iff₀ he']
    exact this
  have h := narrow_sound hN hx _ (invariant_mat hC hr (start f g) hf h0 n)
  generalize mat r (start f g) n = T at *
  generalize (run r (start f g) n).y = y at *
  have e1 : ∀ a : Int, ((C.B ^ n * 2 ^ n * e : ℕ) : ℝ) * |((C.A : ℝ) / C.B / 2) ^ n * (a * ((d : ℝ) / e))| =
      (a.natAbs : ℕ) * (C.A ^ n * d) := fun a => by
    rw [← Int.cast_natCast (R := ℝ) a.natAbs, Int.natCast_natAbs, Int.cast_abs, abs_mul, abs_mul,
      abs_of_pos (a := (d : ℝ) / e) (by positivity), abs_of_pos (by positivity), div_pow, div_pow]
    push_cast; field_simp
  have key : ∀ a : Int, ((a.natAbs : ℕ) : ℝ) * (C.A ^ n * d) < ((q * C.A ^ n * d : ℕ) : ℝ) → a.natAbs < q := by
    intro a ha
    push_cast at ha
    have : ((a.natAbs : ℕ) : ℝ) < q :=
      lt_of_mul_lt_mul_right (a := (C.A : ℝ) ^ n * d) (by push_cast; linarith) (by positivity)
    exact_mod_cast this
  simp only [mul_zero, zero_add] at h
  split_ifs at h ⊢ <;> exact key _ (e1 _ ▸ h)

/-- STATUS: soundness of the checker for tables of sizes. -/
theorem sizes_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {S : Sizes} {d e : Nat} (h : C.sizes S d e = true) :
    S.Holds r := by
  simp only [sizes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hb, hA⟩, hc⟩, rows⟩, last⟩ := h
  intro f g hf h0 hg hM
  have hi : Input S.bits f g := .of_le hf h0 hg hM
  have hB : (0 : ℝ) < C.B := by exact_mod_cast (checkNumbers_sound hC.numbers).B
  refine ⟨fun i hlt => ?_, fun hc => by
    have := unit_of_lt_three (s := start f g) hf hc (or_zero (Cert.input_final hC hr hs last hi)); omega⟩
  have row := rows i hlt
  simp only [sizesRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨r1, r2⟩, r3⟩ := row
  refine ⟨?_, ?_, column_lt hC hr hA hc hf r3⟩
  · have key : ∀ {a : Int} {k : Nat}, |a| < (2 ^ k : ℕ) → a.natAbs < 2 ^ k := fun h => by
      rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    rcases r1 with r1 | ⟨r1, r1'⟩
    · left
      have := run_abs_le r (start f g) hf (B := f) (by simp only [start]; rw [abs_le]; omega)
        (by simp only [start]; rw [abs_le]; omega) (S.N * (i + 1))
      have h2 : (2 : Int) ∣ 2 ^ S.bits := dvd_pow_self 2 hb.ne'
      have h3 : (2 : Int) ^ S.bits ≤ 2 ^ S.long.getD i 0 := pow_le_pow_right₀ (by norm_num) r1
      apply key; push_cast
      unfold State.long
      split_ifs <;> omega
    · have a := or_zero (Cert.input_final hC hr hs r1 hi)
      have b := g_lt_of_lt_one (s := start f g) hf (Cert.input_final hC hr hs r1' hi)
      unfold State.long
      split_ifs
      · exact a.imp_left key
      · exact .inl (key b)
  · have hM' : (f : ℝ) ≤ 2 ^ S.bits := by exact_mod_cast hM
    have := short_lt hC hr (start f g) hf (t := ((2 : ℝ) ^ S.bits)⁻¹) (by positivity)
      (start_mem hs (by decide) (by positivity) hi.f_nonneg
        (mul_le_of_le_one_right (by positivity) (by rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hM'))
        (by have := hi.g_nonneg; omega) hi.g_le) (q := 2 ^ S.short.getD i 0) r2
      (by apply le_of_eq; push_cast; rw [div_pow]; field_simp)
    rw [← Int.natCast_natAbs] at this; exact_mod_cast this

/-- STATUS: a bound on the short number for all sizes: if the checker accepts, then for inputs of `b` bits the
short number is below `2^k` after `n` steps with `Y b + W ≤ X n + Y k`. -/
theorem narrowLinear_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {X Y W u d : Nat} (hl : C.narrowLinear X Y W u d = true)
    {b n k : Nat} (h : Y * b + W ≤ X * n + Y * k) {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).short| < 2 ^ k := by
  have hN := checkNumbers_sound hC.numbers
  simp only [narrowLinear, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨⟨hAB, hX⟩, l1⟩, l2⟩, hx⟩ := hl
  rcases lt_or_ge b k with hk | hk
  · have := run_abs_le r (start f g) hi.odd (B := 2 ^ (b + 1) - 1)
      (by have := hi.f_le; have := hi.f_nonneg; have := hi.odd
          simp only [start]; rw [abs_le, pow_succ]; omega)
      (by have := hi.f_le; have := hi.g_nonneg; have := hi.g_le; have := hi.odd
          simp only [start]; rw [abs_le, pow_succ]; omega) n
    have h3 : (2 : Int) ^ (b + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    unfold State.short
    split_ifs <;> omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hx' := hx _ (Nat.mod_lt n hN.len)
    rw [phase_mod] at hx'
    have s := scale_of_linear (Z := 0) (b := c) (n := n) hN.B hAB hX l1 (by simpa using l2)
      (by rw [Nat.mul_add] at h; omega)
    have hM' : (f : ℝ) ≤ 2 ^ (k + c) := by exact_mod_cast hi.f_le
    refine short_lt hC hr (start f g) hi.odd (t := ((2 : ℝ) ^ (k + c))⁻¹) (by positivity)
      (start_mem hs (by decide) (by positivity) hi.f_nonneg
        (mul_le_of_le_one_right (by positivity) (by rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hM'))
        (by have := hi.g_nonneg; omega) hi.g_le) hx' ?_
    rw [show (d : ℝ) * (((C.A : ℝ) / C.B) ^ n * ((2 : ℝ) ^ (k + c))⁻¹ * ((2 ^ k : ℤ) : ℝ)) =
      d * ((C.A : ℝ) / C.B) ^ n / 2 ^ c by push_cast; field_simp; ring, le_div_iff₀ (by positivity)]
    exact s

end Cert
end NistP.Inversion
