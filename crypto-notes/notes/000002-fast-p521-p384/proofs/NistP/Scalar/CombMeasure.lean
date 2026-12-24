import NistP.Scalar.ExactTotal

/-!
# How often a bit occurs in a form, and the size of the coefficients

Both numbers do not grow when groups are normalised, united or merged.
-/
namespace NistP.Sched

def total (μ : Group → ℕ) : Groups → ℕ
  | [] => 0
  | g :: l => μ g + total μ l

structure Measure (μ : Group → ℕ) : Prop where
  norm : ∀ (d : ℤ) s m t, t ≤ s → μ ⟨d, s - t, m <<< t⟩ ≤ μ ⟨2 ^ t * d, s, m⟩
  unite : ∀ c s a b, a &&& b = 0 → μ ⟨c, s, a + b⟩ ≤ μ ⟨c, s, a⟩ + μ ⟨c, s, b⟩
  merge : ∀ c d s a b, μ ⟨c + d, s, b &&& a⟩ + (μ ⟨c, s, a - (b &&& a)⟩ + μ ⟨d, s, b - (b &&& a)⟩) ≤
    μ ⟨c, s, a⟩ + μ ⟨d, s, b⟩

theorem Group.norm_shape {α : Type} (g : Group) (k : Group → α) :
    ∃ t d, t ≤ g.s ∧ g.c = 2 ^ t * d ∧ g.norm k = k ⟨d, g.s - t, g.m <<< t⟩ := by
  obtain ⟨c, s, m⟩ := g
  obtain ⟨t, e, h⟩ := val2_spec c.natAbs fun t => forceNat (min s t) fun t =>
    forceInt (c / ((1 <<< t : Nat) : Int)) fun c => forceNat (s - t) fun s =>
    forceNat (m <<< t) fun m => k ⟨c, s, m⟩
  have h1 : 2 ^ min s t ∣ c.natAbs := (pow_dvd_pow 2 (min_le_right s t)).trans h
  obtain ⟨d, hd⟩ : ((2 ^ min s t : Nat) : Int) ∣ c := Int.natCast_dvd.2 h1
  refine ⟨min s t, d, min_le_left s t, by simpa using hd, ?_⟩
  rw [Group.norm, e]
  simp only [forceNat_eq, forceInt_eq, Nat.one_shiftLeft]
  rw [Int.ediv_eq_of_eq_mul_right (by positivity) hd]

variable {μ : Group → ℕ}

theorem total_overlap {s m : ℕ} {l l' : Groups} {h : Group} (e : l.overlap s m = some (h, l')) :
    h.s = s ∧ total μ l = μ h + total μ l' := by
  induction l generalizing l' with
  | nil => cases e
  | cons g l ih =>
    simp only [Groups.overlap, cond_eq_ite] at e
    split at e
    · rename_i hc
      cases e
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      exact ⟨hc.1, rfl⟩
    · obtain ⟨⟨h', l''⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
      cases e2
      obtain ⟨h1, h2⟩ := ih e1
      exact ⟨h1, by simp only [total, h2]; omega⟩

theorem Measure.total_unite (hμ : Measure μ) (g : Group) (l : Groups) :
    total μ (l.unite g) ≤ μ g + total μ l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [Groups.unite, cond_eq_ite, forceNat_eq]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
      have := hμ.unite g.c g.s h.m g.m hc.2.2
      rw [show (⟨g.c, g.s, h.m⟩ : Group) = h by rw [← hc.1, ← hc.2.1]] at this
      change _ ≤ _ + μ g at this
      simp only [total]; omega
    · simp only [total]; omega

theorem Measure.total_ins (hμ : Measure μ) (f : ℕ) (g : Group) (l : Groups) :
    total μ (Groups.ins f g l) ≤ μ g + total μ l := by
  induction f generalizing g l with
  | zero => rfl
  | succ f ih =>
    simp only [Groups.ins, forceInt_eq, forceNat_eq, cond_eq_ite]
    split
    · omega
    generalize hk : (fun g : Group => match l.overlap g.s g.m with
      | none => l.unite g
      | some (h, l) => Groups.ins f ⟨g.c + h.c, g.s, h.m &&& g.m⟩
          (Groups.ins f ⟨g.c, g.s, g.m - (h.m &&& g.m)⟩
            (Groups.ins f ⟨h.c, g.s, h.m - (h.m &&& g.m)⟩ l))) = k
    obtain ⟨t, d, h1, h2, e⟩ := g.norm_shape k
    have h3 := hμ.norm d g.s g.m t h1
    rw [← h2] at h3
    rw [e, ← hk]
    refine le_trans ?_ (Nat.add_le_add_right h3 _)
    generalize (⟨d, g.s - t, g.m <<< t⟩ : Group) = g'
    dsimp only
    split
    · exact hμ.total_unite _ _
    · rename_i h' l' e'
      obtain ⟨h4, h5⟩ := total_overlap (μ := μ) e'
      have := hμ.merge g'.c h'.c g'.s g'.m h'.m
      rw [show (⟨h'.c, g'.s, h'.m⟩ : Group) = h' by rw [← h4]] at this
      refine le_trans (ih _ _) (le_trans (Nat.add_le_add_left (le_trans (ih _ _)
        (Nat.add_le_add_left (ih _ _) _)) _) ?_)
      rw [h5]
      change _ ≤ μ ⟨g'.c, g'.s, g'.m⟩ + _
      omega

theorem Measure.total_addMul (hμ : Measure μ) {a : ℤ} {w : ℕ}
    (ha : ∀ g : Group, μ ⟨a * g.c, g.s, g.m⟩ ≤ w * μ g) (l acc : Groups) :
    total μ (l.addMul a acc) ≤ w * total μ l + total μ acc := by
  induction l generalizing acc with
  | nil => simp [Groups.addMul, total]
  | cons g l ih =>
    have h1 := ih (Groups.ins 16 ⟨a * g.c, g.s, g.m⟩ acc)
    have h2 := hμ.total_ins 16 ⟨a * g.c, g.s, g.m⟩ acc
    have h3 := ha g
    simp only [Groups.addMul, total, mul_add]
    omega

/-! ## The size -/

def Group.size (g : Group) : ℕ := g.c.natAbs * g.m

theorem span_eq_total (l : Groups) : Groups.span l = total Group.size l := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [Groups.span, total, ih]; rfl

theorem measure_size : Measure Group.size where
  norm d s m t _ := by simp [Group.size, Int.natAbs_mul, Int.natAbs_pow, Nat.shiftLeft_eq]; ring_nf; rfl
  unite c s a b _ := by simp [Group.size, mul_add]
  merge c d s a b := by
    simp only [Group.size]
    have h1 : b &&& a ≤ a := Nat.and_le_right
    have h2 : b &&& a ≤ b := Nat.and_le_left
    generalize b &&& a = i at *
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
    have := Nat.mul_le_mul_right i (Int.natAbs_add_le c d)
    simp only [Nat.add_sub_cancel_left, mul_add, add_mul] at *
    omega

theorem size_mul (a : ℤ) (g : Group) : Group.size ⟨a * g.c, g.s, g.m⟩ ≤ a.natAbs * g.size := by
  simp [Group.size, Int.natAbs_mul, mul_assoc]

/-! ## The multiplicity of a bit -/

theorem dyadic_iff {u : ℕ} (hu : 0 < u) (g : Group) :
    g.dyadic u = true ↔ ∃ t, g.c.natAbs = u * 2 ^ t := by
  simp only [Group.dyadic, Bool.and_eq_true, Nat.beq_eq, isPow2_iff]
  constructor
  · rintro ⟨h, t, ht⟩
    exact ⟨t, by rw [← ht]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
  · rintro ⟨t, ht⟩
    rw [ht]
    exact ⟨Nat.mul_mod_right _ _, t, Nat.mul_div_cancel_left _ hu⟩

/-- `0` if the group does not read bit `v`, `1` if it does with a coefficient `± u 2 ^ t`, else `2`. -/
def Group.mult (u v : ℕ) (g : Group) : ℕ :=
  if (g.m <<< g.s).testBit v then if g.dyadic u then 1 else 2 else 0

theorem measure_mult {u : ℕ} (hu : u % 2 = 1) (v : ℕ) : Measure (Group.mult u v) where
  norm d s m t ht := by
    have : Group.dyadic u ⟨2 ^ t * d, s, m⟩ = true → Group.dyadic u ⟨d, s - t, m <<< t⟩ = true := by
      simp only [dyadic_iff (show 0 < u by omega), Int.natAbs_mul, Int.natAbs_pow]
      rintro ⟨e, he⟩
      change 2 ^ t * d.natAbs = _ at he
      have h2 : (2 ^ t).Coprime u := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 hu))
      obtain ⟨r, hr⟩ := h2.dvd_of_dvd_mul_left ⟨_, he.symm⟩
      obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨2 ^ t, by rw [hr, mul_comm]⟩
      exact ⟨j, Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ t by positivity) (by rw [he, hr]; ring)⟩
    simp only [Group.mult, ← Nat.shiftLeft_add, Nat.add_sub_cancel' ht]
    split_ifs <;> simp_all
  unite c s a b h := by
    simp only [Group.mult, ← or_eq_add_of_and_eq_zero h, Nat.testBit_shiftLeft, Nat.testBit_or,
      Group.dyadic]
    cases decide (v ≥ s) <;> cases a.testBit (v - s) <;> cases b.testBit (v - s) <;> simp
  merge c d s a b := by
    have e1 : a - (b &&& a) = a ^^^ (b &&& a) := (xor_and_eq_sub a b).symm
    have e2 : b - (b &&& a) = b ^^^ (a &&& b) := by rw [Nat.and_comm b, xor_and_eq_sub]
    simp only [Group.mult, e1, e2, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      Group.dyadic]
    cases decide (v ≥ s) <;> cases a.testBit (v - s) <;> cases b.testBit (v - s) <;> simp
    split_ifs <;> omega

theorem mult_mul {u : ℕ} (hu : 0 < u) (v : ℕ) {a : ℤ} (ha : isPow2 a.natAbs = true) (g : Group) :
    Group.mult u v ⟨a * g.c, g.s, g.m⟩ ≤ 1 * g.mult u v := by
  obtain ⟨e, he⟩ := isPow2_iff.1 ha
  have : g.dyadic u = true → Group.dyadic u ⟨a * g.c, g.s, g.m⟩ = true := by
    simp only [dyadic_iff hu, Int.natAbs_mul, he]
    rintro ⟨t, ht⟩
    exact ⟨e + t, by rw [ht]; ring⟩
  simp only [Group.mult]
  split_ifs <;> simp_all

theorem bits_of_mult {u v : ℕ} {l : Groups} (h : total (Group.mult u v) l = 0) :
    (Groups.bits l).testBit v = false ∧ ∀ g ∈ l, (g.m <<< g.s).testBit v = false := by
  induction l with
  | nil => simp [Groups.bits]
  | cons g l ih =>
    simp only [total, Nat.add_eq_zero_iff, Group.mult] at h
    have : (g.m <<< g.s).testBit v = false := by
      by_contra hb
      rw [if_pos (by simpa using hb)] at h
      split_ifs at h <;> simp at h
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨by rw [Groups.bits, Nat.testBit_or, this, h1]; rfl, List.forall_mem_cons.2 ⟨this, h2⟩⟩

theorem special_of_mult {u v : ℕ} {l : Groups} (h : total (Group.mult u v) l ≤ 1) :
    (Groups.special u l).testBit v = false := by
  induction l with
  | nil => simp [Groups.special]
  | cons g l ih =>
    rw [total] at h
    rw [Groups.special, Nat.testBit_or, ih (by omega), Bool.or_false]
    by_cases hb : (g.m <<< g.s).testBit v = true
    · rw [Group.mult, if_pos hb] at h
      split_ifs at h with hd
      · rw [hd, cond_true, Nat.testBit_and, (bits_of_mult (u := u) (by omega)).1, Bool.and_false]
      · omega
    · cases g.dyadic u <;> simp [Nat.testBit_and, -Nat.testBit_shiftLeft, hb]

end NistP.Sched
