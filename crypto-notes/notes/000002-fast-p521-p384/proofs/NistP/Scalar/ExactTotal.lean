import NistP.Scalar.ExactSound

/-!
# When the exact test gives an answer for one relation
-/
namespace NistP.Sched

/-- The difference between the greatest and the least value that the groups can have, at most. -/
def Groups.span : Groups → ℕ
  | [] => 0
  | g :: l => g.c.natAbs * g.m + Groups.span l

theorem lowest_bit {m : ℕ} (h : m ≠ 0) : ∃ t, m ^^^ (m &&& (m - 1)) = 2 ^ t ∧ m.testBit t = true ∧
    ∀ v, (m &&& (m - 1)).testBit v = true → m.testBit v = true ∧ v ≠ t := by
  obtain ⟨t, c, rfl, hc⟩ := exists_pow_mul_odd h
  obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
  have hp : 0 < 2 ^ t := by positivity
  have e1 : (2 ^ t * (2 * k + 1) - 1) >>> t = 2 * k := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_add, mul_comm]; omega
    · rw [mul_comm (2 * k + 1)]; have : 0 < 2 ^ t * (2 * k + 1) := by positivity
      omega
  have e0 : 2 * k &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
  have e2 : 2 * k &&& (2 * k + 1) = 2 * k := by
    rw [← or_eq_add_of_and_eq_zero e0, Nat.and_or_distrib_left, e0]; simp
  have e3 : 2 ^ t * (2 * k) &&& 2 ^ t = 0 := by
    have := pow_mul_and t (2 * k) 1
    rwa [mul_one, e0] at this
  have e4 : 2 ^ t * (2 * k + 1) = 2 ^ t * (2 * k) ^^^ 2 ^ t := by
    rw [xor_eq_add_of_and_eq_zero e3]; ring
  have hb : (2 ^ t * (2 * k)).testBit t = false := by
    have := and_eq_zero_iff.1 e3 t
    simpa using this
  rw [Nat.and_comm, and_pow_mul, e1, e2, e4]
  refine ⟨t, by rw [Nat.xor_comm, ← Nat.xor_assoc]; simp, by simp [hb], fun v hv => ?_⟩
  have : v ≠ t := by rintro rfl; simp [hb] at hv
  simp [hv, this, this.symm]

theorem subsets_isSome {f m : ℕ} {s : Finset ℕ} (hs : ∀ v, m.testBit v = true → v ∈ s)
    (hf : s.card ≤ f) : ∃ l, subsets f m = some l ∧ l.length ≤ 2 ^ s.card := by
  induction f generalizing m s with
  | zero =>
    have : m = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
      have := Finset.card_pos.2 ⟨i, hs i hi⟩
      omega
    exact ⟨[0], by simp [subsets, this], Nat.one_le_two_pow⟩
  | succ f ih =>
    simp only [subsets, cond_eq_ite, Nat.beq_eq, forceNat_eq]
    split
    · exact ⟨[0], rfl, Nat.one_le_two_pow⟩
    obtain ⟨t, h1, h2, h3⟩ := lowest_bit ‹_›
    have ht := hs t h2
    have hc := Finset.card_erase_add_one ht
    obtain ⟨l, e, hl⟩ := ih (m := m &&& (m - 1)) (s := s.erase t)
      (fun v hv => Finset.mem_erase.2 ⟨(h3 v hv).2, hs v (h3 v hv).1⟩) (by omega)
    rw [if_pos (isPow2_iff.2 ⟨t, h1⟩), e]
    exact ⟨_, rfl, by simp [← hc, pow_succ]; omega⟩

theorem layers_span {α : Type} (u sp : ℕ) (l : Groups) (k : List Layer → ℕ → ℕ → ℕ → α) :
    ∃ ls T C neg, l.layers u sp k = k ls T C neg ∧ u * T ≤ Groups.span l := by
  induction l generalizing k with
  | nil => exact ⟨_, _, _, _, rfl, by simp⟩
  | cons g l ih =>
    rw [Groups.layers]
    obtain ⟨ls, T, C, neg, e, h⟩ := ih _
    rw [e]
    simp only [forceNat_eq, test_eq, Groups.span]
    have h1 : g.m ^^^ (g.m &&& sp >>> g.s) ≤ g.m := by
      rw [Nat.and_comm, xor_and_eq_sub]; omega
    have h2 : u * (g.c.natAbs / u * (g.m ^^^ (g.m &&& sp >>> g.s)) + T) ≤ g.c.natAbs * g.m + Groups.span l := by
      rw [mul_add, ← mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_div_le _ _) h1) h
    split
    · exact ⟨_, _, _, _, rfl, by omega⟩
    · split <;> exact ⟨_, _, _, _, rfl, h2⟩

theorem length_le_of_gaps {n : ℕ} (hn : 0 < n) {l : List ℕ} (hp : l.Pairwise fun a b => b + n ≤ a)
    {T : ℕ} (hT : ∀ a ∈ l, a ≤ T) : l.length ≤ T / n + 1 := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    have ha := hT a List.mem_cons_self
    rcases l with _ | ⟨b, l⟩
    · simp
    have hb := h1 b List.mem_cons_self
    have := ih h2 (T := T - n) fun c hc => by have := h1 c hc; omega
    rw [Nat.div_eq_sub_div hn (by omega), List.length_cons]
    omega

theorem liveFrom_gaps {α : Type} {n u : ℕ} (hn : 0 < n) (hu : 0 < u) (hc : u.Coprime n) (T C σ : ℕ)
    (k : List (ℕ × ℕ) → α) (cnt v : ℕ) (acc : List (ℕ × ℕ)) :
    ∃ l : List (ℕ × ℕ), liveFrom n u T C σ k cnt v acc = k (l ++ acc) ∧
      (l.map (·.2)).Pairwise (fun a b => b + n ≤ a) ∧ ∀ p ∈ l, p.2 ≤ T ∧ ∃ i, u * p.2 = v + i * n := by
  induction cnt generalizing v acc with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ cnt ih =>
    have e2 : Nat.mod v u = v % u := rfl
    have e3 : Nat.div v u = v / u := rfl
    simp only [liveFrom, fits_eq, forceNat_eq, test_eq, Nat.add_eq, e2, e3, Nat.beq_eq]
    have skip : ∃ l : List (ℕ × ℕ), liveFrom n u T C σ k cnt (v + n) acc = k (l ++ acc) ∧
        (l.map (·.2)).Pairwise (fun a b => b + n ≤ a) ∧
        ∀ p ∈ l, p.2 ≤ T ∧ ∃ i, u * p.2 = v + i * n := by
      obtain ⟨l, e, h1, h2⟩ := ih (v + n) acc
      refine ⟨l, e, h1, fun p hp => ⟨(h2 p hp).1, ?_⟩⟩
      obtain ⟨i, hi⟩ := (h2 p hp).2
      exact ⟨i + 1, by rw [hi]; ring⟩
    split_ifs with h1 h2
    · obtain ⟨l, e, h3, h4⟩ := ih (v + n) ((σ, v / u) :: acc)
      have hv : u * (v / u) = v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
      refine ⟨l ++ [(σ, v / u)], by simpa using e, ?_, List.forall_mem_append.2 ⟨fun p hp => ?_, ?_⟩⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨h3, by simp, fun a ha b hb => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        obtain rfl : b = v / u := by simpa using hb
        obtain ⟨i, hi⟩ := (h4 p hp).2
        have hlt : v / u < p.2 := Nat.lt_of_mul_lt_mul_left (a := u) (by omega)
        have hd : n ∣ u * (p.2 - v / u) := ⟨i + 1, by rw [Nat.mul_sub, hi, hv]; ring_nf; omega⟩
        have := Nat.le_of_dvd (by omega) (hc.symm.dvd_of_dvd_mul_left hd)
        omega
      · obtain ⟨i, hi⟩ := (h4 p hp).2
        exact ⟨(h4 p hp).1, i + 1, by rw [hi]; ring⟩
      · simp only [fitsPurse, Bool.and_eq_true, Nat.ble_eq] at h2
        simpa using ⟨h2.1, 0, by simpa using hv⟩
    · exact skip
    · exact skip

theorem liveAll_length {α : Type} {n u : ℕ} (hn : 0 < n) (hu : 0 < u) (hc : u.Coprime n)
    (T C neg : ℕ) (f : Form) (k : List (ℕ × ℕ) → α) (σs : List ℕ) (acc : List (ℕ × ℕ)) :
    ∃ l, liveAll n u T C neg f k σs acc = k l ∧ l.length ≤ σs.length * (T / n + 1) + acc.length := by
  induction σs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons σ σs ih =>
    simp only [liveAll, forceNat_eq]
    obtain ⟨l₁, e₁, h1, h2⟩ := liveFrom_gaps hn hu hc T C σ (liveAll n u T C neg f k σs) _ _ acc
    obtain ⟨l₂, e₂, h3⟩ := ih (l₁ ++ acc)
    have := length_le_of_gaps hn h1 (T := T) (List.forall_mem_map.2 fun p hp => (h2 p hp).1)
    refine ⟨l₂, e₁.trans e₂, ?_⟩
    simp only [List.length_append, List.length_map, List.length_cons, add_mul] at *
    omega

/-- STATUS: The exact test gives a list for a form if its special bits lie in a set of `b` bits, `u` is
prime to `n`, and with `S` the sum of the sizes of the coefficients, `2 ^ b (S / n + 1) ≤ 4096` and
`2 ^ b (S / (u n) + 1) ≤ 64`. -/
theorem Form.solve_isSome {R : Range} {n u cap : ℕ} {f : Form} (hn : 0 < n) (hu : 0 < u)
    (hc : u.Coprime n) {s : Finset ℕ} (hs : ∀ v, (f.groups.special u).testBit v = true → v ∈ s)
    (h₁ : 2 ^ s.card * (Groups.span f.groups / n + 1) ≤ 4096)
    (h₂ : 2 ^ s.card * (Groups.span f.groups / (u * n) + 1) ≤ 64) : ∃ l, f.solve R n u cap = some l := by
  have h6 : s.card ≤ 6 := by
    have : 2 ^ s.card ≤ 2 ^ 6 := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) h₂
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  obtain ⟨σs, e, hl⟩ := subsets_isSome hs h6
  simp only [Form.solve, Form.force_eq, forceNat_eq, e]
  obtain ⟨ls, T, C, neg, e₁, hT⟩ := layers_span u (f.groups.special u) f.groups _
  rw [e₁, test_eq, if_pos]
  swap
  · rw [Nat.ble_eq]
    exact le_trans (Nat.mul_le_mul hl (Nat.succ_le_succ (Nat.div_le_div_right hT))) h₁
  obtain ⟨live, e₂, h⟩ := liveAll_length hn hu hc T C neg f _ σs []
  rw [e₂]
  split
  · exact ⟨_, rfl⟩
  rw [test_eq, if_pos]
  · exact ⟨_, rfl⟩
  have : T / n ≤ Groups.span f.groups / (u * n) := by
    rw [← Nat.mul_div_mul_left T n hu]; exact Nat.div_le_div_right hT
  rw [Nat.ble_eq]
  exact le_trans h (le_trans (Nat.mul_le_mul hl (Nat.succ_le_succ this)) h₂)

end NistP.Sched
