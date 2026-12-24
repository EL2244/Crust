import Graupel.PairedLock.Statement

namespace Graupel.PairedLock

lemma digitMult_of_dvd {p : ℕ} (hp : p.Prime) (j : ℕ) (L : Lane) (x : ℤ) :
    digitMult p j L ((p : ℤ) ^ j * x) =
      ((L.rows * (L.sign * x + L.offset) - L.shares * L.offset + L.shift : ℤ) : ℚ) / p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold digitMult
  push_cast
  field_simp
  ring

lemma verdictMult_eq {p : ℕ} (L : Lane) (x : ℤ) :
    verdictMult p L x = ((L.rows * (L.sign * x + L.offset) - L.shares * L.offset + L.shift : ℤ) : ℚ) / p := by
  unfold verdictMult
  push_cast
  ring

/-- In a pair that bears its faults, a tested value prime to p leaves a usable lane with a unit
numerator. -/
lemma pair_unit {p : ℕ} (hp : p.Prime) {P : Bool → Lane} (h : Bears p P) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) :
    ∃ s, (P s).usable ∧ ¬ (p : ℤ) ∣
      (P s).rows * ((P s).sign * x + (P s).offset) - (P s).shares * (P s).offset + (P s).shift := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases h with ⟨s, hu, hg, hr, hs, ht⟩ | ⟨h0, h1, g0, g1, ho, hr, hs, ht, hc⟩
  · refine ⟨s, hu, ?_⟩
    rw [hr, hs, ht]
    rcases hg with hg | hg <;> rw [hg] <;> simpa using hx
  · by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := hcon false h0
    obtain ⟨v, hv⟩ := hcon true h1
    rw [← hr, ← hs, ← ht, g1] at hv
    rw [g0] at hu
    rcases hc with ⟨hz, hne⟩ | ⟨he, hne⟩
    · rw [hz] at hu hv
      have d2 : (p : ℤ) ∣ ((P false).rows - (P false).shares) * ((P false).offset + (P true).offset) :=
        ⟨u + v, by linear_combination hu + hv⟩
      obtain ⟨w, hw⟩ := (hpi.dvd_or_dvd d2).resolve_right ho
      have d4 : (p : ℤ) ∣ (P false).rows * x :=
        ⟨u - w * (P false).offset, by linear_combination hu - (P false).offset * hw⟩
      obtain ⟨y, hy⟩ := (hpi.dvd_or_dvd d4).resolve_right hx
      exact hne ⟨⟨y, hy⟩, ⟨y - w, by linear_combination hy - hw⟩⟩
    · rw [← he] at hu hv
      exact hne ⟨u + v, by linear_combination hu + hv⟩

lemma exists_digit {p : ℕ} (δ : ℤ) :
    ∀ e : ℕ, ¬ (p : ℤ) ^ e ∣ δ → ∃ j < e, ∃ x : ℤ, δ = (p : ℤ) ^ j * x ∧ ¬ (p : ℤ) ∣ x := by
  intro e
  induction e with
  | zero => intro h; simp at h
  | succ e ih =>
    intro h
    by_cases he : (p : ℤ) ^ e ∣ δ
    · obtain ⟨x, hx⟩ := he
      refine ⟨e, Nat.lt_succ_self e, x, hx, ?_⟩
      rintro ⟨y, hy⟩
      exact h ⟨y, by rw [hx, hy]; ring⟩
    · obtain ⟨j, hj, r⟩ := ih he
      exact ⟨j, Nat.lt_succ_of_lt hj, r⟩

lemma digit_leads {p : ℕ} (hp : p.Prime) {digit : ℕ → Bool → Lane} {e : ℕ}
    (hb : ∀ j < e, Bears p (digit j)) {δ : ℤ} (h : ¬ (p : ℤ) ^ e ∣ δ) :
    ∃ j < e, ∃ s, (digit j s).usable ∧ Leads p (digitMult p j (digit j s) δ) := by
  obtain ⟨j, hj, x, hx, hnx⟩ := exists_digit δ e h
  obtain ⟨s, hu, hs⟩ := pair_unit hp (hb j hj) hnx
  exact ⟨j, hj, s, hu, _, hs, by rw [hx, digitMult_of_dvd hp]⟩

theorem shut : ShutClaim := by
  intro p e hp digit verdict hb hv δ
  refine ⟨digit_leads hp hb, ?_, ?_⟩
  · have h1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    obtain ⟨s, hu, hs⟩ := pair_unit hp hv h1
    exact ⟨s, hu, _, hs, verdictMult_eq _ _⟩
  · intro j hj s
    by_cases hd : (p : ℤ) ^ j ∣ δ
    · obtain ⟨x, hx⟩ := hd
      exact Or.inl ⟨_, by rw [hx, digitMult_of_dvd hp]⟩
    · exact Or.inr (digit_leads hp (fun i hi => hb i (hi.trans hj)) hd)

theorem release : ReleaseClaim := by
  intro p e hp L j hj δ hd
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, hy⟩ := (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hj)).trans hd
  have hδ : δ = (p : ℤ) ^ j * (p * y) := by rw [hy, Nat.succ_eq_add_one, pow_succ]; ring
  rw [hδ, digitMult_of_dvd hp, verdictMult_eq]
  constructor
  · rintro ⟨w, hw⟩
    have e1 : L.rows * (L.sign * (p * y) + L.offset) - L.shares * L.offset + L.shift =
        p * (L.rows * L.sign * y + w) := by linear_combination hw
    have e2 : L.rows * (L.sign * 0 + L.offset) - L.shares * L.offset + L.shift = p * w := by
      linear_combination hw
    rw [e1, e2]
    exact ⟨⟨L.rows * L.sign * y + w, by push_cast; field_simp⟩, ⟨w, by push_cast; field_simp⟩⟩
  · intro hn
    refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩
    · rintro ⟨w, hw⟩
      exact hn ⟨w - L.rows * L.sign * y, by linear_combination hw⟩
    · rintro ⟨w, hw⟩
      exact hn ⟨w, by linear_combination hw⟩

theorem emptyRows : EmptyRowsClaim := by
  intro p L hr ho
  refine ⟨fun j δ => ⟨_, ho, ?_⟩, fun rej => ⟨_, ho, ?_⟩⟩
  · unfold digitMult
    rw [hr]
    push_cast
    ring
  · unfold verdictMult
    rw [hr]
    push_cast
    ring

theorem digit : DigitClaim := by
  intro p j hp L l a b ⟨x, hx⟩ ⟨y, hy⟩ hd
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have ha : a = l + (p : ℤ) ^ j * (-x) := by linarith
  have hb : b = l + (p : ℤ) ^ j * (-y) := by linarith
  rw [ha, hb, Int.add_mul_ediv_left _ _ hz, Int.add_mul_ediv_left _ _ hz] at hd
  have hxy : (p : ℤ) ∣ x - y := by
    have := Int.ModEq.dvd (show l / (p : ℤ) ^ j + -x ≡ l / (p : ℤ) ^ j + -y [ZMOD p] from hd)
    convert this using 1
    ring
  obtain ⟨w, hw⟩ := hxy
  refine ⟨L.rows * L.sign * w, ?_⟩
  rw [hx, hy, digitMult_of_dvd hp, digitMult_of_dvd hp]
  have : x = y + p * w := by linarith
  rw [this]
  push_cast
  field_simp
  ring

theorem singleLaneFails : SingleLaneFails := by
  intro p e j hp hj L hg hr ho
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨b, a, hab⟩ := (hpi.irreducible.coprime_iff_not_dvd).mpr hr
  set t := (L.rows - L.shares) * L.offset + L.shift with ht
  refine ⟨(p : ℤ) ^ j * (-(a * t)), ?_, Dvd.intro _ rfl, b * t, ?_⟩
  · intro hd
    have h1 : (p : ℤ) ^ j * p ∣ (p : ℤ) ^ j * (-(a * t)) := by
      rw [← pow_succ]
      exact (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hj)).trans hd
    obtain ⟨y, hy⟩ := (mul_dvd_mul_iff_left hz).mp h1
    exact ho ⟨b * t - L.rows * y, by linear_combination -t * hab - L.rows * hy⟩
  · rw [digitMult_of_dvd hp, hg]
    have : L.rows * (1 * -(a * t) + L.offset) - L.shares * L.offset + L.shift = p * (b * t) := by
      linear_combination -t * hab - ht
    rw [this]
    push_cast
    field_simp

end Graupel.PairedLock
