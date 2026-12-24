import ExactSeeds.SlotBatch.Proof.Joined.PointsFill
/-! # The value of an output is the value of its wire in the ideal game -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open Prep.Design (outWire program)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {A : Mat} {C : Finset G.H} {k : ℕ}

theorem count_eq (F : J.Fits A C k) (P : Part) : Γ.σ.count P = (J.D.lay P).slots := by
  rw [← F.slots]; cases P <;> rfl
theorem seat_lt {y : J.D.Order} (hy : y.Ok) {P : Part} {i j : ℕ} (hi : i < Batch.made y.r P) (hj : j < (J.D.lay P).slots) :
    (J.D.lay P).slots * i + j < J.D.n := by
  have : (J.D.lay P).slots * Batch.made y.r P ≤ J.D.n := (hy.fits.1 (.mask P)).1
  have : (J.D.lay P).slots * (i + 1) ≤ (J.D.lay P).slots * Batch.made y.r P := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega
theorem seat_div {m i j : ℕ} (hj : j < m) : (m * i + j) / m = i ∧ (m * i + j) % m = j :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

/-- The values `vals` hold batch `b` as `held` holds batch 0. -/
def Agree {ρ : Rule} (vals : Held ρ) (b : ℕ) (held : Held (J.ρ h)) (len : ℕ) : Prop :=
  ∀ j, vals.kept (b, j) = held.kept (0, j) ∧ vals.fresh (b, j) = held.fresh (0, j) ∧ vals.gate (b, j) = held.gate (0, j) ∧
    vals.slot (b, j) = held.slot (0, j) ∧ (j < len → modq (vals.nonce (b, j)) = modq (held.nonce (0, j)))

theorem value_true (F : J.Fits A C k) {y : J.D.Order} (hy : y.Ok) {ρ : Rule} {vals : Held ρ} {held : Held (J.ρ h)} {φ : ℕ → ℕ}
    {n : ℕ} (hv : Agree vals (φ n) held y.r.attempts.length) {γ : Part → ℕ → Prop} (hγ : ∀ P j, γ P j → j < Batch.made y.r P)
    {books : List J.Book} (gave : ∀ P j, Gave books P (n, j) → γ P j) (gate : ∀ j, HasGate books (n, j) → j < y.r.gates)
    (s : Pair) : ∀ (c : Rg) (w : Wire c), Sure books c w → Wire.batch c w = some n →
      ∃ o, J.address c w = some o ∧ outWire y (ring c) o ≠ none ∧
        J.into c ((J.E.kind (ring c)).up (J.D.value ((Prep.held J.D.A held).cut J.D.batch y.r γ) (ring c) o)) =
          G.up c (Wire.value A s vals c (onWire φ c w)) := by
  have slot {P : Part} {i j : ℕ} (hi : Gave books P (n, i)) (hj : j < Γ.σ.count P) :
      ∃ hl : (J.D.lay P).slots * i + j < J.D.n, Setup.below J.D.n ((J.D.lay P).slots * i + j) = some ⟨_, hl⟩ ∧
        ((Prep.held J.D.A held).cut J.D.batch y.r γ).slot (((J.D.lay P).slots * i + j) / (J.D.lay P).slots) P
          (((J.D.lay P).slots * i + j) % (J.D.lay P).slots) = vals.slot (φ n, i) P j := by
    rw [count_eq F] at hj
    refine ⟨seat_lt hy (hγ _ _ (gave _ _ hi)) hj, below_eq _, ?_⟩
    rw [(seat_div hj).1, (seat_div hj).2, (hv i).2.2.2.1]
    exact if_pos ⟨gave _ _ hi, hj⟩
  have out (s o) (a : Prep.Design.Makes y.r o) (b : Prep.Design.outForm y s o ≠ none) : outWire y s o ≠ none := (if_pos a).trans_ne b
  have seat {P : Part} {i j : ℕ} (hi : Gave books P (n, i)) (hj : j < Γ.σ.count P) :
      (J.D.lay P).slots * i + j < J.D.count y.r (.mask P) := by
    rw [count_eq F] at hj
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.mul_succ ..).symm.trans_le (Nat.mul_le_mul_left _ (hγ _ _ (gave _ _ hi))))
  intro c w hs hb
  cases c <;> cases w <;> simp only [Wire.batch, Option.some.injEq, reduceCtorEq] at hb
  case two.top x p e =>
    obtain ⟨n', i⟩ := x; subst hb
    have hi : i < y.r.attempts.length := hγ _ _ (gave _ _ hs)
    have hl : 1536 * i + p.val < J.D.n := by
      have : 1536 * y.r.attempts.length ≤ J.D.n := (hy.fits.1 .round).1
      have := p.2; omega
    refine ⟨.w1 ⟨_, hl⟩ e, by simp only [address, below_eq hl]; rfl, out _ _ (by
      have := p.2; change _ < 1536 * _; dsimp only; omega) nofun, ?_⟩
    rw [into_bit]
    have d := seat_div (i := i) (show p.val < 1536 from p.2)
    simp only [Prep.Design.value, d.1, d.2, Prep.Handed.cut, if_pos (gave _ _ hs), Prep.held, onWire, onName, Wire.value,
      bitOf_eq, (hv i).2.2.2.2 hi, F.matrix]
  case two.rows x P j e =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2.1
    refine ⟨.table P ⟨_, hl⟩ true ⟨e, hs.2.2⟩, by simp only [address, e1, below_eq hs.2.2]; rfl, out _ _ (seat hs.1 hs.2.1) nofun, ?_⟩
    rw [into_bit]
    simp only [Prep.Design.value, e2, if_true]; rfl
  case two.columns x P j e =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2.1
    have he : e < 34 := hs.2.2.trans (by decide)
    refine ⟨.table P ⟨_, hl⟩ false ⟨e, he⟩, by simp only [address, e1, below_eq he]; rfl, out _ _ (seat hs.1 hs.2.1) nofun, ?_⟩
    rw [into_bit]
    simp only [Prep.Design.value, e2]; rfl
  case two.lam x P j =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2
    refine ⟨.lam P ⟨_, hl⟩, by simp only [address, e1]; rfl, out _ _ (seat hs.1 hs.2) nofun, ?_⟩
    rw [into_bit]
    simp only [Prep.Design.value, e2]; rfl
  case short.a x P j e =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2.1
    have he : e < 64 := hs.2.2.trans_le (by cases P <;> decide)
    refine ⟨.vector (P, true) ⟨_, hl⟩ ⟨e, he⟩, by simp only [address, e1, below_eq he]; rfl, out _ _ (seat hs.1 hs.2.1) nofun, ?_⟩
    simp only [Prep.Design.value, e2, if_true]
    exact J.D.toP.symm_apply_apply _
  case short.b x P j e =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2.1
    have he : e < 64 := hs.2.2.trans_le (by cases P <;> decide)
    refine ⟨.vector (P, false) ⟨_, hl⟩ ⟨e, he⟩, by simp only [address, e1, below_eq he]; rfl, out _ _ (seat hs.1 hs.2.1) nofun, ?_⟩
    simp only [Prep.Design.value, e2]
    exact J.D.toP.symm_apply_apply _
  case short.zeta x P j =>
    obtain ⟨n', i⟩ := x; subst hb
    obtain ⟨hl, e1, e2⟩ := slot hs.1 hs.2
    refine ⟨.zeta P ⟨_, hl⟩, by simp only [address, e1]; rfl, out _ _ (seat hs.1 hs.2) nofun, ?_⟩
    simp only [Prep.Design.value, e2]
    exact J.D.toP.symm_apply_apply _
  case long.kept x t =>
    obtain ⟨n', i⟩ := x; subst hb
    have hl : i < J.D.n := (hγ _ _ (gave _ _ hs)).trans_le (hy.fits.2.2.1 _)
    refine ⟨.part false ⟨_, hl⟩ t, by simp only [address, below_eq hl]; rfl, out _ _ (hγ _ _ (gave _ _ hs)) nofun, ?_⟩
    simp only [Prep.Design.value, Prep.Handed.cut, if_pos (gave _ _ hs), Prep.held, ← (hv i).1]
    exact J.D.toQ.symm_apply_apply _
  case long.fresh x t =>
    obtain ⟨n', i⟩ := x; subst hb
    have hl : i < J.D.n := (hγ _ _ (gave _ _ hs)).trans_le (hy.fits.2.2.1 _)
    have ht : t.val < 512 := t.2
    have ht' : t.val < 768 := by omega
    refine ⟨.part true ⟨_, hl⟩ ⟨t, ht'⟩, by simp only [address, below_eq hl, below_eq ht']; rfl,
      out _ _ ⟨hγ _ _ (gave _ _ hs), ht⟩ nofun, ?_⟩
    simp only [Prep.Design.value, dif_pos ht, Prep.Handed.cut, if_pos (gave _ _ hs), Prep.held, ← (hv i).2.1]
    exact J.D.toQ.symm_apply_apply _
  case long.gate x p =>
    obtain ⟨n', i⟩ := x; subst hb
    have hi := gate _ hs
    have hp : p.val < 1536 := p.2
    have hg : 1536 * i + p.val < 1536 * y.r.gates := by omega
    have hl : 1536 * i + p.val < J.D.n := hg.trans_le hy.fits.2.1
    refine ⟨.gate ⟨_, hl⟩, by simp only [address, below_eq hl]; rfl, out _ _ hg ((if_pos hg).trans_ne nofun), ?_⟩
    have d := seat_div (i := i) hp
    simp only [Prep.Design.value, d.1, d.2, Prep.Handed.cut, if_pos hi, Prep.held, ← (hv i).2.2.1]
    exact J.D.toQ.symm_apply_apply _
  case long.scaled x p =>
    obtain ⟨n', i⟩ := x; subst hb
    have hi : i < y.r.attempts.length := hγ _ _ (gave _ _ hs)
    have hl : 1536 * i + p.val < J.D.n := by
      have : 1536 * y.r.attempts.length ≤ J.D.n := (hy.fits.1 .round).1
      have := p.2; omega
    refine ⟨.scaled ⟨_, hl⟩, by simp only [address, below_eq hl]; rfl, out _ _ (by
      have := p.2; change _ < 1536 * _; dsimp only; omega) nofun, ?_⟩
    have d := seat_div (i := i) (show p.val < 1536 from p.2)
    simp only [Prep.Design.value, d.1, d.2, Prep.Handed.cut, if_pos (gave _ _ hs), Prep.held, onWire, onName, Wire.value,
      (hv i).2.2.2.2 hi, F.matrix]
    exact J.D.toQ.symm_apply_apply _
end ExactSeeds.SlotBatch.Joined.Proof
