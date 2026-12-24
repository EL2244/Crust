import Aggregate.Unregistered.Proof.Key.BlockSys

namespace Aggregate.Circuit.Unregistered.Move

open Aggregate.Circuit.Unregistered

variable (f : ℕ → Bool)

theorem refs_succ (n : ℕ) : refs f (n + 1) = refs f n + (f n).toNat := by
  unfold refs
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

theorem refs_add_le (n : ℕ) : ∀ k, refs f n ≤ refs f (n + k) ∧ refs f (n + k) ≤ refs f n + k
  | 0 => by simp
  | k + 1 => by
    have := refs_add_le n k
    rw [← Nat.add_assoc, refs_succ]
    cases f (n + k) <;> simp <;> omega

theorem refs_le {n m : ℕ} (h : n ≤ m) : refs f n ≤ refs f m ∧ refs f m ≤ refs f n + (m - n) := by
  have := refs_add_le f n (m - n)
  rwa [Nat.add_sub_cancel' h] at this

theorem refs_zero : refs f 0 = 0 := by simp [refs]

theorem refs_not : ∀ n, refs f n + refs (fun a => !f a) n = n
  | 0 => by simp [refs]
  | n + 1 => by
    have := refs_not n
    rw [refs_succ, refs_succ]
    cases f n <;> simp <;> omega

def cnt (a : ℕ) : ℕ := refs f (a + 1)

def Kept (a : ℕ) : Prop := a < 280 ∧ f a = false

def pl (b a : ℕ) : ℕ := a - cnt f a % 2 ^ b

theorem cnt_kept {a : ℕ} (h : Kept f a) : cnt f a = refs f a := by
  rw [cnt, refs_succ, h.2]; simp

theorem cnt_le {a : ℕ} (h : Kept f a) : cnt f a ≤ a := by
  have := (refs_le f (Nat.zero_le a)).2
  rw [cnt_kept f h]; rw [refs_zero] at this; omega

theorem pl_le (b a : ℕ) : pl f b a ≤ a := Nat.sub_le _ _

theorem pl_zero (a : ℕ) : pl f 0 a = a := by simp [pl, Nat.mod_one]

theorem pl_strict (b : ℕ) {a a' : ℕ} (h : Kept f a) (h' : Kept f a') (hl : a < a') : pl f b a < pl f b a' := by
  have h1 := refs_le f (show a + 1 ≤ a' from hl)
  have h2 := cnt_kept f h'
  have h3 := cnt_le f h
  have h4 := cnt_le f h'
  have hle : cnt f a ≤ cnt f a' := by unfold cnt at *; omega
  have d1 := Nat.div_add_mod (cnt f a) (2 ^ b)
  have d2 := Nat.div_add_mod (cnt f a') (2 ^ b)
  have d3 := Nat.mul_le_mul_left (2 ^ b) (Nat.div_le_div_right (c := 2 ^ b) hle)
  have e : cnt f a = refs f (a + 1) := rfl
  unfold pl
  generalize 2 ^ b * (cnt f a / 2 ^ b) = x at *
  generalize 2 ^ b * (cnt f a' / 2 ^ b) = y at *
  omega

theorem pl_inj (b : ℕ) {a a' : ℕ} (h : Kept f a) (h' : Kept f a') (e : pl f b a = pl f b a') : a = a' := by
  rcases Nat.lt_trichotomy a a' with hl | hl | hl
  · have := pl_strict f b h h' hl; omega
  · exact hl
  · have := pl_strict f b h' h hl; omega

theorem bit_at (b : ℕ) {a : ℕ} (h : Kept f a) : (cnt f (pl f b a)).testBit b = (cnt f a).testBit b := by
  have h3 := cnt_le f h
  have hm := Nat.mod_le (cnt f a) (2 ^ b)
  have h1 := refs_le f (show pl f b a + 1 ≤ a + 1 from Nat.succ_le_succ (pl_le f b a))
  have d1 := Nat.div_add_mod (cnt f a) (2 ^ b)
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hlt := Nat.mod_lt (cnt f a) hp
  have e : cnt f a = refs f (a + 1) := rfl
  have e' : cnt f (pl f b a) = refs f (pl f b a + 1) := rfl
  have e2 : pl f b a = a - cnt f a % 2 ^ b := rfl
  have hd : cnt f (pl f b a) / 2 ^ b = cnt f a / 2 ^ b := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      generalize 2 ^ b * (cnt f a / 2 ^ b) = x at *
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      generalize 2 ^ b * (cnt f a / 2 ^ b) = x at *
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]

theorem pl_succ (b : ℕ) {a : ℕ} (h : Kept f a) :
    ((cnt f a).testBit b = true → pl f (b + 1) a + 2 ^ b = pl f b a) ∧
    ((cnt f a).testBit b = false → pl f (b + 1) a = pl f b a) := by
  have h3 := cnt_le f h
  have hm := Nat.mod_le (cnt f a) (2 ^ (b + 1))
  have e : cnt f a % 2 ^ (b + 1) = cnt f a % 2 ^ b + 2 ^ b * (cnt f a / 2 ^ b % 2) := Nat.mod_pow_succ
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold pl
  constructor
  · intro hb
    have hb' : cnt f a / 2 ^ b % 2 = 1 := by simpa using hb
    rw [hb'] at e; omega
  · intro hb
    have hb' : cnt f a / 2 ^ b % 2 = 0 := by
      have : ¬ cnt f a / 2 ^ b % 2 = 1 := by simpa using hb
      omega
    rw [hb'] at e; omega

def Occ (b p : ℕ) : Prop := ∃ a, Kept f a ∧ pl f b a = p

def Mv (b i : ℕ) : Prop := ∃ a, Kept f a ∧ pl f b a = i + 2 ^ b ∧ (cnt f a).testBit b = true

open Classical in
noncomputable def occ (b p : ℕ) : Bool := decide (Occ f b p)
open Classical in
noncomputable def mv (b i : ℕ) : Bool := decide (Mv f b i)

theorem occ_iff (b p : ℕ) : occ f b p = true ↔ Occ f b p := by simp [occ]
theorem mv_iff (b i : ℕ) : mv f b i = true ↔ Mv f b i := by simp [mv]

theorem occ_zero {p : ℕ} (hp : p < 280) : occ f 0 p = !f p := by
  rw [Bool.eq_iff_iff, occ_iff]
  constructor
  · rintro ⟨a, ha, e⟩
    rw [pl_zero] at e; subst e; simp [ha.2]
  · intro h
    exact ⟨p, ⟨hp, by simpa using h⟩, pl_zero f p⟩

theorem mv_eq (b i : ℕ) : mv f b i = (occ f b (i + 2 ^ b) && (cnt f (i + 2 ^ b)).testBit b) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, mv_iff, occ_iff]
  constructor
  · rintro ⟨a, ha, e, hb⟩
    exact ⟨⟨a, ha, e⟩, by rw [← e, bit_at f b ha, hb]⟩
  · rintro ⟨⟨a, ha, e⟩, hb⟩
    exact ⟨a, ha, e, by rw [← bit_at f b ha, e, hb]⟩

theorem mv_far {b i : ℕ} (h : 280 ≤ i + 2 ^ b) : mv f b i = false := by
  rw [Bool.eq_false_iff]
  intro hm
  obtain ⟨a, ha, e, -⟩ := (mv_iff f b i).1 hm
  have := pl_le f b a
  have := ha.1
  omega

theorem occ_succ (b : ℕ) {p : ℕ} (hp : 2 ^ b ≤ p) :
    occ f (b + 1) p = (occ f b p ^^ (mv f b p ^^ mv f b (p - 2 ^ b))) := by
  have hp' : p - 2 ^ b + 2 ^ b = p := Nat.sub_add_cancel hp
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  by_cases h1 : Mv f b p
  · obtain ⟨a, ha, e, hb⟩ := h1
    have ea := (pl_succ f b ha).1 hb
    have o1 : occ f (b + 1) p = true := (occ_iff _ _ _).2 ⟨a, ha, by omega⟩
    have m1 : mv f b p = true := (mv_iff _ _ _).2 ⟨a, ha, e, hb⟩
    have : occ f b p = mv f b (p - 2 ^ b) := by
      rw [Bool.eq_iff_iff, occ_iff, mv_iff]
      constructor
      · rintro ⟨c, hc, ec⟩
        refine ⟨c, hc, by omega, ?_⟩
        by_contra hn
        have e2 := (pl_succ f b hc).2 (by simpa using hn)
        have : a = c := pl_inj f (b + 1) ha hc (by omega)
        subst this; omega
      · rintro ⟨c, hc, ec, -⟩
        exact ⟨c, hc, by omega⟩
    rw [o1, m1, this]; cases mv f b (p - 2 ^ b) <;> rfl
  · have m1 : mv f b p = false := by rw [Bool.eq_false_iff]; exact fun h => h1 ((mv_iff _ _ _).1 h)
    by_cases h2 : Mv f b (p - 2 ^ b)
    · obtain ⟨a, ha, e, hb⟩ := h2
      have m2 : mv f b (p - 2 ^ b) = true := (mv_iff _ _ _).2 ⟨a, ha, e, hb⟩
      have o0 : occ f b p = true := (occ_iff _ _ _).2 ⟨a, ha, by omega⟩
      have o1 : occ f (b + 1) p = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨c, hc, ec⟩ := (occ_iff _ _ _).1 h
        cases hcb : (cnt f c).testBit b
        · have e2 := (pl_succ f b hc).2 hcb
          have : a = c := pl_inj f b ha hc (by omega)
          subst this; rw [hb] at hcb; exact absurd hcb (by simp)
        · have e2 := (pl_succ f b hc).1 hcb
          exact h1 ⟨c, hc, by omega, hcb⟩
      rw [o1, o0, m1, m2]; rfl
    · have m2 : mv f b (p - 2 ^ b) = false := by rw [Bool.eq_false_iff]; exact fun h => h2 ((mv_iff _ _ _).1 h)
      rw [m1, m2]
      simp only [Bool.xor_false]
      rw [Bool.eq_iff_iff, occ_iff, occ_iff]
      constructor
      · rintro ⟨c, hc, ec⟩
        cases hcb : (cnt f c).testBit b
        · exact ⟨c, hc, by have := (pl_succ f b hc).2 hcb; omega⟩
        · exact absurd ⟨c, hc, by have := (pl_succ f b hc).1 hcb; omega, hcb⟩ h1
      · rintro ⟨c, hc, ec⟩
        cases hcb : (cnt f c).testBit b
        · exact ⟨c, hc, by have := (pl_succ f b hc).2 hcb; omega⟩
        · exact absurd ⟨c, hc, by omega, hcb⟩ h2

theorem filter_rank (g : ℕ → Bool) : ∀ n i (h : i < ((List.range n).filter g).length),
    ((List.range n).filter g)[i] < n ∧ g ((List.range n).filter g)[i] = true ∧ refs g ((List.range n).filter g)[i] = i
  | 0, i, h => by simp at h
  | n + 1, i, h => by
    have e : (List.range (n + 1)).filter g = (List.range n).filter g ++ [n].filter g := by
      rw [List.range_succ, List.filter_append]
    by_cases hi : i < ((List.range n).filter g).length
    · have := filter_rank g n i hi
      have e2 : ((List.range (n + 1)).filter g)[i] = ((List.range n).filter g)[i] := by
        simp only [e]; rw [List.getElem_append_left hi]
      rw [e2]; exact ⟨by omega, this.2⟩
    · have hlen : ((List.range (n + 1)).filter g).length = ((List.range n).filter g).length + (g n).toNat :=
        refs_succ g n
      have hg : g n = true := by
        cases hg : g n
        · rw [hg] at hlen; simp at hlen; omega
        · rfl
      have hi2 : i = ((List.range n).filter g).length := by rw [hg] at hlen; simp at hlen; omega
      have e2 : ((List.range (n + 1)).filter g)[i] = n := by
        simp only [e]
        rw [List.getElem_append_right (by omega)]
        simp [hg]
      rw [e2]; exact ⟨by omega, hg, hi2.symm⟩

end Aggregate.Circuit.Unregistered.Move
