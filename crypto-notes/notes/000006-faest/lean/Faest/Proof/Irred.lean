import Faest.Proof.GFField
/-! Ben-Or irreducibility criterion -/
namespace Faest

def Irred (q : Nat) : Prop := 1 ≤ q.log2 ∧ ∀ g t, q = clmul t g → 1 ≤ g.log2 → q.log2 ≤ g.log2

theorem exists_irred_factor (p : Nat) (hp : 1 ≤ p.log2) :
    ∃ q t, Irred q ∧ p = clmul t q ∧ q.log2 ≤ p.log2 := by
  induction h : p.log2 using Nat.strongRecOn generalizing p with
  | _ k ih =>
    by_cases hi : Irred p
    · exact ⟨p, 1, hi, by simp, by omega⟩
    · have : ∃ g t, p = clmul t g ∧ 1 ≤ g.log2 ∧ g.log2 < p.log2 := by
        apply Classical.byContradiction; intro hn
        exact hi ⟨hp, fun g t e h1 => Classical.byContradiction fun h2 => hn ⟨g, t, e, h1, by omega⟩⟩
      obtain ⟨g, t, e, h1, h2⟩ := this
      obtain ⟨q, s, hq, e', hl⟩ := ih g.log2 (by omega) g h1 rfl
      exact ⟨q, clmul t s, hq, by rw [clmul_assoc, ← e', e], by omega⟩

namespace Irred
variable {q : Nat}
theorem ne_zero (h : Irred q) : q ≠ 0 := by rintro rfl; simpa using h.1

theorem not_one (h : Irred q) : ¬ Cong q 1 0 := fun e => by
  have h2 : 2 ^ 1 ≤ 2 ^ q.log2 := Nat.pow_le_pow_right (by omega) h.1
  have := e.eq_of_lt h.ne_zero (by omega) (by omega); omega

theorem inv (h : Irred q) {a : Nat} (ha : ¬ Cong q a 0) : ∃ u, Cong q (clmul u a) 1 := by
  have h0 : pmod a q ≠ 0 := fun e => ha ((pmod_eq_zero_iff h.ne_zero).1 e)
  rcases inv_or_factor (m := q) h0 with ⟨u, hu⟩ | ⟨g, t, e, h1, h2⟩
  · exact ⟨u, ((Cong.pmod h.ne_zero a).mul_left u).symm.trans hu⟩
  · have := h.2 g t e h1
    have := (Nat.log2_lt h0).2 (pmod_lt h.ne_zero a); omega

theorem cancel (h : Irred q) {a b c : Nat} (ha : ¬ Cong q a 0) (e : Cong q (clmul a b) (clmul a c)) :
    Cong q b c := by
  obtain ⟨u, hu⟩ := h.inv ha
  have := e.mul_left u
  rw [← clmul_assoc, ← clmul_assoc] at this
  have h1 := hu.mul_right b; have h2 := hu.mul_right c
  rw [one_clmul] at h1 h2
  exact h1.symm.trans (this.trans h2)

theorem mul_ne (h : Irred q) {a b : Nat} (ha : ¬ Cong q a 0) (hb : ¬ Cong q b 0) :
    ¬ Cong q (clmul a b) 0 := fun e => hb (h.cancel ha (by simpa using e))
end Irred

def clprod (l : List Nat) : Nat := l.foldr clmul 1

theorem clprod_perm {l l' : List Nat} (h : l.Perm l') : clprod l = clprod l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [clprod, List.foldr_cons] at *; rw [ih]
  | swap x y l =>
    simp only [clprod, List.foldr_cons]
    rw [← clmul_assoc, ← clmul_assoc, clmul_comm x y]
  | trans _ _ a b => exact a.trans b

theorem clprod_map (q : Nat) (hq : q ≠ 0) (l : List Nat) :
    Cong q (clprod (l.map fun y => pmod (clmul 2 y) q)) (clmul (clprod l) (2 ^ l.length)) := by
  induction l with
  | nil => simp [clprod]; exact Cong.refl _ _
  | cons a l ih =>
    simp only [clprod, List.map_cons, List.foldr_cons, List.length_cons] at *
    refine ((Cong.pmod hq _).mul ih).trans (Cong.of_eq ?_)
    have : clmul 2 a = a <<< 1 := two_pow_clmul a 1
    rw [this, clmul_two_pow, clmul_two_pow, clmul_shiftLeft_left, clmul_shiftLeft_right,
      ← Nat.shiftLeft_add]

theorem clprod_ne {q : Nat} (h : Irred q) (l : List Nat) (hl : ∀ y ∈ l, ¬ Cong q y 0) :
    ¬ Cong q (clprod l) 0 := by
  induction l with
  | nil => exact h.not_one
  | cons a l ih => exact h.mul_ne (hl a (by simp)) (ih fun y hy => hl y (by simp [hy]))

theorem Irred.fermat {q : Nat} (h : Irred q) : Cong q (2 ^ (2 ^ q.log2)) 2 := by
  have hq := h.ne_zero
  have hpos := Nat.two_pow_pos q.log2
  have e2 : 2 ^ (2 ^ q.log2) = clmul 2 (2 ^ (2 ^ q.log2 - 1)) := by
    rw [clmul_two_pow, Nat.shiftLeft_eq, ← Nat.pow_succ']; congr 1; omega
  by_cases hx : Cong q 2 0
  · rw [e2]; exact ((hx.mul_right _).trans (Cong.of_eq (by simp))).trans hx.symm
  let L := List.range' 1 (2 ^ q.log2 - 1)
  have hmem : ∀ y, y ∈ L ↔ y ≠ 0 ∧ y < 2 ^ q.log2 := by
    intro y; simp only [L, List.mem_range'_1]; omega
  have hnz : ∀ y ∈ L, ¬ Cong q y 0 := fun y hy e => by
    have := (hmem y).1 hy
    exact this.1 (e.eq_of_lt hq this.2 hpos)
  have hperm : (L.map fun y => pmod (clmul 2 y) q).Perm L := by
    have hn : L.Nodup := List.nodup_range'
    rw [List.perm_ext_iff_of_nodup _ hn]
    · intro y
      rw [List.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hmem _).2 ⟨fun e => h.mul_ne hx (hnz z hz) ((pmod_eq_zero_iff hq).1 e), pmod_lt hq _⟩
      · intro hy
        obtain ⟨u, hu⟩ := h.inv hx
        have hc : Cong q (clmul 2 (pmod (clmul u y) q)) y := by
          refine ((Cong.pmod hq _).mul_left 2).trans ?_
          rw [← clmul_assoc, clmul_comm 2 u]
          exact (hu.mul_right y).trans (Cong.of_eq (one_clmul y))
        refine ⟨pmod (clmul u y) q, (hmem _).2 ⟨fun e => ?_, pmod_lt hq _⟩,
          pmod_unique hq hc ((hmem y).1 hy).2⟩
        rw [e, clmul_zero] at hc
        exact hnz y hy hc.symm
    · rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hn
      intro a b ha hb hab e
      exact hab ((h.cancel hx ((pmod_eq_iff_cong hq).1 e)).eq_of_lt hq ((hmem a).1 ha).2 ((hmem b).1 hb).2)
  have h1 := clprod_map q hq L
  rw [clprod_perm hperm] at h1
  have h2 : Cong q 1 (2 ^ L.length) := h.cancel (clprod_ne h L hnz) (by simpa using h1)
  rw [e2]
  have := (h2.mul_left 2).symm
  simpa [L] using this

/-- after `d` steps: `x^(2^d)` and `∏_{1≤j≤d} (x^(2^j) - x)`, modulo `m` -/
def benOr (m : Nat) : Nat → Nat × Nat
  | 0 => (2, 1)
  | d + 1 =>
    let s := benOr m d
    let x := pmod (clmul s.1 s.1) m
    (x, pmod (clmul s.2 (x ^^^ 2)) m)

theorem benOr_fst {m : Nat} (hm : m ≠ 0) (d : Nat) : Cong m (benOr m d).1 (2 ^ (2 ^ d)) := by
  induction d with
  | zero => exact Cong.refl _ _
  | succ d ih =>
    refine (Cong.pmod hm _).trans ((ih.mul ih).trans (Cong.of_eq ?_))
    rw [clmul_two_pow, Nat.shiftLeft_eq, ← Nat.pow_add]; congr 1; omega

theorem benOr_snd {q t : Nat} (hq : Irred q) (hm : clmul t q ≠ 0) (d : Nat) (hd : q.log2 ≤ d) :
    Cong q (benOr (clmul t q) d).2 0 := by
  induction d with
  | zero => have := hq.1; omega
  | succ d ih =>
    refine ((Cong.pmod hm _).of_dvd _).trans ?_
    by_cases h : q.log2 = d + 1
    · have h1 : Cong q (benOr (clmul t q) (d + 1)).1 2 :=
        ((benOr_fst hm _).of_dvd _).trans (h ▸ hq.fermat)
      exact ((Cong.xor_zero_iff.2 h1).mul_left _).trans (Cong.of_eq (clmul_zero _))
    · exact ((ih (by omega)).mul_right _).trans (Cong.of_eq (zero_clmul _))

theorem isField_of_benOr {n : Nat} (hn : 0 < n) (inv : Nat)
    (h : pmod (clmul (benOr (modulus n) (n / 2)).2 inv) (modulus n) = 1) : GF.IsField n := by
  have hm := modulus_ne_zero n
  have hi : Irred (modulus n) := by
    refine ⟨by rw [log2_modulus]; exact hn, fun g t e h1 => ?_⟩
    apply Classical.byContradiction; intro h2
    have hg : g ≠ 0 := by rintro rfl; simp at h1
    have ht : t ≠ 0 := by rintro rfl; simp at e; exact hm e
    have hl : t.log2 + g.log2 = n := by rw [← log2_clmul ht hg, ← e, log2_modulus]
    rw [log2_modulus] at h2
    have : ∃ p s, modulus n = clmul s p ∧ 1 ≤ p.log2 ∧ p.log2 ≤ n / 2 := by
      by_cases hc : g.log2 ≤ n / 2
      · exact ⟨g, t, e, h1, hc⟩
      · exact ⟨t, g, by rw [e, clmul_comm], by omega, by omega⟩
    obtain ⟨p, s, e1, h3, h4⟩ := this
    obtain ⟨q, r, hq, e2, h5⟩ := exists_irred_factor p h3
    have e3 : modulus n = clmul (clmul s r) q := by rw [clmul_assoc, ← e2, e1]
    have h6 := benOr_snd hq (e3 ▸ hm) (n / 2) (by omega)
    rw [← e3] at h6
    have h7 : Cong (modulus n) 1 _ := h ▸ Cong.pmod hm _
    rw [e3] at h7
    have h8 := h7.of_dvd _
    rw [← e3] at h8
    exact hq.not_one (h8.trans ((h6.mul_right _).trans (Cong.of_eq (zero_clmul _))))
  refine ⟨hn, fun a b e => ?_⟩
  apply Classical.byContradiction; intro hc
  have key : ∀ a : GF n, Cong (modulus n) a.val.toNat 0 → a = 0 := fun a e => GF.eq_of_cong (by simpa using e)
  refine hi.mul_ne (fun e => hc (.inl (key a e))) (fun e => hc (.inr (key b e))) ?_
  have := (GF.mul_cong a b).symm
  rw [e] at this; simpa using this

end Faest
