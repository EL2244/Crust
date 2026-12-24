import Aggregate.Circuit.Statement.Gates

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

def AndW.Masked (x : AndW) : Prop :=
  ∀ z i, x.2.2.2.getLsbD i = false →
    (x.1.eval z).getLsbD i = false ∧ (x.2.1.eval z).getLsbD i = false ∧ (x.2.2.1.eval z).getLsbD i = false

theorem push_masked (l : List AndW) (hl : ∀ x ∈ l, x.Masked) (a b c : WordExpr) (m : W) :
    ∀ x ∈ push l a b c m, x.Masked := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hl x h
  · simp only [List.mem_singleton] at h
    subst h
    intro z i hi
    simp [eval_mask, BitVec.getLsbD_and, hi]

theorem push_ok (l : List AndW) (a b c : WordExpr) (m : W) (z : ℕ → W) :
    (∀ x ∈ push l a b c m, x.Ok z) ↔ (∀ x ∈ l, x.Ok z) ∧ (a.eval z &&& b.eval z) &&& m = c.eval z &&& m := by
  simp only [push, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, AndW.Ok, eval_mask]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← h2]; ac_rfl
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← h2]; ac_rfl

theorem bits_and_iff' (a b c : W) : a &&& b = c ↔ ∀ i < 64, c.getLsbD i = (a.getLsbD i && b.getLsbD i) := by
  constructor
  · rintro rfl i _; simp
  · intro h
    exact BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (h i hi).symm

theorem getLsbD_of_lz (m : W) (i : ℕ) (hi : 64 - lz m ≤ i) : m.getLsbD i = false := by
  unfold lz at hi
  have hs : Nat.size m.toNat ≤ 64 := by
    have := m.isLt; exact Nat.size_le.2 this
  rw [BitVec.getLsbD, Nat.testBit_eq_false_of_lt (Nat.size_le.1 (by omega))]

theorem getLsbD_low (n i : ℕ) (hn : n ≤ 64) : (low n).getLsbD i = decide (i < n) := by
  unfold low
  split_ifs with h64
  · have : n = 64 := by omega
    subst this
    unfold ones; exact BitVec.getLsbD_allOnes
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · simp [hi, show i < 64 by omega]
    · simp [hi]

theorem getLsbD_low_shift (len at_ i : ℕ) (h : at_ + len ≤ 64) (hi : i < 64) :
    (low len <<< at_).getLsbD i = decide (at_ ≤ i ∧ i < at_ + len) := by
  rw [BitVec.getLsbD_shiftLeft, getLsbD_low _ _ (by omega)]
  by_cases h1 : i < at_
  · simp [h1]
  · simp only [h1, decide_false, Bool.not_false, hi, decide_true, Bool.true_and]
    simp only [decide_eq_decide]
    omega

def placeW (x : AndW) (e : WordExpr) (at_ len : ℕ) : AndW :=
  (x.1, x.2.1, x.2.2.1 ^^^ (e.mask (low len <<< at_)).rot (((64 - lz x.2.2.2 : ℕ) : ℤ) - at_),
    x.2.2.2 ||| low len <<< (64 - lz x.2.2.2))

theorem place_bit (x : AndW) (e : WordExpr) (at_ len : ℕ) (hlen : len ≤ lz x.2.2.2) (hat : at_ + len ≤ 64)
    (z : ℕ → W) (i : ℕ) (hi : i < 64) :
    (((e.mask (low len <<< at_)).rot (((64 - lz x.2.2.2 : ℕ) : ℤ) - at_)).eval z).getLsbD i =
      (decide (64 - lz x.2.2.2 ≤ i ∧ i < 64 - lz x.2.2.2 + len) &&
        (e.eval z).getLsbD (i + at_ - (64 - lz x.2.2.2))) := by
  have hlz : lz x.2.2.2 ≤ 64 := by unfold lz; omega
  set d := 64 - lz x.2.2.2 with hd
  rw [eval_rot, getLsbD_rotl _ _ _ hi, eval_mask, BitVec.getLsbD_and,
    getLsbD_low_shift _ _ _ hat (Nat.mod_lt _ (by norm_num))]
  have key : ((((d : ℤ) - at_) % 64).toNat) = (d + 64 - at_ % 64) % 64 := by omega
  rw [key, Nat.mod_mod]
  by_cases h : d ≤ i ∧ i < d + len
  · have e1 : (i + (64 - (d + 64 - at_ % 64) % 64)) % 64 = i + at_ - d := by omega
    rw [e1]; simp only [h, decide_true, Bool.true_and]
    have : at_ ≤ i + at_ - d ∧ i + at_ - d < at_ + len := by omega
    simp [this]
  · simp only [h, decide_false, Bool.false_and]
    have : ¬ (at_ ≤ (i + (64 - (d + 64 - at_ % 64) % 64)) % 64 ∧
        (i + (64 - (d + 64 - at_ % 64) % 64)) % 64 < at_ + len) := by omega
    simp [this]

theorem place_masked {x : AndW} (hx : x.Masked) (e : WordExpr) (at_ len : ℕ) (hlen : len ≤ lz x.2.2.2)
    (hat : at_ + len ≤ 64) : (placeW x e at_ len).Masked := by
  intro z i hi
  have hlz : lz x.2.2.2 ≤ 64 := by unfold lz; omega
  simp only [placeW, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hi ⊢
  obtain ⟨h1, h2, h3⟩ := hx z i hi.1
  refine ⟨h1, h2, ?_⟩
  rw [eval_xor, BitVec.getLsbD_xor, h3, Bool.false_xor]
  by_cases hi64 : i < 64
  · rw [place_bit x e at_ len hlen hat z i hi64]
    have := hi.2
    rw [getLsbD_low_shift _ _ _ (by omega) hi64] at this
    rw [this, Bool.false_and]
  · exact BitVec.getLsbD_of_ge _ _ (not_lt.1 hi64)

theorem place_ok {x : AndW} (hx : x.Masked) (e : WordExpr) (at_ len : ℕ) (hlen : len ≤ lz x.2.2.2)
    (hat : at_ + len ≤ 64) (z : ℕ → W) :
    (placeW x e at_ len).Ok z ↔ x.Ok z ∧ ∀ p, at_ ≤ p → p < at_ + len → (e.eval z).getLsbD p = false := by
  have hlz : lz x.2.2.2 ≤ 64 := by unfold lz; omega
  simp only [AndW.Ok, placeW, eval_xor]
  rw [bits_and_iff' , bits_and_iff']
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun p hp1 hp2 => ?_⟩
    · have := h i hi
      by_cases hd : 64 - lz x.2.2.2 ≤ i
      · have hm := getLsbD_of_lz x.2.2.2 i hd
        obtain ⟨h1, h2, h3⟩ := hx z i hm
        simp [h1, h3]
      · rw [BitVec.getLsbD_xor, place_bit x e at_ len hlen hat z i hi,
          decide_eq_false (show ¬ (64 - lz x.2.2.2 ≤ i ∧ i < 64 - lz x.2.2.2 + len) by omega),
          Bool.false_and, Bool.xor_false] at this
        exact this
    · have hi : p + (64 - lz x.2.2.2) - at_ < 64 := by omega
      have := h _ hi
      have hm := getLsbD_of_lz x.2.2.2 (p + (64 - lz x.2.2.2) - at_) (by omega)
      obtain ⟨h1, h2, h3⟩ := hx z _ hm
      rw [BitVec.getLsbD_xor, place_bit x e at_ len hlen hat z _ hi, h1, h3] at this
      have e1 : p + (64 - lz x.2.2.2) - at_ + at_ - (64 - lz x.2.2.2) = p := by omega
      simpa [show 64 - lz x.2.2.2 ≤ p + (64 - lz x.2.2.2) - at_ ∧
        p + (64 - lz x.2.2.2) - at_ < 64 - lz x.2.2.2 + len by omega, e1] using this
  · rintro ⟨h, he⟩ i hi
    rw [BitVec.getLsbD_xor, place_bit x e at_ len hlen hat z i hi]
    by_cases hd : 64 - lz x.2.2.2 ≤ i ∧ i < 64 - lz x.2.2.2 + len
    · have hm := getLsbD_of_lz x.2.2.2 i hd.1
      obtain ⟨h1, h2, h3⟩ := hx z i hm
      rw [decide_eq_true hd, Bool.true_and, h1, h3, Bool.false_and, Bool.false_xor]
      exact he (i + at_ - (64 - lz x.2.2.2)) (by omega) (by omega)
    · rw [decide_eq_false hd, Bool.false_and, Bool.xor_false]
      exact h i hi

abbrev zeroW : AndW := (kc 0, kc 0, kc 0, 0)

theorem zeroW_masked : zeroW.Masked := by
  intro z i _; simp [zeroW]

theorem zeroW_ok (z : ℕ → W) : zeroW.Ok z := by simp [zeroW, AndW.Ok]

theorem linStep_eq (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) : linStep e n l at_ =
    let L1 := if l.any (fun x => decide (15 ≤ lz x.2.2.2)) then l else l ++ [zeroW]
    let K := L1.findIdx (fun x => decide (15 ≤ lz x.2.2.2))
    let x := L1.getD K zeroW
    (L1.set K (placeW x e at_ (min (lz x.2.2.2) (n - at_))), at_ + min (lz x.2.2.2) (n - at_)) := rfl

theorem step_generic (e : WordExpr) (n : ℕ) (hn : n ≤ 64) (L1 : List AndW) (hm1 : ∀ y ∈ L1, y.Masked)
    (K : ℕ) (hK : K < L1.length) (hfree : 15 ≤ lz (L1.getD K zeroW).2.2.2) (at_ : ℕ) (hat : at_ < n) :
    let x := L1.getD K zeroW
    let len := min (lz x.2.2.2) (n - at_)
    at_ + 1 ≤ at_ + len ∧ at_ + len ≤ n ∧ (∀ y ∈ L1.set K (placeW x e at_ len), y.Masked) ∧
    ∀ z, (∀ y ∈ L1.set K (placeW x e at_ len), y.Ok z) ↔
      (∀ y ∈ L1, y.Ok z) ∧ ∀ p, at_ ≤ p → p < at_ + len → (e.eval z).getLsbD p = false := by
  intro x len
  have hlen' : len = min (lz x.2.2.2) (n - at_) := rfl
  have hfx : 15 ≤ lz x.2.2.2 := hfree
  have hx : x = L1[K] := by simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hK]
  have hxm : x.Masked := hx ▸ hm1 _ (List.getElem_mem hK)
  have hlen : len ≤ lz x.2.2.2 := min_le_left _ _
  have hat64 : at_ + len ≤ 64 := by omega
  refine ⟨by omega, by omega, ?_, fun z => ?_⟩
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hm1 y h
    · subst h; exact place_masked hxm e at_ _ hlen hat64
  · have hpo := place_ok hxm e at_ _ hlen hat64 z
    constructor
    · intro h
      have hmem : placeW x e at_ len ∈ L1.set K (placeW x e at_ len) := by
        rw [List.mem_iff_getElem]; exact ⟨K, by simpa using hK, by simp⟩
      have hx' := h _ hmem
      rw [hpo] at hx'
      refine ⟨fun y hy => ?_, hx'.2⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      by_cases hjk : j = K
      · subst hjk; rw [← hx]; exact hx'.1
      · have hj' : j < (L1.set K (placeW x e at_ len)).length := by simpa using hj
        have := h _ (List.getElem_mem hj')
        rwa [List.getElem_set_ne (Ne.symm hjk)] at this
    · rintro ⟨h, hb⟩ y hy
      rcases List.mem_or_eq_of_mem_set hy with h' | h'
      · exact h y h'
      · subst h'; exact hpo.2 ⟨hx ▸ h _ (List.getElem_mem hK), hb⟩

theorem linStep_spec (e : WordExpr) (n : ℕ) (hn : n ≤ 64) (l : List AndW) (hl : ∀ y ∈ l, y.Masked)
    (at_ : ℕ) (hat : at_ < n) :
    at_ + 1 ≤ (linStep e n l at_).2 ∧ (linStep e n l at_).2 ≤ n ∧
    (∀ y ∈ (linStep e n l at_).1, y.Masked) ∧
    ∀ z, (∀ y ∈ (linStep e n l at_).1, y.Ok z) ↔
      (∀ y ∈ l, y.Ok z) ∧ ∀ p, at_ ≤ p → p < (linStep e n l at_).2 → (e.eval z).getLsbD p = false := by
  rw [linStep_eq]
  dsimp only
  generalize hL : (if l.any (fun x => decide (15 ≤ lz x.2.2.2)) then l else l ++ [zeroW]) = L1
  have hany : L1.any (fun x => decide (15 ≤ lz x.2.2.2)) = true := by
    rw [← hL]; split_ifs with h
    · exact h
    · simp [lz]
  have hm1 : ∀ y ∈ L1, y.Masked := by
    intro y hy; rw [← hL] at hy; split_ifs at hy
    · exact hl y hy
    · rcases List.mem_append.1 hy with h | h
      · exact hl y h
      · simp only [List.mem_singleton] at h; subst h; exact zeroW_masked
  have hok1 : ∀ z, (∀ y ∈ L1, y.Ok z) ↔ ∀ y ∈ l, y.Ok z := by
    intro z; rw [← hL]; split_ifs
    · rfl
    · constructor
      · intro h y hy; exact h y (List.mem_append_left _ hy)
      · intro h y hy
        rcases List.mem_append.1 hy with h' | h'
        · exact h y h'
        · simp only [List.mem_singleton] at h'; subst h'; exact zeroW_ok z
  obtain ⟨y, hy, hPy⟩ := List.any_eq_true.1 hany
  have hK := List.findIdx_lt_length_of_exists (p := fun x => decide (15 ≤ lz x.2.2.2)) ⟨y, hy, hPy⟩
  have hfree : 15 ≤ lz (L1.getD (L1.findIdx fun x => decide (15 ≤ lz x.2.2.2)) zeroW).2.2.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hK, Option.getD_some]
    simpa using List.findIdx_getElem (w := hK)
  obtain ⟨g1, g2, g3, g4⟩ := step_generic e n hn L1 hm1 _ hK hfree at_ hat
  exact ⟨g1, g2, g3, fun z => (g4 z).trans (by rw [hok1])⟩

theorem linearAux_spec (e : WordExpr) (n : ℕ) (hn : n ≤ 64) (l : List AndW) (at_ : ℕ) (hl : ∀ y ∈ l, y.Masked) :
    (∀ y ∈ linearAux e n l at_, y.Masked) ∧
    ∀ z, (∀ y ∈ linearAux e n l at_, y.Ok z) ↔
      (∀ y ∈ l, y.Ok z) ∧ ∀ p, at_ ≤ p → p < n → (e.eval z).getLsbD p = false := by
  fun_induction linearAux e n l at_ with
  | case1 l at_ hat ih =>
    obtain ⟨h1, h2, h3, h4⟩ := linStep_spec e n hn l hl at_ hat
    obtain ⟨ih1, ih2⟩ := ih h3
    refine ⟨ih1, fun z => ?_⟩
    rw [ih2, h4]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨a, fun p hp1 hp2 => ?_⟩
      by_cases hp : p < (linStep e n l at_).2
      · exact b p hp1 hp
      · exact c p (by omega) hp2
    · rintro ⟨a, b⟩
      exact ⟨⟨a, fun p hp1 hp2 => b p hp1 (by omega)⟩, fun p hp1 hp2 => b p (by omega) hp2⟩
  | case2 l at_ hat => exact ⟨hl, fun z => ⟨fun h => ⟨h, fun p hp1 hp2 => absurd hp2 (by omega)⟩, fun h => h.1⟩⟩

theorem bits_low (v : W) (n : ℕ) (hn : n ≤ 64) :
    v &&& low n = 0 ↔ ∀ p, p < n → v.getLsbD p = false := by
  constructor
  · intro h p hp
    have := congrArg (fun u => BitVec.getLsbD u p) h
    simpa [BitVec.getLsbD_and, getLsbD_low _ _ hn, hp] using this
  · intro h
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and, getLsbD_low _ _ hn]
    by_cases hin : i < n
    · simp [h i hin]
    · simp [hin]

theorem linear_spec (l : List AndW) (hl : ∀ y ∈ l, y.Masked) (e : WordExpr) (n : ℕ) (hn : n ≤ 64) :
    (∀ y ∈ linear l e n, y.Masked) ∧
    ∀ z, (∀ y ∈ linear l e n, y.Ok z) ↔ (∀ y ∈ l, y.Ok z) ∧ e.eval z &&& low n = 0 := by
  obtain ⟨h1, h2⟩ := linearAux_spec e n hn l 0 hl
  refine ⟨h1, fun z => ?_⟩
  rw [linear, h2, bits_low _ _ hn]
  simp

end Aggregate.Circuit.Rounds.Circ
